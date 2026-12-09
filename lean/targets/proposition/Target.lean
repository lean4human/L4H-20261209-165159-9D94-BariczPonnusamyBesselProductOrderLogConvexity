import Mathlib

open scoped BigOperators

/-- The Gamma-denominator series for the modified Bessel function of the first kind. -/
noncomputable def bariczBesselI (ν u : ℝ) : ℝ :=
  ∑' k : ℕ, (u / 2) ^ ((2 * k : ℕ) + ν) /
    ((k.factorial : ℝ) * Real.Gamma (k + ν + 1))

/-- The connection formula for the second-kind function at noninteger orders. -/
noncomputable def bariczBesselKConnection (ν u : ℝ) : ℝ :=
  (Real.pi / 2) * (bariczBesselI (-ν) u - bariczBesselI ν u) / Real.sin (ν * Real.pi)

/-- The second-kind function, with integer orders evaluated by the order limit. -/
noncomputable def bariczBesselK (ν u : ℝ) : ℝ := by
  classical
  exact if ∀ n : ℤ, ν ≠ (n : ℝ) then bariczBesselKConnection ν u
    else Filter.limUnder (nhdsWithin ν {μ : ℝ | ∀ n : ℤ, μ ≠ (n : ℝ)})
      (fun μ => bariczBesselKConnection μ u)

noncomputable def bariczBesselProduct (u ν : ℝ) : ℝ :=
  bariczBesselI ν u * bariczBesselK ν u

/-- The final conjecture of Baricz and Ponnusamy for every real order above −1. -/
def wishpool_target_prop : Prop :=
  ∀ u : ℝ, 0 < u →
    (∀ ν ∈ Set.Ioi (-1 : ℝ), 0 < bariczBesselProduct u ν) ∧
    ConvexOn ℝ (Set.Ioi (-1 : ℝ)) (fun ν => Real.log (bariczBesselProduct u ν))
