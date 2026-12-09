-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Analytic.BesselProductOrderLogConvexity.Result

private theorem bariczBesselProduct_eq_upstream (u ν : ℝ) (hν : ∀ n : ℤ, ν ≠ (n : ℝ)) :
    bariczBesselProduct u ν = D5.S3.Analytic.BesselProductOrderLogConvexity.Result.P u ν := by
  rw [bariczBesselProduct, bariczBesselK, if_pos hν] <;> rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro conjecture
  apply D5.S3.Analytic.BesselProductOrderLogConvexity.Result.result
  intro u hu ν h hν hh hStart hMiddle hEnd
  obtain ⟨positive, convex⟩ := conjecture u hu
  have startIn : ν ∈ Set.Ioi (-1 : ℝ) := hν
  have middleIn : ν + h ∈ Set.Ioi (-1 : ℝ) := by
    change -1 < ν + h
    linarith
  have endIn : ν + 2 * h ∈ Set.Ioi (-1 : ℝ) := by
    change -1 < ν + 2 * h
    linarith
  have midpoint := convex.2 startIn endIn
    (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul] at midpoint
  rw [show (1 / 2 : ℝ) * ν + (1 / 2 : ℝ) * (ν + 2 * h) = ν + h by ring] at midpoint
  have logSum :
      Real.log (bariczBesselProduct u (ν + h)) + Real.log (bariczBesselProduct u (ν + h)) ≤
        Real.log (bariczBesselProduct u ν) + Real.log (bariczBesselProduct u (ν + 2 * h)) := by
    linarith only [midpoint]
  have products := Real.exp_le_exp.mpr logSum
  simp only [Real.exp_add, Real.exp_log (positive ν startIn),
    Real.exp_log (positive (ν + h) middleIn), Real.exp_log (positive (ν + 2 * h) endIn)] at products
  rw [bariczBesselProduct_eq_upstream u ν hStart,
    bariczBesselProduct_eq_upstream u (ν + h) hMiddle,
    bariczBesselProduct_eq_upstream u (ν + 2 * h) hEnd] at products
  simpa only [pow_two] using products
