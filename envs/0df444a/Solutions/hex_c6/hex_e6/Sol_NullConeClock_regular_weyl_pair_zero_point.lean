-- Prove2me | solution 1 for NullConeClock.regular_weyl_pair_zero_point
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:13:01.395868+00:00
-- url     : https://prove2.me/submissions/f0548729-b82b-4c27-9fbc-e335ca1f610f

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ u v : H) (a b d ℏ c : ℝ) (ha : 0 < a) (hdet : 0 < a*d-b^2)
    (hℏ : 0 ≤ ℏ) (comm : 2*(inner ℂ u v).im = ℏ*c*‖ψ‖^2) :
    ‖ψ‖^2 * ℏ * |c| / (4*Real.sqrt (a*d-b^2)) ≤
      (d*‖u‖^2 - 2*b*(inner ℂ u v).re + a*‖v‖^2)/(4*(a*d-b^2)) := by
  let r := (inner ℂ u v).re
  let t := (inner ℂ u v).im
  let g := Real.sqrt (a*d-b^2)
  have hg : 0 < g := Real.sqrt_pos.mpr hdet
  have hg2 : g^2 = a*d-b^2 := Real.sq_sqrt hdet.le
  have cs : r^2+t^2 ≤ ‖u‖^2*‖v‖^2 := by
    calc
      _ = ‖inner ℂ u v‖^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; dsimp [r,t]; ring
      _ ≤ (‖u‖*‖v‖)^2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm u v) 2
      _ = _ := mul_pow _ _ 2
  have uncertainty : 2*g*|t| ≤ d*‖u‖^2 - 2*b*r + a*‖v‖^2 := by
    by_cases hu : u = 0
    · simp [r,t,hu] <;> positivity
    have hu2 : 0 < ‖u‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    apply le_of_mul_le_mul_left (a := a*‖u‖^2) _ (mul_pos ha hu2)
    have identity :
        (a*‖u‖^2) * ((d*‖u‖^2 - 2*b*r + a*‖v‖^2) - 2*g*|t|) =
        (a*r-b*‖u‖^2)^2 + (g*‖u‖^2-a*|t|)^2 +
          a^2*(‖u‖^2*‖v‖^2-(r^2+t^2)) := by
      ring_nf
      simp only [sq_abs,hg2]
      ring
    have nn := add_nonneg (add_nonneg (sq_nonneg (a*r-b*‖u‖^2)) (sq_nonneg (g*‖u‖^2-a*|t|)))
                          (mul_nonneg (sq_nonneg a) (sub_nonneg.mpr cs))
    rw [← identity,mul_sub] at nn
    exact sub_nonneg.mp nn
  have habs : ‖ψ‖^2*ℏ*|c| = 2*|t| := by
    have h := congrArg abs comm
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg hℏ,
      abs_of_nonneg (sq_nonneg ‖ψ‖)] at h
    calc
      _ = ℏ*|c| * ‖ψ‖^2 := by ring
      _ = 2*|t| := h.symm
  change ‖ψ‖^2*ℏ*|c|/(4*g) ≤ (d*‖u‖^2 - 2*b*r + a*‖v‖^2)/(4*(a*d-b^2))
  rw [habs]
  calc
    _ = (2*g*|t|)/(4*(a*d-b^2)) := by
      rw [← hg2]
      field_simp [hg.ne']
      <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right uncertainty (by positivity)
