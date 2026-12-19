-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.hasDerivAt_signedPowerSlope
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T01:48:44.611788+00:00
-- url     : https://prove2.me/submissions/33dd98c9-1c5e-4830-922a-f554779650df

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology ContDiff

theorem solution {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (fun y : ℝ => |y| ^ (p - 2) * y)
      ((p - 1) * |x| ^ (p - 2)) x := by
  have hp0 : 0 < p - 2 := by linarith
  by_cases hx : x = 0
  · subst x
    have hc : ContinuousAt (fun y : ℝ => |y| ^ (p - 2)) 0 :=
      continuousAt_id.abs.rpow_const (Or.inr hp0.le)
    have ht : Tendsto (fun y : ℝ => |y| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [hp0.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    rw [show (p - 1) * |(0 : ℝ)| ^ (p - 2) = 0 by simp [hp0.ne']]
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    have he : (fun t : ℝ => t⁻¹ •
        (|(0 : ℝ) + t| ^ (p - 2) * (0 + t) - |(0 : ℝ)| ^ (p - 2) * 0))
        =ᶠ[𝓝[≠] 0] (fun t : ℝ => |t| ^ (p - 2)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      simp only [zero_add, mul_zero, sub_zero, smul_eq_mul]
      field_simp [ht0]
    exact (tendsto_congr' he).2 ht
  · have ha : |x| ≠ 0 := abs_ne_zero.mpr hx
    have hs : (SignType.sign x : ℝ) * x = |x| := by
      rcases lt_or_gt_of_ne hx with hn | hn
      · simp [hn, abs_of_neg hn]
      · simp [hn, abs_of_pos hn]
    have hcancel : |x| ^ (p - 2 - 1) * (SignType.sign x : ℝ) * x =
        |x| ^ (p - 2) := by
      rw [mul_assoc, hs, ← Real.rpow_add_one ha]
      congr 1
      ring
    have h := ((hasDerivAt_abs hx).rpow_const (p := p - 2) (Or.inl ha)).mul
      (hasDerivAt_id x)
    have he : ((SignType.sign x : ℝ) * (p - 2) * |x| ^ (p - 2 - 1)) * x +
        |x| ^ (p - 2) * 1 = (p - 1) * |x| ^ (p - 2) := by
      calc
        _ = (p - 2) * (|x| ^ (p - 2 - 1) * (SignType.sign x : ℝ) * x) +
            |x| ^ (p - 2) := by ring
        _ = (p - 1) * |x| ^ (p - 2) := by rw [hcancel]; ring
    convert! h using 1
    simpa only [id_eq] using he.symm
