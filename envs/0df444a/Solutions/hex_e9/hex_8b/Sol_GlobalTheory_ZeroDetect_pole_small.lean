-- Prove2me | solution 1 for GlobalTheory.ZeroDetect.pole_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:50:33.112976+00:00
-- url     : https://prove2.me/submissions/9d3d5d11-1ab9-48c1-bb1b-b042a6edb8e3

import Mathlib
import Definitions.hex_a7.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumTruncConv
import Definitions.hex_53.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormRiemannZetaSubPartialSumLeStatement
import Definitions.hex_bd.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaZeroDetect

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ZeroDetect
namespace GlobalTheory.ZeroDetect
theorem _root_.solution : ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
    (1 + Real.log ((Q ^ 3 : ℕ) : ℝ)) * (((Q : ℝ) ^ 6) ^ ((1 : ℝ) / 400) / (Q : ℝ) ^ ((1 : ℝ) / 20))
      ≤ 1 / 4 := by
  have h : Tendsto (fun Q : ℕ => (Q : ℝ) ^ ((1 : ℝ) / 40)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (h.eventually_ge_atTop 1204)
  refine ⟨max Q₀ 1, fun Q hQ => ?_⟩
  have h1 := hQ₀ Q (le_of_max_le_left hQ)
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast le_of_max_le_right hQ
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hlog := Real.log_le_rpow_div hQ0.le (show (0 : ℝ) < 1 / 100 by norm_num)
  have hone : (1 : ℝ) ≤ (Q : ℝ) ^ ((1 : ℝ) / 100) := Real.one_le_rpow hQ1 (by norm_num)
  have h2 : 1 + Real.log ((Q ^ 3 : ℕ) : ℝ) ≤ 301 * (Q : ℝ) ^ ((1 : ℝ) / 100) := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith
  have h3 : (Q : ℝ) ^ ((1 : ℝ) / 20) = (Q : ℝ) ^ ((1 : ℝ) / 100) *
      ((Q : ℝ) ^ 6) ^ ((1 : ℝ) / 400) * (Q : ℝ) ^ ((1 : ℝ) / 40) := by
    rw [← Real.rpow_natCast (Q : ℝ) 6, ← Real.rpow_mul hQ0.le, ← Real.rpow_add hQ0,
      ← Real.rpow_add hQ0]
    norm_num
  have ha : 0 < ((Q : ℝ) ^ 6) ^ ((1 : ℝ) / 400) := by positivity
  rw [h3]
  set a := ((Q : ℝ) ^ 6) ^ ((1 : ℝ) / 400)
  set b := (Q : ℝ) ^ ((1 : ℝ) / 100)
  set c := (Q : ℝ) ^ ((1 : ℝ) / 40)
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  calc _ ≤ 301 * b * (a / (b * a * c)) := by gcongr
    _ = 301 / c := by field_simp
    _ ≤ 1 / 4 := by rw [div_le_iff₀ hc]; linarith
end GlobalTheory.ZeroDetect
