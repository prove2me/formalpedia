-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaBound.b2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:16:31.330842+00:00
-- url     : https://prove2.me/submissions/dba87a61-76f7-46f2-9d1d-11dc179fe8a7

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_79.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumRangeGaussLe
import Theorems.hex_1f.hex_4b.Thm_GlobalTheory_CompanionTheory_ThetaBound_summable_dom_and_tsum_le
import Theorems.hex_29.hex_fc.Thm_GlobalTheory_CompanionTheory_ThetaBound_term_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open UpperHalfPlane hiding I
open Complex MeasureTheory Filter Topology
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaBound
namespace GlobalTheory.CompanionTheory.ThetaBound
theorem _root_.solution : B2 := by
  intro P ν hν hP0 hP1
  refine ⟨?_, ?_, ?_, 1, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro z0
    have hε : 0 < z0.im / 2 := half_pos z0.im_pos
    have hU : IsOpen {z : ℍ | z0.im / 2 < z.im} :=
      isOpen_lt continuous_const (Complex.continuous_im.comp UpperHalfPlane.continuous_coe)
    have hc : ContinuousOn (fun z : ℍ => th P ν z) {z : ℍ | z0.im / 2 < z.im} := by
      unfold th
      refine continuousOn_tsum (u := dom ν (z0.im / 2)) (fun n => ?_) (summable_dom_and_tsum_le ν hε).1
        (fun n z hz => term_le hν hP0 hP1 hε (le_of_lt hz) n)
      apply Continuous.continuousOn
      unfold ee
      have := UpperHalfPlane.continuous_coe
      fun_prop
    exact hc.continuousAt (hU.mem_nhds (by
      show z0.im / 2 < z0.im
      linarith [z0.im_pos]))
  · intro z
    unfold th
    refine tsum_congr fun n => ?_
    congr 1
    rw [UpperHalfPlane.coe_vadd]
    have hint : ee ((n : ℂ) ^ 2 * (((1 : ℝ) : ℂ) + (z : ℂ))) = ee ((n : ℂ) ^ 2 * z) * ee ((n : ℂ) ^ 2) := by
      unfold ee
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h1 : ee ((n : ℂ) ^ 2) = 1 := by
      unfold ee
      have := Complex.exp_int_mul_two_pi_mul_I (n ^ 2)
      rw [← this]
      congr 1
      push_cast
      ring
    rw [hint, h1, mul_one]
  · intro z
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (term_le hν hP0 hP1 z.im_pos le_rfl) (summable_dom_and_tsum_le ν z.im_pos).1
  · intro z
    have hs := summable_dom_and_tsum_le ν z.im_pos
    have hsum : Summable fun n : ℤ => ‖P n * (n : ℂ) ^ ν * ee ((n : ℂ) ^ 2 * z)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (term_le hν hP0 hP1 z.im_pos le_rfl) hs.1
    rw [one_mul]
    calc ‖th P ν z‖ ≤ ∑' n : ℤ, ‖P n * (n : ℂ) ^ ν * ee ((n : ℂ) ^ 2 * z)‖ :=
          norm_tsum_le_tsum_norm hsum
      _ ≤ ∑' n, dom ν z.im n :=
          hsum.tsum_le_tsum (term_le hν hP0 hP1 z.im_pos le_rfl) hs.1
      _ ≤ _ := hs.2
end GlobalTheory.CompanionTheory.ThetaBound
