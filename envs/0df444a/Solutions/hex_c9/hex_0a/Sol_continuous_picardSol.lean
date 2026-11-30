-- Prove2me | solution 1 for continuous_picardSol
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:51:45.318036+00:00
-- url     : https://prove2.me/submissions/07182042-2ddb-4e6b-bda2-499b25a0a8ed

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_41.hex_a1.Thm_continuous_picardTerm
public import Theorems.hex_87.hex_c9.Thm_norm_picardTerm_le_of_abs_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
variable [CompleteSpace 𝔸]
theorem _root_.solution {C : ℝ → 𝔸} (hC : Continuous C) {M : ℝ} (hM : ∀ t, ‖C t‖ ≤ M) :
    Continuous (picardSol C) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hcont : ContinuousOn (picardSol C) (Icc (-(|t| + 1)) (|t| + 1)) := by
    apply continuousOn_tsum (fun n => (continuous_picardTerm hC n).continuousOn)
      ((Real.summable_pow_div_factorial (M * (|t| + 1))).mul_left ‖(1 : 𝔸)‖)
    intro n s hs
    exact norm_picardTerm_le_of_abs_le hM n (abs_le.2 hs)
  apply hcont.continuousAt
  apply Icc_mem_nhds
  · have := abs_nonneg t; have := neg_abs_le t; linarith
  · have := le_abs_self t; linarith
