-- Prove2me | solution 1 for GlobalTheory.logWeight_le_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:20:20.974975+00:00
-- url     : https://prove2.me/submissions/ed24ddfb-c886-45a1-a6f4-f3cce5ba5e7b

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
import Definitions.hex_d4.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ContinuousNormMulOneAddAbsLogPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open Filter Metric Function Asymptotics
open scoped Topology
namespace GlobalTheory
theorem _root_.solution {κ : Type*} (S : Finset κ) (z : κ → ℂ) :
    lwP₂ S z ≤ ∏ j ∈ S, (1 + |Real.log ‖z j‖|) := by
  classical
  show 1 + ∑ j ∈ S, |Real.log ‖z j‖| ≤ _
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0 : 0 ≤ ∑ j ∈ s, |Real.log ‖z j‖| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have ha0 := abs_nonneg (Real.log ‖z a‖)
    have h1 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 + |Real.log ‖z a‖|)
    nlinarith [mul_nonneg ha0 h0]
end GlobalTheory
