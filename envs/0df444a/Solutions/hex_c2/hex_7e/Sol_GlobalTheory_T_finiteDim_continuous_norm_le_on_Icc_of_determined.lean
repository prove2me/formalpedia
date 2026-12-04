-- Prove2me | solution 1 for GlobalTheory.T.finiteDim_continuous_norm_le_on_Icc_of_determined
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:52:37.677878+00:00
-- url     : https://prove2.me/submissions/711676b7-d14f-453a-83c8-30ec44f6ac39

import Mathlib
import Definitions.hex_27.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimContinuousNormLeOnIccOfDetermined
import Definitions.hex_55.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemExpSolCons
import Definitions.hex_84.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimContinuousNormLeOnIccOfDeterminedStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_04.hex_56.Thm_GlobalTheory_finiteDim_norm_le_on_Icc_of_determined


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V : Submodule ℂ (ℝ → ℂ)), FiniteDimensional ℂ V → (∀ f ∈ V, Continuous f) → ∀ ℓ : ℝ, 0 < ℓ →
    (∀ f ∈ V, (∀ x ∈ Set.Icc 0 ℓ, f x = 0) → f = 0) → ∀ R : ℝ, ∃ C : ℝ, ∀ f ∈ V, ∀ M : ℝ,
      (∀ x ∈ Set.Icc 0 ℓ, ‖f x‖ ≤ M) → ∀ t ∈ Set.Icc (-R) R, ‖f t‖ ≤ C * M := by
  first | exact @GlobalTheory.finiteDim_norm_le_on_Icc_of_determined | exact GlobalTheory.finiteDim_norm_le_on_Icc_of_determined | (intros; apply GlobalTheory.finiteDim_norm_le_on_Icc_of_determined <;> assumption)
end _root_.GlobalTheory.T
