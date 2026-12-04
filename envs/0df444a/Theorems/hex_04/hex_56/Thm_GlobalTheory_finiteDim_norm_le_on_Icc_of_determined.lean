-- Prove2me | Theorems.hex_04.hex_56.Thm_GlobalTheory_finiteDim_norm_le_on_Icc_of_determined
-- name    : GlobalTheory.finiteDim_norm_le_on_Icc_of_determined
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:44:44.624656+00:00
-- url     : https://prove2.me/theorems/04566cbe-4cf2-5c80-b2fd-4e2f3dc8581d
-- title:
--   Global Theory: finite Dim norm le on Icc of determined
-- statement:
--   The Global Theory construction uses the finite Dim norm le on Icc of determined property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimContinuousNormLeOnIccOfDetermined.lean#L6-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimContinuousNormLeOnIccOfDetermined.lean#L6-L51

import Definitions.hex_55.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemExpSolCons
import Definitions.hex_27.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimContinuousNormLeOnIccOfDetermined
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open GlobalTheory

theorem GlobalTheory.finiteDim_norm_le_on_Icc_of_determined :
    ∀ (V : Submodule ℂ (ℝ → ℂ)), FiniteDimensional ℂ V → (∀ f ∈ V, Continuous f) → ∀ ℓ : ℝ, 0 < ℓ →
    (∀ f ∈ V, (∀ x ∈ Set.Icc 0 ℓ, f x = 0) → f = 0) → ∀ R : ℝ, ∃ C : ℝ, ∀ f ∈ V, ∀ M : ℝ,
      (∀ x ∈ Set.Icc 0 ℓ, ‖f x‖ ≤ M) → ∀ t ∈ Set.Icc (-R) R, ‖f t‖ ≤ C * M := by sorry
