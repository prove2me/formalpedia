-- Prove2me | Theorems.hex_27.hex_49.Thm_GlobalTheory_K5_NotPow_not_pow_mod_max
-- name    : GlobalTheory.K5.NotPow.not_pow_mod_max
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:48:48.359546+00:00
-- url     : https://prove2.me/theorems/2749e24b-00fe-51b2-b11c-1dc920cbb770
-- title:
--   Not Pow: not pow mod max
-- statement:
--   The Not Pow construction uses the not pow mod max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerParameterNotPowModMaximalIdealAdjoinAlgebra.lean#L205-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerParameterNotPowModMaximalIdealAdjoinAlgebra.lean#L205-L315

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_c4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatement
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_f8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePidSubalgebraDivPadicIntStatement
import Definitions.hex_19.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorValuationPrimeDvdPowSubOfFinitePaStatement
import Definitions.hex_62.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsFieldAndPthRootsOfLocalAlgFrobeniusFixedStatement
import Definitions.hex_47.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivMemSubalgebraOfValuationLeOneOfUniformizerStatement
import Definitions.hex_29.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerParameterNotPowModMaximalIdealAdjoinAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.NotPow

theorem GlobalTheory.K5.NotPow.not_pow_mod_max : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
  ∀ S : Finset Ω, (∀ s ∈ S, IsAlgZp p s) →
  ∀ y ∈ Subfield.closure (Set.range (algebraMap (O0 p) Ω) ∪ (S : Set Ω)), IsInt p y →
    ¬ ∃ m : ℕ, 0 < m ∧ IsInt p ((y ^ p - algebraMap (O0 p) Ω (qO p)) ^ m / (p : Ω)) := by sorry
