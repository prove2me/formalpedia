-- Prove2me | Theorems.hex_3e.hex_e9.Thm_GlobalTheory_CompanionTheory_FieldAut_trace_galRep
-- name    : GlobalTheory.CompanionTheory.FieldAut.trace_galRep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:08:30.37391+00:00
-- url     : https://prove2.me/theorems/3ee90f25-fc4d-4fe2-b062-c96b33f8382e
-- title:
--   Field Aut: trace gal Rep
-- statement:
--   The Field Aut construction uses the trace gal Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexFieldAutActsHarishChandraCharacters.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexFieldAutActsHarishChandraCharacters.lean#L22-L30

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_e7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFieldAutActsHarishChandraCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FieldAut
variable {G : Type} [Group G]

theorem GlobalTheory.CompanionTheory.FieldAut.trace_galRep (σ : ℂ ≃+* ℂ) (V : FDRep ℂ G) (x : G) :
    LinearMap.trace ℂ _ (galRep σ V x) = σ (V.character x) := by sorry
