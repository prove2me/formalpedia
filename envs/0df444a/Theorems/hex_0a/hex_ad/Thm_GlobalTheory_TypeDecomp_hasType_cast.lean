-- Prove2me | Theorems.hex_0a.hex_ad.Thm_GlobalTheory_TypeDecomp_hasType_cast
-- name    : GlobalTheory.TypeDecomp.hasType_cast
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:10:35.2958+00:00
-- url     : https://prove2.me/theorems/0aadd548-56fb-5963-b125-7f8bc456bc5f
-- title:
--   Type Decomp: has Type cast
-- statement:
--   The Type Decomp construction uses the has Type cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralLeSumTypes.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralLeSumTypes.lean#L22-L25

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Definitions.hex_78.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFlagIsotropicSelfDual
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHasFlag
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralLeSumTypes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.TypeDecomp

theorem GlobalTheory.TypeDecomp.hasType_cast (I : AutInst) (x : I.GA) {a a' : ℕ} (h : a' = a) (j : Fin a → ℕ) (τ : Fin a → ℝ)
    (H : HasType I x j τ) : ∃ τ', HasType I x (fun i : Fin a' => j (Fin.cast h i)) τ' := by sorry
