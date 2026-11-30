-- Prove2me | Theorems.hex_2d.hex_b4.Thm_GlobalTheory_tsum_subtype_and_eq_ite
-- name    : GlobalTheory.tsum_subtype_and_eq_ite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:40:38.17264+00:00
-- url     : https://prove2.me/theorems/2db43083-a361-5e5d-aec1-1c94e7dc6610
-- title:
--   Global Theory: tsum subtype and eq ite
-- statement:
--   The Global Theory construction uses the tsum subtype and eq ite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MassPairingClassBounds.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MassPairingClassBounds.lean#L14-L33

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_47.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianTotalMassLeGenericMassStatement
import Definitions.hex_d6.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverRelationUniquenessStatement
import Definitions.hex_01.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassPairingClassBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
open GlobalTheory

theorem GlobalTheory.tsum_subtype_and_eq_ite {α : Type*} (S : Set α) (p q : α → Prop) (f : α → ℝ≥0∞)
    (h : ∀ t ∈ S, p t ↔ q t) :
    (∑' t : {t // t ∈ S ∧ p t}, f t.1) = ∑' t : S, (if q t.1 then f t.1 else 0) := by sorry
