-- Prove2me | Theorems.hex_08.hex_44.Thm_P2M_GlobalTheory_T_endSpanned_of_isIrrSub_of_isAlgClosed__929313a8fa03
-- name    : P2M_GlobalTheory_T_endSpanned_of_isIrrSub_of_isAlgClosed__929313a8fa03
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:24.774988+00:00
-- url     : https://prove2.me/theorems/08441d82-585b-5f89-80f6-a897b1e6b0d9
-- title:
--   P2 M Global Theory T end Spanned of is Irr Sub of is Alg Closed  929313a8fa03: P2 M Global Theory T end Spanned of is Irr Sub of is Alg Closed  929313a8fa03
-- statement:
--   The P2 M Global Theory T end Spanned of is Irr Sub of is Alg Closed  929313a8fa03 construction uses the P2 M Global Theory T end Spanned of is Irr Sub of is Alg Closed  929313a8fa03 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EndSpannedOfIsIrrSubOfIsAlgClosedStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EndSpannedOfIsIrrSubOfIsAlgClosedStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EndSpannedOfIsIrrSubOfIsAlgClosed
import Mathlib
import Definitions.hex_b3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapMulVecMemOfMemSpan
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducible
import Definitions.hex_55.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EndSpannedOfIsIrrSubOfIsAlgClosedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.SplitField
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_endSpanned_of_isIrrSub_of_isAlgClosed__929313a8fa03 : ∀ {Γ E : Type} [Group Γ] [Field E] [IsAlgClosed E] {a : ℕ} (σ : Γ →* GL (Fin a) E) (U : Submodule E (Fin a → E)), IsIrrSub σ U → EndSpanned σ U := by sorry

alias «GlobalTheory».«T».«endSpanned_of_isIrrSub_of_isAlgClosed'» := P2M_GlobalTheory_T_endSpanned_of_isIrrSub_of_isAlgClosed__929313a8fa03
