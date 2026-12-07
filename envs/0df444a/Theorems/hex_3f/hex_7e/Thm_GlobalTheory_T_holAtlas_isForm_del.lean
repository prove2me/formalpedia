-- Prove2me | Theorems.hex_3f.hex_7e.Thm_GlobalTheory_T_holAtlas_isForm_del
-- name    : GlobalTheory.T.holAtlas_isForm_del
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:31:34.962068+00:00
-- url     : https://prove2.me/theorems/3f7eaa65-f17c-5e33-8966-f2bbbb7e24c2
-- title:
--   T: hol Atlas is Form del
-- statement:
--   The T construction uses the hol Atlas is Form del property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolAtlasIsFormDelStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolAtlasIsFormDelStatement.lean#L9-L10

import Mathlib
import Definitions.hex_72.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDel
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_54.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.holAtlas_isForm_del : ∀ {M : Type} [TopologicalSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) (α : A.Fld), A.IsForm α → A.IsForm (A.del α) := by sorry
