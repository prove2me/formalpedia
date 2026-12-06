-- Prove2me | Theorems.hex_18.hex_b5.Thm_GlobalTheory_T_columnDictionary_into_stepZeroForms
-- name    : GlobalTheory.T.columnDictionary_into_stepZeroForms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:26:10.405298+00:00
-- url     : https://prove2.me/theorems/18b5c8f4-7e36-51dd-bf35-4d53b571f385
-- title:
--   T: column Dictionary into step Zero Forms
-- statement:
--   The T construction uses the column Dictionary into step Zero Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ColumnDictionaryIntoStepZeroFormsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ColumnDictionaryIntoStepZeroFormsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_08.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnDictionaryIntoStepZeroForms
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_c3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnDictionaryIntoStepZeroFormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.columnDictionary_into_stepZeroForms : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (F : Formalism.L2.Forms.Forms0 D u) (Tr : Transport X u F) (hK : X.LevelSubgroupCharacter), (∀ a, Tr.ιA (sigA X.B.I a) = Formalism.UG.sigR (Formalism.L2.Forms.sigD D) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) (Tr.ιA a)) → LevelMatch X Tr hK → ColDictInto X Tr hK := by sorry
