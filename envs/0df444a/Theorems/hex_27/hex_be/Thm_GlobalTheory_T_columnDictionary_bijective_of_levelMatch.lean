-- Prove2me | Theorems.hex_27.hex_be.Thm_GlobalTheory_T_columnDictionary_bijective_of_levelMatch
-- name    : GlobalTheory.T.columnDictionary_bijective_of_levelMatch
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:27:06.946319+00:00
-- url     : https://prove2.me/theorems/27bea376-6f79-5657-ade0-56d6b250721f
-- title:
--   T: column Dictionary bijective of level Match
-- statement:
--   The T construction uses the column Dictionary bijective of level Match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ColumnDictionaryBijectiveOfLevelMatchStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ColumnDictionaryBijectiveOfLevelMatchStatement.lean#L8-L9

import Mathlib
import Definitions.hex_3f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnDictionaryBijectiveOfLevelMatch
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_6a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnDictionaryBijectiveOfLevelMatchStatement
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

theorem GlobalTheory.T.columnDictionary_bijective_of_levelMatch : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (F : Formalism.L2.Forms.Forms0 D u) (Tr : Transport X u F) (hK : X.LevelSubgroupCharacter), (∀ a, Tr.ιA (sigA X.B.I a) = Formalism.UG.sigR (Formalism.L2.Forms.sigD D) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) (Tr.ιA a)) → LevelMatch X Tr hK → ColDictBij X Tr hK := by sorry
