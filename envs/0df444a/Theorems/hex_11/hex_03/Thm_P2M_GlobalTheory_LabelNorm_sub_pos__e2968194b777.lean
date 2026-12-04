-- Prove2me | Theorems.hex_11.hex_03.Thm_P2M_GlobalTheory_LabelNorm_sub_pos__e2968194b777
-- name    : P2M_GlobalTheory_LabelNorm_sub_pos__e2968194b777
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:18:34.774986+00:00
-- url     : https://prove2.me/theorems/11036274-1fa9-570a-beab-0498dd3200e1
-- title:
--   P2 M Global Theory Label Norm sub pos  e2968194b777: P2 M Global Theory Label Norm sub pos  e2968194b777
-- statement:
--   The P2 M Global Theory Label Norm sub pos  e2968194b777 construction uses the P2 M Global Theory Label Norm sub pos  e2968194b777 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFieldCharacterLabelsCompatNormPowInv.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFieldCharacterLabelsCompatNormPowInv.lean#L12-L13

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_c1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFieldCharacterLabelsCompatNormPowInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel
open GlobalTheory GlobalTheory.LabelNorm
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_LabelNorm_sub_pos__e2968194b777 {d : ℕ} (hd : 0 < d) : 0 < p ^ d - 1 := by sorry

alias «GlobalTheory».«LabelNorm».«sub_pos'» := P2M_GlobalTheory_LabelNorm_sub_pos__e2968194b777
