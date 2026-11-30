-- Prove2me | Theorems.hex_21.hex_21.Thm_GlobalTheory_T_sizes_sizeCond_sizeQD_sizePde
-- name    : GlobalTheory.T.sizes_sizeCond_sizeQD_sizePde
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:51:30.420947+00:00
-- url     : https://prove2.me/theorems/2121f50b-bc3a-5a34-87f2-95c4cddd75a6
-- title:
--   T: sizes size Cond size QD size Pde
-- statement:
--   The T construction uses the sizes size Cond size QD size Pde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowCondQdPdeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowCondQdPdeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_bb.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowCondQdPde
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowCondQdPdeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sizes_sizeCond_sizeQD_sizePde : SzRow (fun _ _ L => SizeCond L ∧ SizeQD L ∧ SizePde L) := by sorry
