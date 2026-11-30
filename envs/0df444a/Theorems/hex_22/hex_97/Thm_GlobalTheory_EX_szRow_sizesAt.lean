-- Prove2me | Theorems.hex_22.hex_97.Thm_GlobalTheory_EX_szRow_sizesAt
-- name    : GlobalTheory.EX.szRow_sizesAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:57:20.603203+00:00
-- url     : https://prove2.me/theorems/2297d945-1a1c-5bbb-bc36-f2a6d2138e77
-- title:
--   EX: sz Row sizes At
-- statement:
--   The EX construction uses the sz Row sizes At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowElevenLeSplitBound.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowElevenLeSplitBound.lean#L38-L46

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_d5.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowAndImp
import Definitions.hex_c1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowRankSizesStatement
import Definitions.hex_33.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowSizeKRelStatement
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowCondQdPdeStatement
import Definitions.hex_e4.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowLaRhoBotStatement
import Definitions.hex_ca.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceSizeEtaStatement
import Definitions.hex_d3.hex_55.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceSizeNodesStatement
import Definitions.hex_38.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceSizeLstarStatement
import Definitions.hex_c0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowSizeDelStatement
import Definitions.hex_e9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowSizeWSizeBmSizeXppStatement
import Definitions.hex_9d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowSizeGSizeWordsStatement
import Definitions.hex_07.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowElevenLeSplitBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX

theorem GlobalTheory.EX.szRow_sizesAt : SzRow (fun _ _ L => SizesAt L) := by sorry
