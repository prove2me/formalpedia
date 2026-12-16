-- Prove2me | solution 1 for GlobalTheory.T.weight_point_of_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:54:03.178596+00:00
-- url     : https://prove2.me/submissions/68b04ac7-c371-4dfa-b29f-5625dda08716

import Mathlib
import Definitions.hex_0d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPointOfSize
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_88.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPointOfSizeStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_e6.hex_28.Thm_GlobalTheory_RefSum_DivWt_wtPt_of_size


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RefSum GlobalTheory.CovTop GlobalTheory.BigTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Size → WtPt := by
  first | exact @GlobalTheory.RefSum.DivWt.wtPt_of_size | exact GlobalTheory.RefSum.DivWt.wtPt_of_size | (intros; apply GlobalTheory.RefSum.DivWt.wtPt_of_size <;> assumption)
end _root_.GlobalTheory.T
