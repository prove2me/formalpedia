-- Prove2me | solution 1 for GlobalTheory.T.sum_point_of_weight_numerical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T00:58:59.418211+00:00
-- url     : https://prove2.me/submissions/1ad8a78d-75cc-4875-a586-cad2d0aeecf0

import Mathlib
import Definitions.hex_58.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPointOfWeightNumerical
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_3d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPointOfWeightNumericalStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_0b.hex_06.Thm_GlobalTheory_RefSum_sumPt_of_sizes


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
theorem _root_.solution : WtPt → NumPt → SumPt := by
  first | exact @GlobalTheory.RefSum.sumPt_of_sizes | exact GlobalTheory.RefSum.sumPt_of_sizes | (intros; apply GlobalTheory.RefSum.sumPt_of_sizes <;> assumption)
end _root_.GlobalTheory.T
