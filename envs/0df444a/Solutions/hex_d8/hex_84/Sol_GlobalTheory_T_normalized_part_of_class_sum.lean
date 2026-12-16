-- Prove2me | solution 1 for GlobalTheory.T.normalized_part_of_class_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:30:41.261698+00:00
-- url     : https://prove2.me/submissions/6bc53565-de9e-4df8-ba50-8710520fbc0e

import Mathlib
import Definitions.hex_02.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPartOfClassSum
import Definitions.hex_1c.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RowSideOfCompatibleThetaPair
import Definitions.hex_22.hex_78.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ClassSumPin
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_e3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPartOfClassSumStatement
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_d3.hex_5a.Thm_GlobalTheory_Fc_Ind_pNmj_of_pDiv_of_classSumPin
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Fc GlobalTheory.Fc.Ind GlobalTheory.BigTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (O : Obj D) (c : ℝ) (b : Part D O c), PDiv D O c b → GlobalTheory.ExportPin.ClassSumPin b.pt → PNmj D O c b := by
  first | exact @GlobalTheory.Fc.Ind.pNmj_of_pDiv_of_classSumPin | exact GlobalTheory.Fc.Ind.pNmj_of_pDiv_of_classSumPin | (intros; apply GlobalTheory.Fc.Ind.pNmj_of_pDiv_of_classSumPin <;> assumption)
end _root_.GlobalTheory.T
