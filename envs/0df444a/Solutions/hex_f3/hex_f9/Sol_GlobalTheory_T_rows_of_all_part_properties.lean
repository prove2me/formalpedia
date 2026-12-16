-- Prove2me | solution 1 for GlobalTheory.T.rows_of_all_part_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:35:21.954643+00:00
-- url     : https://prove2.me/submissions/2a556a49-2c02-4d28-86ae-f989afe495c4

import Mathlib
import Definitions.hex_c0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowsOfAllPartProperties
import Definitions.hex_1c.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RowSideOfCompatibleThetaPair
import Definitions.hex_93.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowsOfAllPartPropertiesStatement
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_f4.hex_f0.Thm_GlobalTheory_Fc_Ind_pRows_of_parts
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
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem.Top GlobalTheory.Fc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (O : Obj D) (c : ℝ) (b : Ind.Part D O c), Ind.PFire D O c b → Ind.PRB D O c b → Ind.PPA D O c b → Ind.PFrames D O c b → Ind.PDiv D O c b → Ind.PNmj D O c b → Formalism.BasicNotions.GoodFTAll D → b.pt.Ties → Ind.PRows D O c b := by
  first | exact @GlobalTheory.Fc.Ind.pRows_of_parts | exact GlobalTheory.Fc.Ind.pRows_of_parts | (intros; apply GlobalTheory.Fc.Ind.pRows_of_parts <;> assumption)
end _root_.GlobalTheory.T
