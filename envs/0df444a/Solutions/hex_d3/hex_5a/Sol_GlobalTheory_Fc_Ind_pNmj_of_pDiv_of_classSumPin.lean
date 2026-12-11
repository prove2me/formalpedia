-- Prove2me | solution 1 for GlobalTheory.Fc.Ind.pNmj_of_pDiv_of_classSumPin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T21:01:44.471489+00:00
-- url     : https://prove2.me/submissions/52b30a70-b189-4baa-b3d0-30dc25acc598

import Mathlib
import Definitions.hex_1c.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RowSideOfCompatibleThetaPair
import Definitions.hex_22.hex_78.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ClassSumPin
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_55.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeFamilyAdoptionFourthStatement
import Definitions.hex_02.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPartOfClassSum
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_58.hex_dd.Thm_GlobalTheory_T_lattice_family_adoption_fourth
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
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.Ind
namespace GlobalTheory.Fc.Ind
theorem _root_.solution :
    ∀ (D : D7) (O : Obj D) (c : ℝ) (b : Part D O c),
      PDiv D O c b → GlobalTheory.ExportPin.ClassSumPin b.pt → PNmj D O c b :=
  fun D O _ b hdiv hpin =>
    GlobalTheory.T.lattice_family_adoption_fourth D _ _ _ _ _ _ _ O.ex _ _ _ _ _ _ b.B b.pins b.Rr O.ex.nch_tie hdiv hpin
end GlobalTheory.Fc.Ind
