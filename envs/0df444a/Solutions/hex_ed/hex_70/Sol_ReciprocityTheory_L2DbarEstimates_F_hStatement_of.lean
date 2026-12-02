-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.F.hStatement_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:41:22.154745+00:00
-- url     : https://prove2.me/submissions/2062b717-c051-41ce-8f55-954732c09d96

import Definitions.hex_a0.hex_c4.Def_ReciprocityTheory_L2DbarEstimates_Localization_SSmooth
import Definitions.hex_b6.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_Localization_MultAdj
import Definitions.hex_c2.hex_0b.Def_ReciprocityTheory_L2DbarEstimates_Localization_Cutoff
import Definitions.hex_aa.hex_a2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightRel
import Definitions.hex_da.hex_fa.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBack
import Definitions.hex_02.hex_2a.Def_ReciprocityTheory_L2DbarEstimates_Localization_Localize
import Definitions.hex_61.hex_22.Def_ReciprocityTheory_L2DbarEstimates_Localization_Extend
import Definitions.hex_1a.hex_35.Def_ReciprocityTheory_L2DbarEstimates_Localization_IntegrableFd
import Definitions.hex_9f.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_ChartFlat
import Definitions.hex_3a.hex_ba.Def_ReciprocityTheory_L2DbarEstimates_Localization_Imports
import Definitions.hex_a1.hex_c6.Def_ReciprocityTheory_L2DbarEstimates_Localization_PrimZeroOfNonpos
import Definitions.hex_41.hex_9b.Def_ReciprocityTheory_L2DbarEstimates_Localization_DerivSmoothTransitionOfOneLt
import Definitions.hex_73.hex_75.Def_ReciprocityTheory_L2DbarEstimates_Localization_ShellCeilEq
import Definitions.hex_7a.hex_95.Def_ReciprocityTheory_L2DbarEstimates_Localization_LeviZCoordChart
import Definitions.hex_6c.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_Localization_Choice
import Definitions.hex_13.hex_06.Def_ReciprocityTheory_L2DbarEstimates_Localization_Primed
import Definitions.hex_60.hex_5f.Def_ReciprocityTheory_L2DbarEstimates_Localization_Closure
import Definitions.hex_bc.hex_ee.Def_ReciprocityTheory_L2DbarEstimates_Localization_KPsiHasCompactSupport
import Definitions.hex_33.hex_cc.Def_ReciprocityTheory_L2DbarEstimates_Localization_SplitTest
import Definitions.hex_0d.hex_bb.Def_ReciprocityTheory_L2DbarEstimates_Localization_Locality
import Definitions.hex_4b.hex_97.Def_ReciprocityTheory_L2DbarEstimates_Localization_TestIneq
import Definitions.hex_c8.hex_65.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_RegMDbEqZeroOfNotMem
import Definitions.hex_f8.hex_77.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_Hormander
import Definitions.hex_c7.hex_91.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_HStatementOf
import Theorems.hex_23.hex_8d.Thm_ReciprocityTheory_L2DbarEstimates_F_chartFlat
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_c3.hex_bf.Thm_ReciprocityTheory_L2DbarEstimates_F_choice
import Theorems.hex_92.hex_2b.Thm_ReciprocityTheory_L2DbarEstimates_F_closureIneq
import Theorems.hex_2c.hex_07.Thm_ReciprocityTheory_L2DbarEstimates_F_cutoff
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens
import Theorems.hex_3b.hex_3b.Thm_ReciprocityTheory_L2DbarEstimates_F_extend
import Theorems.hex_d9.hex_d1.Thm_ReciprocityTheory_L2DbarEstimates_F_flatGraph
import Theorems.hex_b5.hex_a1.Thm_ReciprocityTheory_L2DbarEstimates_F_hormander
import Theorems.hex_1d.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_F_kSub
import Theorems.hex_eb.hex_92.Thm_ReciprocityTheory_L2DbarEstimates_F_leviNormSq
import Theorems.hex_af.hex_93.Thm_ReciprocityTheory_L2DbarEstimates_F_locality
import Theorems.hex_43.hex_bc.Thm_ReciprocityTheory_L2DbarEstimates_F_localize
import Theorems.hex_8c.hex_85.Thm_ReciprocityTheory_L2DbarEstimates_F_multAdj
import Theorems.hex_47.hex_f4.Thm_ReciprocityTheory_L2DbarEstimates_F_multDiv
import Theorems.hex_94.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_F_multS
import Theorems.hex_69.hex_31.Thm_ReciprocityTheory_L2DbarEstimates_F_primedIneq
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_f9.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_F_regM
import Theorems.hex_63.hex_4d.Thm_ReciprocityTheory_L2DbarEstimates_F_sbarDbar
import Theorems.hex_93.hex_a7.Thm_ReciprocityTheory_L2DbarEstimates_F_shell
import Theorems.hex_a9.hex_f9.Thm_ReciprocityTheory_L2DbarEstimates_F_splitTest
import Theorems.hex_9c.hex_61.Thm_ReciprocityTheory_L2DbarEstimates_F_testIneq
import Theorems.hex_86.hex_2e.Thm_ReciprocityTheory_L2DbarEstimates_F_unweightBack
import Theorems.hex_97.hex_2e.Thm_ReciprocityTheory_L2DbarEstimates_F_unweightRel
import Theorems.hex_de.hex_d9.Thm_ReciprocityTheory_L2DbarEstimates_F_weakSSmooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
namespace ReciprocityTheory.L2DbarEstimates.F
theorem _root_.solution (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (hAP : APStatement n M) (hTIbp : TStarIbpStatement n M) (hChain : ChainStatement n M)
    (hReg : C.RegStatement) (hGraph : B.GraphSt (V n) MeasureTheory.volume ℝ)
    (hSmooth : B.SmoothSt (V n) MeasureTheory.volume) (hSupp : B.SupportSt (V n) MeasureTheory.volume)
    (hStd : B.StdSt (V n) MeasureTheory.volume) : HStatement n M :=
  hormander n M
    (testIneq n M
      (choice n M chi (psi n M) (shell n M) (leviNormSq n M) hChain)
      (primedIneq n M hAP)
      (closureIneq n M
        (dens n M (cutoff n M (multAdj n M) (multS n M)) (unweightRel n M) (unweightBack n M)
          (localize n M (multDiv n M) (multS n M))
          (chartFlat n M (extend n M) (flatGraph n hGraph hSmooth hSupp hStd))))
      (splitTest n M (kSub n M) (weakSSmooth n M) (sbarDbar n M) hTIbp)
      (locality n M) (weakSSmooth n M) (sbarDbar n M))
    (regM n M hReg (extend n M))
end ReciprocityTheory.L2DbarEstimates.F
