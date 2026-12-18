-- Prove2me | solution 1 for GlobalTheory.Fc.Cv.row_level_valuations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T22:33:22.116158+00:00
-- url     : https://prove2.me/submissions/373fa067-d134-4df7-b9c2-b770c0061434

import Mathlib
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelPrimeColumnValuationsAtBundlePoints
import Definitions.hex_f9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClosingTrueCols
import Definitions.hex_82.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PropertyAtConstructedPointsOfTrueColumnsViewStatement
import Definitions.hex_8e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeColumnValuationsBundlePointsOverColumn
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_12.hex_87.Thm_Formalism_L2_Th1_F_Hk1_row
import Theorems.hex_1e.hex_45.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_of_all
import Theorems.hex_db.hex_b2.Thm_Formalism_MainNotions_DIV_Ev_of_all
import Theorems.hex_f0.hex_a4.Thm_Formalism_MainNotions_Pk_EvD_of_all
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_f6.hex_5f.Thm_GlobalTheory_Fc_validForConstructedPointClasses_eventuallyWorkingClass
import Theorems.hex_02.hex_1f.Thm_GlobalTheory_LvT_Built_TrueCols_closing_true_cols
import Theorems.hex_96.hex_2d.Thm_GlobalTheory_Mem_Top_Bl_StepW_of_all
import Theorems.hex_e9.hex_94.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_of_all
import Theorems.hex_6e.hex_b0.Thm_GlobalTheory_MomOne_FormalMul_hs
import Theorems.hex_57.hex_b8.Thm_GlobalTheory_T_property_at_constructedPoints_of_trueColumnsView


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Fc.Cv NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.Cv
namespace GlobalTheory.Fc.Cv
theorem _root_.solution : ∀ (Q : V4.Slot), OverCols Q → ∀ (Bd : BdT) (Lk : LkT Bd), AllBundlePointProperties.LevelPrimeColumnValuationsAtBundlePoints Q Lk := by
  intro Q hQ Bd Lk
  refine Row0.row (H := EvC fun D O => ∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion5Sharp D u ∧ Formalism.L2.G.Adm2InU.TwistedColumnBoundAtT O.X O.ex.tw u)
    (validForConstructedPointClasses_eventuallyWorkingClass (EvP.of_all fun _ K _ β hβ => ?_)) Lk
  refine GlobalTheory.T.property_at_constructedPoints_of_trueColumnsView (fun D O => ∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion5Sharp D u ∧ Formalism.L2.G.Adm2InU.TwistedColumnBoundAtT O.X O.ex.tw u) ?_ K β
    (hQ _ _ _ _ _ hβ)
  intro B f T w Z O nch hv hs _ u
  rw [hv.tw_eq]
  exact GlobalTheory.LvT.Built.TrueCols.closing_true_cols w.I w.ok hv.jets hs w.l Z w.l0 O.X u
end GlobalTheory.Fc.Cv
