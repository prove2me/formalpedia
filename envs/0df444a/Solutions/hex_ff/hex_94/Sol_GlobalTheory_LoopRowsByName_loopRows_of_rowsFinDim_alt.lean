-- Prove2me | solution 1 for GlobalTheory.LoopRowsByName.loopRows_of_rowsFinDim_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:30:33.290468+00:00
-- url     : https://prove2.me/submissions/2677e134-b712-4e0e-8492-316eb624914a

import Definitions.hex_e2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LoopRowOfFiniteDim
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_b2.hex_33.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_TSelF
import Definitions.hex_1d.hex_23.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RanksAndFrameOfTiedClass
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LoopRowsOfRowsFinDim
import Theorems.hex_23.hex_69.Thm_CompanionTheory_Lime_BM_wuDecayOfGap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_ed.hex_64.Thm_GlobalTheory_GapIn_hyp_of_uniqGap
import Theorems.hex_ae.hex_4f.Thm_GlobalTheory_T_bessel_multiplicity_one_large_gap_and_whittaker_bessel
import Theorems.hex_b3.hex_8e.Thm_GlobalTheory_T_discreteSeriesCoef_pointwiseBound_unconditional
import Theorems.hex_1d.hex_5d.Thm_GlobalTheory_T_loopRows_of_large_gap_discreteSeries
import Theorems.hex_11.hex_d0.Thm_GlobalTheory_ranks_and_frame_of_tied_class_alt
import Theorems.hex_40.hex_88.Thm_GlobalTheory_wuDecayOfGap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.ThmSOwn
open GlobalTheory GlobalTheory.LoopRowsByName
namespace GlobalTheory.LoopRowsByName
theorem _root_.solution :
    Formalism.L2.SG.RowsDef.RowsFinDim → (∀ D : D7, RT.MassRatioUnderVolume D) → ∀ (𝒞 : FamClass), _root_.Formalism.L2.TwistSelection 𝒞 →
      ∀ sel : SSel 𝒞, (∀ {eps : ℝ} (Fm : FamP eps), 𝒞 Fm → TuSize Fm) → LoopRowS 3 𝒞 sel := by
  intro hFin hUT 𝒞 hT sel hTu
  exact GlobalTheory.T.loopRows_of_large_gap_discreteSeries (GlobalTheory.GapIn.hyp_of_uniqGap GlobalTheory.T.bessel_multiplicity_one_large_gap_and_whittaker_bessel.1) GlobalTheory.T.bessel_multiplicity_one_large_gap_and_whittaker_bessel.2 GlobalTheory.T.discreteSeriesCoef_pointwiseBound_unconditional
    GlobalTheory.wuDecayOfGap hFin 𝒞 sel hTu (_root_.GlobalTheory.ranks_and_frame_of_tied_class_alt hUT 𝒞 hT).1
end GlobalTheory.LoopRowsByName
