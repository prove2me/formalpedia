-- Prove2me | solution 1 for Formalism.L2.Th1.Top.kernel_bounds_joint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:24:13.480131+00:00
-- url     : https://prove2.me/submissions/860c3ca3-2e6b-438a-aebe-f95690f671a7

import Definitions.hex_1f.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_GoodModelAll
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_c5.hex_31.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Several
import Definitions.hex_37.hex_34.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CurveIntegerMultiplicationSeries
import Definitions.hex_7a.hex_0a.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_InVarAddInVarNeZero
import Definitions.hex_0c.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_KJoint
import Theorems.hex_7f.hex_40.Thm_Formalism_L2_Th1_Top_KJ_phC_eq
import Theorems.hex_b4.hex_81.Thm_Formalism_L2_Th1_Top_KJ_phSum_one
import Theorems.hex_4a.hex_dd.Thm_Formalism_L2_Th1_Top_KJ_toZ_thetaProd
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_31.hex_08.Thm_Formalism_L2_Th1_B_ParO_fExp_zero
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_43.hex_a7.Thm_Formalism_L2_Th1_B_fExp_add
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_35.hex_ed.Thm_Formalism_L2_Th1_C_WeierstrassCurveSeries_logPair
import Theorems.hex_3e.hex_cf.Thm_Formalism_L2_Th1_E_AnaSys_cc_phL
import Theorems.hex_e3.hex_fe.Thm_Formalism_L2_Th1_E_Tor_cc_phL
import Theorems.hex_71.hex_18.Thm_Formalism_L2_Th1_E_prodInt
import Theorems.hex_b9.hex_00.Thm_Formalism_L2_Th1_E_th0Analytic
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.G (unitBall)
namespace Formalism.L2.Th1.Top
theorem _root_.solution : KernelJoint := by
  intro p _ L ι hp2 hW n _ ω₀ hω hω2 κ _ r s N hr hN hpN hs
  have hlp := Formalism.L2.Th1.C.WeierstrassCurveSeries.logPair (curveL p L ι)
  obtain ⟨hl0, -, hv0, -, hlv⟩ := hlp
  have hph : PowerSeries.constantCoeff (Formalism.L2.Th1.E.phL p L ι) = 0 :=
    Formalism.L2.Th1.E.AnaSys.cc_phL p L ι
  have hT := (Formalism.L2.Th1.E.th0Analytic p L ι hp2 hW ω₀ hω hω2).2
  obtain ⟨e1, hInt⟩ := Formalism.L2.Th1.E.prodInt ℂ_[p] κ n (Formalism.L2.Th1.E.phL p L ι) r
    (fun k i => Formalism.L2.Th1.B.fExp (Formalism.L2.Th1.E.phL p L ι) *
      Formalism.L2.Th1.E.inU p L ι (Formalism.L2.Th1.F.opU L (s k i) (Formalism.L2.Th1.F.th0 L (ω₀ / 2))))
    hph hr (fun k i => (hT (s k i) N hN hpN (hs k i)).1)
  refine ⟨_, fun d => hInt d, ?_⟩
  rw [KJ.phC_eq, KJ.phSum_one]
  change _ = Formalism.L2.Th1.G.toZ _ (Formalism.DworkPowerSeriesWeights.mvExp _ * _)
  rw [← e1, KJ.toZ_thetaProd hv0]
  unfold thetaZ
  congr 1
  funext k i
  change _ = PowerSeries.subst _ (Formalism.L2.Th1.B.fExp (-(Formalism.L2.Th1.E.phL p L ι)) * _)
  rw [← mul_assoc, ← Formalism.L2.Th1.B.fExp_add (by rw [map_neg]; exact neg_eq_zero.2 hph) hph,
    neg_add_cancel, Formalism.L2.Th1.B.ParO.fExp_zero, one_mul]
  unfold Formalism.L2.Th1.E.inU
  rw [PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hl0)
    (PowerSeries.HasSubst.of_constantCoeff_zero' hv0), hlv]
  exact (PowerSeries.X_subst _).symm
end Formalism.L2.Th1.Top
