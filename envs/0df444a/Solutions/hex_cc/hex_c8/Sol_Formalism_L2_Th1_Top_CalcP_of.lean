-- Prove2me | solution 1 for Formalism.L2.Th1.Top.CalcP_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:00:41.891341+00:00
-- url     : https://prove2.me/submissions/cfcfb8f3-968a-4417-b15d-d7c508da7bb3

import Definitions.hex_45.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_PairsK
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Definitions.hex_06.hex_7d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
import Theorems.hex_99.hex_df.Thm_Formalism_L2_Th1_Top_CalcPAux_em_sum
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_Th1_Top_CalcPAux_em_prod
import Theorems.hex_f9.hex_6d.Thm_Formalism_L2_Th1_Top_CalcPAux_diag_int
import Theorems.hex_37.hex_40.Thm_Formalism_L2_Th1_Top_CalcPAux_isUnit_of_norm
import Theorems.hex_26.hex_cf.Thm_Formalism_L2_Th1_Top_CalcPAux_selfadj
import Theorems.hex_93.hex_b3.Thm_Formalism_L2_Th1_Top_CalcPAux_two_units
import Theorems.hex_6d.hex_23.Thm_Formalism_L2_Th1_Top_CalcPAux_dense
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_0e.hex_7c.Thm_Formalism_L2_Th1_A_shortInv
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_0d.hex_9e.Thm_Formalism_L2_Th1_C_binomClosed
import Theorems.hex_10.hex_59.Thm_Formalism_L2_Th1_C_curveEndoUnitBall
import Theorems.hex_5a.hex_3d.Thm_Formalism_L2_Th1_C_curve_frame_unit_ball
import Theorems.hex_26.hex_f0.Thm_Formalism_L2_Th1_C_intBinomScalar
import Theorems.hex_6b.hex_79.Thm_Formalism_L2_Th1_C_unit_ball_closed
import Theorems.hex_60.hex_30.Thm_Formalism_L2_Th1_D_BrC_norm_two
import Theorems.hex_51.hex_40.Thm_Formalism_L2_Th1_D_BrC_two_units
import Theorems.hex_13.hex_f0.Thm_Formalism_L2_Th1_D_EAux_norm_two
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
import Theorems.hex_11.hex_fc.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_lt
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
import Theorems.hex_07.hex_54.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_one_of_close
import Theorems.hex_96.hex_91.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_two
import Theorems.hex_8a.hex_d3.Thm_Formalism_L2_Th1_D_OrbitCoverLemmas_norm_two
import Theorems.hex_fa.hex_96.Thm_Formalism_L2_Th1_E_ScaledModelNorms_norm_two
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_9f.hex_f8.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_norm_eq_one_of_quad
import Theorems.hex_d1.hex_c2.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_norm_two
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.L2.Th1.D (normInt)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_lt normZ_one normZ_le norm_one_of_close)
open Formalism.G (unitBall)
open CalcPAux
namespace Formalism.L2.Th1.Top
theorem _root_.solution (hD : CMDatum) : CalcP := by
  intro dK L hmod hcm p _ h5 ι hW
  have hp2 : p ≠ 2 := by omega
  have h2 : ‖(2 : ℂ_[p])‖ = 1 := OrthogonalGaussModelNormLemmas.norm_two p hp2
  have hM : Formalism.L2.Th1.A.IntModel (curveL p L ι) :=
    ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1⟩
  obtain ⟨-, hFr, hF1⟩ := Formalism.L2.Th1.C.curve_frame_unit_ball ℂ_[p] h2 _ hM (ι (Formalism.L2.Th1.F.s2 L))
  have hb2 : (curveL p L ι).b₂ = 0 := (Formalism.L2.Th1.A.shortInv ℂ_[p] _ _).1
  let _ : StarRing (OO ι hmod) := starOO ι hmod
  have key := (Formalism.L2.Th1.C.curveEndoUnitBall ℂ_[p] h2 _ hM (ι (Formalism.L2.Th1.F.s2 L)) (OO ι hmod)
    (tau ι hmod)
    (continuous_fst.comp continuous_subtype_val)
    (Continuous.subtype_mk (continuous_swap.comp continuous_subtype_val) _)
    (fun z hz => selfadj ι hmod hp2 z.2 (congrArg Subtype.val hz))
    (isUnit_of_norm ι hmod 2 h2 h2)
    (two_units ι hmod h5)
    (Dn ι hmod) (dense ι hmod)
    (by
      intro α hα
      obtain ⟨⟨m, n⟩, hN, hα⟩ := hα
      obtain ⟨S, neg, xP, yP, g1, g2, g3, g4, g5⟩ := hD dK L hmod hcm p ι hW m n hN
      have t1 : tau ι hmod α = ι ((m : ℂ) + (n : ℂ) * omegaK dK) := congrArg Prod.fst hα
      have t2 : tau ι hmod (star α) = ι ((m : ℂ) + (n : ℂ) * (1 - omegaK dK)) :=
        congrArg Prod.snd hα
      refine ⟨S, inferInstance, neg, xP, yP, ?_, g2, g3, ?_, ?_, ?_, ?_⟩
      · rw [t1]
        exact g1
      · rw [t1, t2]
        exact g4
      · rw [t1]
        exact OrthogonalGaussModelNormLemmas.norm_eq_one_of_quad (em_sum ι (m, n)) (em_prod ι hmod (m, n)) (normZ_one hN)
      · rw [hb2]
        simp
      · rw [t1, t2]
        exact g5)).1
  refine ⟨hFr, hF1, fun a b hab => ?_, fun a ha => ?_⟩
  · have h := key ⟨(a, b), hab⟩
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · have hz : a ∈ closure (Set.range (fun n : ℤ => (n : ℂ_[p]))) := diag_int ι hmod hp2 ha
    exact closure_minimal (s := Set.range (fun n : ℤ => (n : ℂ_[p])))
      (t := {z : ℂ_[p] | Formalism.L2.Th1.C.IsBinomScalar (unitBall ℂ_[p]) z})
      (by
        rintro _ ⟨n, rfl⟩
        exact Formalism.L2.Th1.C.intBinomScalar ℂ_[p] _ n)
      (Formalism.L2.Th1.C.binomClosed ℂ_[p] _ (Formalism.L2.Th1.C.unit_ball_closed ℂ_[p])) hz
end Formalism.L2.Th1.Top
