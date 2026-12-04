-- Prove2me | solution 1 for GlobalTheory.CMUnit.unit_endo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:20:30.811493+00:00
-- url     : https://prove2.me/submissions/ef825180-7fcc-4b18-a071-074868feb2d5

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_30.hex_f5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_EndInt
import Definitions.hex_33.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PhNorm
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_1c.hex_3b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftAnalyticW
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_38.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveFormalFirstLevelHolds
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormPrime
import Theorems.hex_bd.hex_4a.Thm_GlobalTheory_CMUnit_unif_setup
import Theorems.hex_18.hex_4b.Thm_GlobalTheory_CMUnit_exists_norm_prime
import Theorems.hex_bb.hex_f3.Thm_GlobalTheory_CMUnit_hb_odd
import Theorems.hex_a8.hex_2e.Thm_GlobalTheory_CMUnit_endoDatum_model
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_7d.hex_96.Thm_Formalism_L2_KerInert_IwahoriBlocks_coeffIn_g
import Theorems.hex_0c.hex_49.Thm_Formalism_L2_KerInert_IwahoriBlocks_endInt_OK
import Theorems.hex_fa.hex_88.Thm_Formalism_L2_KerInert_IwahoriBlocks_integralMv_of_endInt
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_a4.hex_46.Thm_Formalism_L2_Th1_A_IsDer_map_intCast
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_66.hex_69.Thm_Formalism_L2_Th1_B_KFin_norm_two
import Theorems.hex_2c.hex_dd.Thm_Formalism_L2_Th1_B_KKer_norm_two
import Theorems.hex_1e.hex_5b.Thm_Formalism_L2_Th1_B_Van_endInt_int
import Theorems.hex_46.hex_76.Thm_Formalism_L2_Th1_C_Pts_endInt_add
import Theorems.hex_7f.hex_c9.Thm_Formalism_L2_Th1_C_curveEndoR
import Theorems.hex_78.hex_d3.Thm_Formalism_L2_Th1_C_curveFrame
import Theorems.hex_e7.hex_57.Thm_Formalism_L2_Th1_C_endIntFromDatum
import Theorems.hex_60.hex_30.Thm_Formalism_L2_Th1_D_BrC_norm_two
import Theorems.hex_13.hex_f0.Thm_Formalism_L2_Th1_D_EAux_norm_two
import Theorems.hex_96.hex_91.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_two
import Theorems.hex_8a.hex_d3.Thm_Formalism_L2_Th1_D_OrbitCoverLemmas_norm_two
import Theorems.hex_fa.hex_96.Thm_Formalism_L2_Th1_E_ScaledModelNorms_norm_two
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_a7.hex_e3.Thm_Formalism_L2_Th1_G_WeierstrassCurveSeries_endInt_int
import Theorems.hex_d6.hex_23.Thm_Formalism_L2_Th1_Top_CAux_norm_two
import Theorems.hex_9f.hex_f8.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_norm_eq_one_of_quad
import Theorems.hex_b1.hex_9f.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_norm_int
import Theorems.hex_d1.hex_c2.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_norm_two
import Theorems.hex_5e.hex_fd.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_prod_bar
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_86.hex_e8.Thm_Formalism_MainNotions_UnusedSlot33_HK_norm_int
import Theorems.hex_00.hex_8e.Thm_PI_RayBoundIQW_HData_le
import Theorems.hex_fb.hex_96.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_neg
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.CMUnit
open Formalism.MainNotions.GL3Theta
namespace GlobalTheory.CMUnit
theorem _root_.solution : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p),
    GL3Theta.At D cc δ g → p ≠ 2 → ∀ a : 𝓞 D.host.K, Nat.Coprime (Algebra.norm ℤ a).natAbs p →
    IntegralMv (g.mulBy (GL3Theta.tauK D g.lam (a : D.host.K)) (GL3Theta.Xv ()) : MvPowerSeries Unit ℂ_[p]) := by
  intro D p _ cc δ g hA hp2 a _
  have hOk : g.Ok := hA.2.2.2.2
  obtain ⟨ι, L, hι, hcm, hU, hW⟩ := unif_setup D p cc δ g hA
  have hd4 : D.host.d % 4 = 3 := by have := D.host.hyp.2.2.2.1; omega
  obtain ⟨m, hm⟩ := exists_norm_prime D.host.d p hp2
  obtain ⟨S, neg, xP, yP, hE, hx, hy, hprod⟩ :=
    endoDatum_model D.host.d L hd4 hcm p ι g.W hU hW m 1 hm
  have hb := hb_odd D.host.d L hd4 hcm p hp2 ι g.W hU hW m 1 hm
  set β := ι ((m : ℂ) + ((1 : ℤ) : ℂ) * Formalism.L2.Th1.CM.omegaK D.host.d) with hβ
  set β' := ι ((m : ℂ) + ((1 : ℤ) : ℂ) * (1 - Formalism.L2.Th1.CM.omegaK D.host.d)) with hβ'
  have h2 : ‖(2 : ℂ_[p])‖ = 1 := Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas.norm_two p hp2
  have hsum : β + β' = ((2 * m + 1 : ℤ) : ℂ_[p]) := by
    rw [hβ, hβ', ← map_add]
    have e : ((m : ℂ) + ((1 : ℤ) : ℂ) * Formalism.L2.Th1.CM.omegaK D.host.d) +
        ((m : ℂ) + ((1 : ℤ) : ℂ) * (1 - Formalism.L2.Th1.CM.omegaK D.host.d)) = ((2 * m + 1 : ℤ) : ℂ) := by
      push_cast; ring
    rw [e, map_intCast]
  have hN1 : ‖(Fintype.card S : ℂ_[p]) + 1‖ = 1 := by
    have e := Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas.prod_bar hd4 m 1
    have e' : β * β' = ((Formalism.L2.Th1.D.normInt D.host.d m 1 : ℤ) : ℂ_[p]) := by
      rw [hβ, hβ', ← map_mul, e, map_intCast]
    rw [← hprod, e']
    exact Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas.norm_int p hm
  have hβ1 : ‖β‖ = 1 := Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas.norm_eq_one_of_quad hsum hprod hN1
  have hβinv : β⁻¹ ∈ Formalism.L2.KerInert.IwahoriBlocks.RB p := by
    show ‖β⁻¹‖ ≤ 1
    rw [norm_inv, hβ1, inv_one]
  have hR := Formalism.L2.Th1.C.curveEndoR ℂ_[p] (Formalism.L2.KerInert.IwahoriBlocks.RB p) g.W
    (Formalism.L2.KerInert.IwahoriBlocks.coeffIn_g g hOk) S neg xP yP β β' hE (fun P => hx P) (fun P => hy P) hprod
    hβ1.le hβinv hb
  obtain ⟨hlp, hwp, hAx, hFG, -⟩ := Formalism.L2.Th1.C.curveFrame ℂ_[p] (Formalism.L2.KerInert.IwahoriBlocks.RB p) g.W
    (Formalism.L2.KerInert.IwahoriBlocks.coeffIn_g g hOk)
  have h2R : (2 : ℂ_[p])⁻¹ ∈ Formalism.L2.KerInert.IwahoriBlocks.RB p := by
    show ‖(2 : ℂ_[p])⁻¹‖ ≤ 1
    rw [norm_inv, h2, inv_one]
  have hEβ := Formalism.L2.Th1.C.endIntFromDatum ℂ_[p] (Formalism.L2.KerInert.IwahoriBlocks.RB p) _ _ _ _ _ S neg xP _ _ β β'
    hlp hwp hAx h2R hR
  have hEω : Formalism.L2.Th1.C.EndInt (Formalism.L2.KerInert.IwahoriBlocks.RB p) (Formalism.L2.Th1.A.logSer g.W)
      (Formalism.L2.Th1.A.expSer g.W) (ι (Formalism.L2.Th1.CM.omegaK D.host.d)) := by
    have hm' := Formalism.L2.Th1.G.WeierstrassCurveSeries.endInt_int (Formalism.L2.KerInert.IwahoriBlocks.RB p) _ _ hlp hFG (-m)
    have h := Formalism.L2.Th1.C.Pts.endInt_add hlp hFG hEβ hm'
    have e : β + ((-m : ℤ) : ℂ_[p]) = ι (Formalism.L2.Th1.CM.omegaK D.host.d) := by
      rw [hβ, map_add, map_mul, map_intCast, map_intCast]; push_cast; ring
    rwa [e] at h
  exact Formalism.L2.KerInert.IwahoriBlocks.integralMv_of_endInt g hOk _
    (Formalism.L2.KerInert.IwahoriBlocks.endInt_OK D p g hOk ι hι hEω a)
end GlobalTheory.CMUnit
