-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.vecV_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:21:16.350928+00:00
-- url     : https://prove2.me/submissions/c22e7549-918c-4493-8923-fb57e705dfb7

import Definitions.hex_94.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbSplitPt
import Definitions.hex_e9.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VecVSplit
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_67.hex_8c.Thm_Formalism_FourierDecayAlt_P_B5_ae_inSS
import Theorems.hex_17.hex_79.Thm_Formalism_FourierDecayAlt_P_B5_ckOn_continuousOn
import Theorems.hex_70.hex_2a.Thm_Formalism_FourierDecayAlt_P_B6_ae_inSS
import Theorems.hex_8e.hex_5c.Thm_Formalism_FourierDecayAlt_P_B7_ae_inSS
import Theorems.hex_39.hex_a0.Thm_Formalism_FourierDecayAlt_P_B7_norm_rho_le
import Theorems.hex_1e.hex_eb.Thm_Formalism_FourierDecayAlt_P_B7_norm_xi
import Theorems.hex_1c.hex_52.Thm_Formalism_FourierDecayAlt_P_B7_sgs_mem
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_62.hex_9d.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_ae_inSS
import Theorems.hex_a6.hex_b3.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_fub
import Theorems.hex_c6.hex_59.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_exists_rho
import Theorems.hex_7d.hex_8e.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_haar_good
import Theorems.hex_b6.hex_8f.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_u_inj
import Theorems.hex_09.hex_2d.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_u_lstg
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_67.hex_09.Thm_Formalism_FourierDecayAlt_P_G3_inner_int
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_b6.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_smul
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_dc.hex_54.Thm_Formalism_FourierDecayAlt_P_PBN_gN_bound
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_6d.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_smul
import Theorems.hex_5f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_smul
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_5d.hex_bc.Thm_Formalism_FourierDecayAlt_P_TBBx2_ae_inSS
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_c7.hex_b2.Thm_Formalism_FourierDecayAlt_P_VandermondePolynomialIntegral_fub
import Theorems.hex_87.hex_b9.Thm_Formalism_FourierDecayAlt_P_VandermondePolynomialIntegral_inner_int
import Theorems.hex_d0.hex_b8.Thm_Formalism_FourierDecayAlt_P_VandermondePolynomialIntegral_orbJ_domL
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul
import Theorems.hex_3e.hex_cc.Thm_Formalism_FourierDecayAlt_P_orbital_integral_indep_choice
import Theorems.hex_8f.hex_b5.Thm_Formalism_FourierDecayAlt_P_ptG_spec
import Theorems.hex_6d.hex_73.Thm_Formalism_FourierDecayAlt_P_relevant_points_holds
import Theorems.hex_5e.hex_cf.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_VV_ptMatN_monoP__b18c13a6c4a0
import Theorems.hex_37.hex_dc.Thm_P2M_Formalism_FourierDecayAlt_P_PBE_integrand_aesm__da02ad86309b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
theorem _root_.solution [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq)
    (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r) (q : C.LPt)
    (h : D.IsLocPt q (r + 1) ∧ 0 < D.ptG (Tz k r Bs.z * Tz k r Bs.z') r q)
    (h' : ∃ γ ∈ B.GV k r, Zhat k r Bs.z Bs.z' γ = D.ptMatN q (r + 1) ∧ D.IsDFrame Bs ν' m₀ γ) :
    ∃ θL : Mt k r × Mt k r → ℝ, ∀ F : B.Mat k r → (Wq →L[ℂ] Wp), KB.CptCoef Bs F →
      Integrable (lint Bs h'.choose θL F) (Bs.μW.prod Bs.μN) ∧
        D.vecV Bs ν' m₀ F q = ∫ x, lint Bs h'.choose θL F x ∂(Bs.μW.prod Bs.μN) := by
  obtain ⟨c₃, hc₃⟩ := orbJ_domL
  set A : ℝ := max 0 (c₃ * ((r : ℝ) + 1) ^ 2 * ((r : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) + 1)) with hAdef
  have hγ := h'.choose_spec.1
  have hZ := h'.choose_spec.2.1
  have hGq := Formalism.FourierDecayAlt.P.ptG_spec k r Bs.z Bs.z' q h'.choose h.1 hZ
  have hpos : 0 < Gf k r Bs.z Bs.z' h'.choose := hGq ▸ h.2
  obtain ⟨hmono, hd⟩ := Formalism.FourierDecayAlt.P.Dx2.VV.ptMatN_monoP' q (r + 1) h.1.2 h.1.1
  have hrel := Formalism.FourierDecayAlt.P.relevant_points_holds k r Wp Wq Bs q h'.choose h.1 hγ hZ
  have hZm := hZ.trans hmono
  obtain ⟨θ, maj, hθ, hθL, hθp, hmaj, hdom⟩ := hc₃ k r Wp Wq Bs h'.choose _ _ A hγ hd hZm hpos (le_max_right _ _)
  have hG : Formalism.FourierDecayAlt.P.Dx2.Rad.Good Bs h'.choose _ _ :=
    ⟨Formalism.FourierDecayAlt.P.Dx2.Rad.exists_rho Bs hγ hpos hd hZm, Formalism.FourierDecayAlt.P.Dx2.Rad.u_inj Bs hγ hpos hd hZm,
      fun ρ hρ => Formalism.FourierDecayAlt.P.Dx2.Rad.u_lstg Bs hγ hpos hd hZm hρ⟩
  have hR := Formalism.FourierDecayAlt.P.Dx2.Rad.haar_good Bs hγ hd hG
  refine ⟨fun x => θ (x, 0), fun F hF => ?_⟩
  obtain ⟨cF, hcF0, hb⟩ := Formalism.FourierDecayAlt.P.PBN.gN_bound Bs hF A (le_max_left _ _)
  have hbnd : ∀ᵐ p ∂Bs.μSS, θ p * ‖F (B.sgs p h'.choose)‖ ≤ cF * maj p :=
    hdom F cF hcF0 (fun p hp => hb _ (Formalism.FourierDecayAlt.P.B7.sgs_mem Bs hp hγ))
  have hFc : ContinuousOn F (B.GV k r) := Formalism.FourierDecayAlt.P.B5.ckOn_continuousOn hF.1
  have hm : AEStronglyMeasurable (D.orbIntegrand Bs h'.choose F) Bs.μSS :=
    Formalism.FourierDecayAlt.P.PBE.integrand_aesm' Bs (U := B.GV k r) (fun p hp => Formalism.FourierDecayAlt.P.B7.sgs_mem Bs hp hγ) hFc
  have hi : Integrable (fun p => θ p • D.orbIntegrand Bs h'.choose F p) Bs.μSS := by
    refine Integrable.mono' (hmaj.const_mul cF) (hθ.1.aestronglyMeasurable.smul hm) ?_
    filter_upwards [hbnd, Formalism.FourierDecayAlt.P.Dx2.OrbJ.ae_inSS Bs] with p hp hs
    rw [norm_smul, Real.norm_of_nonneg (hθ.2.1 p)]
    unfold D.orbIntegrand
    rw [norm_smul, Formalism.FourierDecayAlt.P.B7.norm_xi, one_mul]
    exact (mul_le_mul_of_nonneg_left (Formalism.FourierDecayAlt.P.B7.norm_rho_le Bs hs F h'.choose) (hθ.2.1 p)).trans hp
  have hR' := inner_int Bs h'.choose hγ θ hθL hθp maj hmaj cF hFc hbnd
  obtain ⟨hint, heq⟩ := fub Bs h'.choose θ hθL F hi hR'
  refine ⟨hint, ?_⟩
  unfold D.vecV
  rw [dif_pos h, dif_pos h']
  have hex : ∃ θ', D.IsNormCut Bs h'.choose (D.muR Bs h'.choose (h.1.2 ▸ D.ptPerm q)) θ' ∧
      Integrable (fun p => θ' p • D.orbIntegrand Bs h'.choose F p) Bs.μSS := ⟨θ, hθ, hi⟩
  unfold D.orbJ
  rw [dif_pos hex]
  refine (Formalism.FourierDecayAlt.P.orbital_integral_indep_choice k r Wp Wq Bs h'.choose _ hrel hR F _ θ hex.choose_spec.1 hθ
    hex.choose_spec.2 hi).trans heq
end Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
