-- Prove2me | solution 1 for Formalism.L2.AlgTh.local_norm_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T14:59:56.8142+00:00
-- url     : https://prove2.me/submissions/8e521796-7a4c-4d5c-9568-450741fbde13

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
import Theorems.hex_3c.hex_2d.Thm_Formalism_L2_AlgTh_RepresentativeBijection_relIdx_prod
import Theorems.hex_d3.hex_68.Thm_Formalism_L2_AlgTh_RepresentativeBijection_alphaQ_prod
import Theorems.hex_52.hex_3b.Thm_Formalism_L2_AlgTh_RepresentativeBijection_inter_prod
import Theorems.hex_78.hex_9a.Thm_Formalism_L2_AlgTh_RepresentativeBijection_stdH_prod
import Theorems.hex_50.hex_cf.Thm_Formalism_L2_AlgTh_RepresentativeBijection_stdLat_prod
import Theorems.hex_8a.hex_a0.Thm_Formalism_L2_AlgTh_RepresentativeBijection_gaussianVacuum_prod_blocks
import Theorems.hex_a2.hex_e3.Thm_Formalism_L2_AlgTh_RepresentativeBijection_sl_powEquiv
import Theorems.hex_de.hex_53.Thm_Formalism_L2_AlgTh_RepresentativeBijection_hermitian_block_power_sum
import Theorems.hex_1f.hex_b0.Thm_Formalism_L2_AlgTh_RepresentativeBijection_img_prod
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_a5.hex_24.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_prod_const
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_ba.hex_90.Thm_Formalism_L2_Th1_H_stdDataCm
import Theorems.hex_d7.hex_8b.Thm_Formalism_L2_Th1_H_stdHBasic
import Theorems.hex_65.hex_27.Thm_P2M_Formalism_L2_Th1_H_product_theta_mem__287cef1bc27a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsReps IsSemiChar imgLat Th alphaQ qOf opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData prodFn)
open Formalism.L2.Th1.GD (LocNorm)
open RepresentativeBijection
namespace Formalism.L2.AlgTh
theorem _root_.solution : LocNormPow := by
  intro a₀ b₀ c₀ dK ha hdK lam hlam hOK n _ _ h Λ hΛ hΛθ θ hθ p _ ι hN I _ _
  obtain ⟨g₁, ε, hiso, hp, hidx, hε, hT⟩ := hN
  have hidx1 : relIdx (stdLat (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n))
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ)) ≠ 0 := by
    intro h0; rw [h0] at hp; exact hp (dvd_zero p)
  have hSD := Formalism.L2.Th1.H.stdDataCm a₀ b₀ c₀ dK ha hdK lam hlam hOK.1 hOK.2.1 hOK.2.2.1 n h Λ g₁ hiso hΛ hΛθ
    hidx1 hidx
  have hH : IsHerm (stdH (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n)) :=
    (Formalism.L2.Th1.H.stdHBasic (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n)).2.1
  have hF := (Formalism.L2.Th1.H.product_theta_mem' (cmL a₀ b₀ dK ha hdK lam hlam) (lam * a₀) (Fin 4 × n) hSD.per hSD.half _
    hSD.betaStd).1.2
  have hHd := stdH_prod (eP n I) (cmL a₀ b₀ dK ha hdK lam hlam)
  refine ⟨powEquiv (eP n I) g₁, ε ^ Fintype.card I, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [LinearEquiv.coe_coe]
    rw [hHd, hermitian_block_power_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sl_powEquiv, sl_powEquiv]
    exact hiso _ _
  · rw [stdLat_prod (eP n I), img_prod, relIdx_prod _ hidx1]
    intro hd
    exact hp ((Fact.out : p.Prime).dvd_of_dvd_pow hd)
  · rw [stdLat_prod (eP n I), img_prod, relIdx_prod _ hidx]
    exact pow_ne_zero _ hidx
  · rw [map_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hε
  · funext z
    have hL : tens4 (fnPow I θ) z = ∏ i, tens4 θ (sl (eP n I) i z) := by
      simp only [tens4, fnPow]
      rw [Finset.prod_comm]
      rfl
    rw [hL, Pi.smul_apply, smul_eq_mul]
    simp only [hT, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    congr 1
    simp only [kernel4]
    have hα : alphaQ (Real.sqrt dK / 2) (stdH (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × (n × I))) =
        fun x => ∏ i, alphaQ (Real.sqrt dK / 2) (stdH (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n)) (sl (eP n I) i x) :=
      funext fun x => alphaQ_prod (eP n I) _ _ hHd _ x
    rw [stdLat_prod (eP n I), img_prod, hα, gaussianVacuum_prod_blocks (eP n I),
      inter_prod (eP n I) _ _ hHd hH _ _ _ hSD.betaSemi _ hF hidx1]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [sl_powEquiv]
end Formalism.L2.AlgTh
