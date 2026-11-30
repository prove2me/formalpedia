-- Prove2me | solution 1 for Formalism.L2.Th1.H.quadraticSemicharacterIdentity_of_reformulated_of_taylorMv_of_repsExist_of_opUAnalytic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:09:42.644981+00:00
-- url     : https://prove2.me/submissions/4c84f496-c2c5-4ddc-b5cf-1d21a33cbbd0

import Definitions.hex_16.hex_8b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactVersion
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_af.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SubstSingleVar
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_0e.hex_1d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_NormLtOne
import Theorems.hex_b1.hex_97.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_analyticAt_tens4
import Theorems.hex_07.hex_cc.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_analyticAt_prodFn
import Theorems.hex_3f.hex_66.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_analyticAt_opU
import Theorems.hex_63.hex_40.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_taylorMv_sum
import Theorems.hex_aa.hex_53.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_norm_coeff
import Theorems.hex_fb.hex_4d.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_trans_mem
import Theorems.hex_87.hex_83.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_smul_img_mem
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_bf.hex_07.Thm_Formalism_L2_Th1_C_mvExp_neg
import Theorems.hex_5e.hex_d0.Thm_Formalism_L2_Th1_F_th0Basic
import Theorems.hex_43.hex_17.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_left_side
import Theorems.hex_80.hex_e6.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_map_linSubst
import Theorems.hex_cb.hex_f1.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_map_sumProd
import Theorems.hex_49.hex_9f.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_map_tensor4
import Theorems.hex_ae.hex_fe.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_right_side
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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (at1)
open Formalism.L2.Th1.E (tensor4 matCoord thetaProd)
open FormalGroupLawNegation
namespace Formalism.L2.Th1.H
theorem _root_.solution (hA : quadraticSemicharacterIdentityReformulated₂) (hLin : TaylorMvLinear) (hComp : TaylorMvComp)
    (hProd : TaylorMvProd) (hT4 : TaylorMvTens4) (hR : RepsExist) (hAn : OpUAnalytic) : quadraticSemicharacterIdentity := by
  intro l _ L ι ω₀ lg linv ph hlp hph hTI n _ _ h Λ α β g hD hln ε hε θ hθ hten t N hN hlN hNt O _ τ γ B' hB
  classical
  obtain ⟨S, hS⟩ := (hR _ (stdLat L (Fin 4 × n))
    (imgLat (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ)) hD.idx₁).1
  have hNt' := smul_img_mem Λ g t (N : ℂ) hNt

  have hF0 : AnalyticAt ℂ (opU (matH h) t θ) 0 := hAn _ (matH h) t θ hθ.1 0 (Set.mem_univ _)
  have hth : Differentiable ℂ (Formalism.L2.Th1.F.th0 L (ω₀ / 2)) := (Formalism.L2.Th1.F.th0Basic L ω₀ hD.per hD.half).1
  let M : Matrix (Fin 4 × n) (Fin 4 × n) ℂ :=
    LinearMap.toMatrix' (g.symm : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ))
  let c : (Fin 4 × n → ℂ) → ℂ := fun x =>
    ε * ((Real.sqrt (relIdx (stdLat L (Fin 4 × n))
              (imgLat (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ))) : ℝ) : ℂ)⁻¹ * β x
            * Complex.exp (-(Real.pi : ℂ) * Complex.I
                * (altE (stdH L (Fin 4 × n)) (g fun w => t w.2) x : ℂ))
  let f : (Fin 4 × n → ℂ) → Fin 4 × n → ℂ → ℂ := fun x w =>
    Formalism.L2.Th1.F.opU L (g (fun w => t w.2) w + x w) (Formalism.L2.Th1.F.th0 L (ω₀ / 2))
  have hf : ∀ x w, AnalyticAt ℂ (f x w) 0 := fun x w => analyticAt_opU L _ hth
  have hfun : (fun y => tens4 (opU (matH h) t θ) (M.mulVec y)) = fun y => ∑ x ∈ S, c x * prodFn (f x) y := by
    funext y
    rw [LinearMap.toMatrix'_mulVec]
    exact hA L ω₀ n h Λ α β g hD ε θ hten S hS t y
  have hT : linSubst M (tensor4 (taylorMv (opU (matH h) t θ))) =
      ∑ x ∈ S, MvPowerSeries.C (c x) * ∏ w, at1 w (Formalism.L2.Th1.F.taylor0 (f x w)) := by
    rw [← hT4 n _ hF0, ← hComp _ _ M _ (analyticAt_tens4 hF0), hfun,
      (taylorMv_sum hLin S c _ fun x => analyticAt_prodFn (hf x)).2]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hProd _ _ (hf x)]
  have hM : ∀ (a : Fin 4) (i : n) (w : Fin 4 × n),
      ∑ j, B' i j * τ (γ (a, j) w) = (M.map (ι : ℂ →+* ℂ_[l])) (a, i) w := by
    intro a i w
    rw [hB a i w]
    rfl
  have hexp : ∀ X : PowerSeries ℂ_[l], (mvExp (-ph) : PowerSeries ℂ_[l]) * (mvExp ph * X) = X := by
    intro X
    rw [← mul_assoc]
    have h1 : (mvExp (-ph) : PowerSeries ℂ_[l]) * mvExp ph = 1 :=
      Formalism.L2.Th1.C.mvExp_neg (σ := Unit) (f := ph) hph
    rw [h1, one_mul]
  refine ⟨{x // x ∈ S}, inferInstance, fun x => ι (c x), fun x w => (mvExp ph : PowerSeries ℂ_[l]) *
      (PowerSeries.map (ι : ℂ →+* ℂ_[l]) (Formalism.L2.Th1.F.taylor0 (f x w))).subst lg, ?_, ?_, ?_⟩
  · intro x
    exact norm_coeff ι _ _ hD.selfDual β hD.betaSemi _ hln ε hε _ _ N hN hNt' (hS.1 x x.2)
  · intro x w
    refine hTI _ (N * relIdx (stdLat L (Fin 4 × n))
      (imgLat (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ))) (Nat.mul_pos hN (Nat.pos_of_ne_zero hD.idx₁)) ?_
      (trans_mem L _ _ _ N hNt' (hS.1 x x.2) w)
    intro hd
    rcases (Nat.Prime.dvd_mul Fact.out).1 hd with h1 | h1
    · exact hlN h1
    · exact hln h1
  · unfold thetaU thetaProd
    rw [left_side hlp τ γ B' _ hM, ← map_tensor4, ← map_linSubst, hT, map_sumProd, right_side hlp.1]
    simp only [hexp]
    exact (Finset.sum_coe_sort S fun x => MvPowerSeries.C (ι (c x)) * ∏ w, at1 w
      ((PowerSeries.map (ι : ℂ →+* ℂ_[l]) (Formalism.L2.Th1.F.taylor0 (f x w))).subst lg)).symm
end Formalism.L2.Th1.H
