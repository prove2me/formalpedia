-- Prove2me | solution 1 for GlobalTheory.ThLoc.LocJets.tens_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:24:04.7564+00:00
-- url     : https://prove2.me/submissions/65ee15cb-1e70-4be5-8a74-892280b79aa0

import Mathlib
import Definitions.hex_42.hex_c6.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementH
import Definitions.hex_75.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementJ
import Definitions.hex_fa.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementE
import Definitions.hex_5d.hex_bb.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_MkLeOfDenseRange
import Definitions.hex_d3.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_HasSubstBlock
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
import Definitions.hex_ce.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_JetsLin
import Definitions.hex_06.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MatrixFormDiagBlocksBlockEmbed
import Definitions.hex_f4.hex_3f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MulRing
import Definitions.hex_e1.hex_22.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_LocNormFreeProof
import Definitions.hex_4f.hex_9e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_Inertia
import Definitions.hex_68.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_AgreeOnAdjoin
import Definitions.hex_8a.hex_e7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenCompatOf
import Definitions.hex_16.hex_12.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenFrameEOf
import Definitions.hex_01.hex_8b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_Tensor
import Definitions.hex_36.hex_d7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenFinal
import Definitions.hex_0e.hex_1d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_NormLtOne
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_f1.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OrthogonalShapeOneLetter
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Definitions.hex_24.hex_82.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_IntegralOperatorTwoOrthogonal
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussOrthOf
import Definitions.hex_0b.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OfClosedInt
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_93.hex_0a.Def_Formalism_GaussJetBounds_FinalB
import Definitions.hex_c1.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FourthPowerTheta
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_5e.hex_d0.Thm_Formalism_L2_Th1_F_th0Basic
import Theorems.hex_3f.hex_66.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_analyticAt_opU
import Theorems.hex_07.hex_cc.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_analyticAt_prodFn
import Theorems.hex_b1.hex_97.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_analyticAt_tens4
import Theorems.hex_80.hex_e6.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_map_linSubst
import Theorems.hex_cb.hex_f1.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_map_sumProd
import Theorems.hex_49.hex_9f.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_map_tensor4
import Theorems.hex_aa.hex_53.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_norm_coeff
import Theorems.hex_87.hex_83.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_smul_img_mem
import Theorems.hex_63.hex_40.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_taylorMv_sum
import Theorems.hex_fb.hex_4d.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_trans_mem
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_07.hex_a9.Thm_Formalism_L2_Th1_H_cosetRepsExist
import Theorems.hex_62.hex_e6.Thm_Formalism_L2_Th1_H_opUAnalytic
import Theorems.hex_5d.hex_dc.Thm_Formalism_L2_Th1_H_taylorMvComp
import Theorems.hex_fc.hex_d9.Thm_Formalism_L2_Th1_H_taylorMvLinear
import Theorems.hex_ff.hex_08.Thm_Formalism_L2_Th1_H_taylorMvProd
import Theorems.hex_fb.hex_36.Thm_Formalism_L2_Th1_H_taylorMvTens4
import Theorems.hex_be.hex_5f.Thm_P2M_Formalism_L2_Th1_H_quadraticSemicharacter_identity_reformulated__7c2ebc9ec6cd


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
open Formalism.L2.Th1.H
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.LocJets
open scoped ComplexConjugate
open Formalism.L2.Th1.GD
open Formalism.L2.Th1.Top (IsLatH phC thetaZ)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.L2.Th1.A (logSer expSer)
open Formalism.L2.Th1.G (linSub toZ phSum betaPair)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair jetPairPoly minorProd)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.L2.Th1.Top.CAux
open Formalism.L2.Th1.H Formalism.L2.Th1.H.FormalGroupLawNegation
namespace GlobalTheory.ThLoc.LocJets
theorem _root_.solution (p : ℕ) [Fact p.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[p]) (ω₀ : ℂ)
    (n : Type) [Fintype n] [DecidableEq n] (h : Matrix n n ℂ) (Λ : AddSubgroup (n → ℂ)) (α : (n → ℂ) → ℂ)
    (β : (Fin 4 × n → ℂ) → ℂ) (g : (Fin 4 × n → ℂ) ≃ₗ[ℂ] (Fin 4 × n → ℂ)) (hD : StdData L ω₀ h Λ α β g)
    (hln : ¬ p ∣ relIdx (stdLat L (Fin 4 × n)) (imgLat (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ)))
    (ε : ℂ) (hε : ‖ι ε‖ ≤ 1) (θ : (n → ℂ) → ℂ) (hθ : θ ∈ Th (matH h) α Λ)
    (hten : Formalism.L2.Th1.H.tens4 θ = ε • kernel4 L ω₀ Λ β g)
    (t : n → ℂ) (N : ℕ) (hN : 0 < N) (hlN : ¬ p ∣ N) (hNt : (N : ℂ) • t ∈ Λ) :
    ∃ (κ : Type) (_ : Fintype κ) (r : κ → ℂ_[p]) (s : κ → Fin 4 × n → ℂ) (N' : ℕ),
      (∀ k, ‖r k‖ ≤ 1) ∧ 0 < N' ∧ ¬ p ∣ N' ∧ (∀ k w, (N' : ℂ) * s k w ∈ L.lattice) ∧
      linSub (fun w w' => ι (g.symm (Pi.single w' 1) w))
          (Formalism.L2.Th1.G.tens4 (MvPowerSeries.map (ι : ℂ →+* ℂ_[p]) (taylorMv (opU (matH h) t θ)))) =
        thetaZ p L ι ω₀ r s := by
  classical
  obtain ⟨S, hS⟩ := (cosetRepsExist _ (stdLat L (Fin 4 × n))
    (imgLat (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ)) hD.idx₁).1
  have hNt' := smul_img_mem Λ g t (N : ℂ) hNt
  have hF0 : AnalyticAt ℂ (opU (matH h) t θ) 0 := opUAnalytic _ (matH h) t θ hθ.1 0 (Set.mem_univ _)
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
  have hfun : (fun y => Formalism.L2.Th1.H.tens4 (opU (matH h) t θ) (M.mulVec y)) =
      fun y => ∑ x ∈ S, c x * prodFn (f x) y := by
    funext y
    rw [LinearMap.toMatrix'_mulVec]
    exact quadraticSemicharacter_identity_reformulated₂ L ω₀ n h Λ α β g hD ε θ hten S hS t y
  have hT : linSubst M (Formalism.L2.Th1.E.tensor4 (taylorMv (opU (matH h) t θ))) =
      ∑ x ∈ S, MvPowerSeries.C (c x) * ∏ w, Formalism.InvariantFactorPaths.G7.at1 w (Formalism.L2.Th1.F.taylor0 (f x w)) := by
    rw [← taylorMvTens4 n _ hF0, ← taylorMvComp _ _ M _ (analyticAt_tens4 hF0), hfun,
      (taylorMv_sum taylorMvLinear S c _ fun x => analyticAt_prodFn (hf x)).2]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [taylorMvProd _ _ (hf x)]
  refine ⟨{x // x ∈ S}, inferInstance, fun x => ι (c x), fun x w => g (fun w => t w.2) w + (x : Fin 4 × n → ℂ) w,
    N * relIdx (stdLat L (Fin 4 × n)) (imgLat (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ)),
    ?_, Nat.mul_pos hN (Nat.pos_of_ne_zero hD.idx₁), ?_, ?_, ?_⟩
  · intro x
    exact norm_coeff ι _ _ hD.selfDual β hD.betaSemi _ hln ε hε _ _ N hN hNt' (hS.1 x x.2)
  · intro hd
    rcases (Nat.Prime.dvd_mul Fact.out).1 hd with h1 | h1
    · exact hlN h1
    · exact hln h1
  · intro x w
    exact trans_mem L _ _ _ N hNt' (hS.1 x x.2) w
  · have e1 : linSub (fun w w' => ι (g.symm (Pi.single w' 1) w))
          (Formalism.L2.Th1.G.tens4 (MvPowerSeries.map (ι : ℂ →+* ℂ_[p]) (taylorMv (opU (matH h) t θ)))) =
        linSubst (M.map (ι : ℂ →+* ℂ_[p]))
          (Formalism.L2.Th1.E.tensor4 (MvPowerSeries.map (ι : ℂ →+* ℂ_[p]) (taylorMv (opU (matH h) t θ)))) := rfl
    rw [e1, ← map_tensor4, ← map_linSubst, hT, map_sumProd]
    unfold thetaZ Formalism.L2.Th1.E.thetaProd
    exact (Finset.sum_coe_sort S fun x => MvPowerSeries.C (ι (c x)) * ∏ w, Formalism.InvariantFactorPaths.G7.at1 w
      (PowerSeries.map (ι : ℂ →+* ℂ_[p]) (Formalism.L2.Th1.F.taylor0 (f x w)))).symm
end GlobalTheory.ThLoc.LocJets
