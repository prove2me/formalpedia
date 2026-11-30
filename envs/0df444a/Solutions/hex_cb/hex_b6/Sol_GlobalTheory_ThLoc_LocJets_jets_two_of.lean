-- Prove2me | solution 1 for GlobalTheory.ThLoc.LocJets.jets_two_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:45:15.28062+00:00
-- url     : https://prove2.me/submissions/fb2c2c12-962a-415b-8a73-11c3d2614bd3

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
import Theorems.hex_49.hex_92.Thm_GlobalTheory_ThLoc_LocJets_data
import Theorems.hex_b4.hex_9b.Thm_GlobalTheory_ThLoc_LocJets_jets_comb
import Theorems.hex_2e.hex_02.Thm_GlobalTheory_ThLoc_LocJets_conj_omegaK
import Theorems.hex_34.hex_9f.Thm_GlobalTheory_ThLoc_LocJets_half_notMem
import Theorems.hex_40.hex_19.Thm_Formalism_DworkPowerSeriesWeights_intOp
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_a7.hex_4f.Thm_Formalism_L2_Th1_B_LCm_conj_omegaK
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_0c.hex_91.Thm_Formalism_L2_Th1_Top_integral_operator_two_orthogonal
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_c0.hex_ce.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_smulHom_apply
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
attribute [local simp] PI.UnitaryGroupMassFormula.UnimodLocStd.smulHom_apply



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
namespace GlobalTheory.ThLoc.LocJets
theorem _root_.solution (hT : TensZ) (hG : GramTransfer) (hF : FrameCompose) (hJ : JetsLinZ) : IntOpTwoLoc := by
  intro a₀ b₀ c₀ dK ha hdK lam hlam hcmok n _ _ h Λ hsd hst θ hθ ι W hU hW ha1 hLN κx _ r t N hr hN hpN ht
    J _ v hv ν _ A hA
  obtain ⟨-, -, hcm⟩ := data ha hdK lam hlam hcmok
  have hω : lam * (a₀ : ℂ) ∈ (cmL a₀ b₀ dK ha hdK lam hlam).lattice :=
    (cmL a₀ b₀ dK ha hdK lam hlam).ω₁_mem_lattice
  have hω1 : omegaK dK * (lam * (a₀ : ℂ) / 2) ∉ (cmL a₀ b₀ dK ha hdK lam hlam).lattice := by
    have := half_notMem ha hdK lam hlam hcmok 1 (Or.inl rfl)
    simpa [omegaK] using this
  have hω2 : conj (omegaK dK) * (lam * (a₀ : ℂ) / 2) ∉ (cmL a₀ b₀ dK ha hdK lam hlam).lattice := by
    have := half_notMem ha hdK lam hlam hcmok (-1) (Or.inr rfl)
    rw [conj_omegaK]
    simpa [sub_eq_add_neg] using this
  obtain ⟨g₁, ε, hiso, hidx, hidx', hε, hten⟩ := hLN
  obtain ⟨D, q0, hD, hq0, hfac, hgram⟩ :=
    hG a₀ b₀ c₀ dK ha hdK lam hlam hcmok n h Λ g₁ hiso 2 ι hidx J v hv
  obtain ⟨Cm, q1, hCm, -, hfacC, -⟩ :=
    hF ℂ_[2] (Fin 4 × n) n J ν
      (fun w w' => ι (g₁.symm (Pi.single w' 1) w)) D (fun i j => ι (v j i))
      (fun j k => ι (hOK (cmL a₀ b₀ dK ha hdK lam hlam) h (v j) (v k))) _ q0 A hD hq0 hA hfac hgram
  have key : ∀ k, JetsIntegral (linSub (frameM (ι : ℂ →+* ℂ_[2]) v A)
        (MvPowerSeries.map (ι : ℂ →+* ℂ_[2]) (taylorMv (opU (matH h) (t k) θ)))) := by
    intro k
    obtain ⟨κ, _, r', s', N', hr', hN', h2N', hs', he⟩ := hT a₀ b₀ c₀ dK ha hdK lam hlam hcmok n h Λ hsd hst θ hθ
      2 ι g₁ ε hiso hidx hidx' hε hten (t k) N hN hpN (ht k)
    have hj := (Formalism.L2.Th1.Top.integral_operator_two_orthogonal dK _ hcmok.2.2.1 hcm ι W hU hW ha1 (lam * a₀) hω hω1 hω2
      (Fin 4 × n) κ r' s' N' hr' hN' h2N' hs').1
    rw [← he] at hj
    exact hJ ℂ_[2] n _ _ hj ν (frameM (ι : ℂ →+* ℂ_[2]) v A) Cm hCm hfacC
  have hall : JetsIntegral (thetaLin (ι : ℂ →+* ℂ_[2]) h θ r t (frameM (ι : ℂ →+* ℂ_[2]) v A)) :=
    jets_comb r _ hr key
  exact ⟨hall, fun P hP => Formalism.DworkPowerSeriesWeights.intOp ℂ_[2] ν _ hall P hP⟩
end GlobalTheory.ThLoc.LocJets
