-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RiemannLimit.unim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:10:44.112161+00:00
-- url     : https://prove2.me/submissions/a801a9ca-1664-4a52-98f4-f4bee9aec426

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_49.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ImLowerOnKernel
import Definitions.hex_45.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAdaptedUnimodular
import Definitions.hex_42.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SymplecticPolydiscPeriodBasisStatement
import Definitions.hex_5e.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SiegelLimitImagBoundStatement
import Definitions.hex_a5.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLatticeStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Theorems.hex_b0.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_functional_rep
import Theorems.hex_33.hex_63.Thm_GlobalTheory_CompanionTheory_ToricBasis_exists_isCompl_ker
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RiemannLimit
open GroundTheory.Heights₂.Heights.Regular
namespace GlobalTheory.CompanionTheory.Ar.RiemannLimit
theorem _root_.solution : ∀ (g : ℕ) (Bs : Matrix (Fin g) (Fin g) ℤ), Bsᵀ = Bs → ∀ (φ₁ : (Fin g → ℤ) →+ ℤ) (φ₂ : LinearMap.ker Bs.mulVecLin →+ ℤ), (∀ u : Fin g → ℤ, (∀ v : Fin g → ℤ, Bs *ᵥ v = 0 → u ⬝ᵥ v = 0) → φ₁ u = 0) → ∃ p q : Fin g → ℤ, Bs *ᵥ p = 0 ∧ (∀ u, φ₁ u = u ⬝ᵥ p) ∧ ∀ k : LinearMap.ker Bs.mulVecLin, φ₂ k = q ⬝ᵥ (k : Fin g → ℤ) := by
  intro g Bs hT φ₁ φ₂ h
  obtain ⟨p, hp⟩ := functional_rep φ₁
  have hM := GlobalTheory.CompanionTheory.ToricBasis.exists_isCompl_ker Bs.mulVecLin
  obtain ⟨M, hM⟩ := hM
  let π := Submodule.linearProjOfIsCompl _ _ hM.symm
  obtain ⟨q, hq⟩ := functional_rep (φ₂.comp π.toAddMonoidHom)
  refine ⟨p, q, ?_, hp, fun k => ?_⟩
  · funext i
    have h1 : φ₁ (Bs i) = 0 := h _ fun v hv => congrFun hv i
    rw [hp] at h1
    exact h1
  · have h1 := hq (k : Fin g → ℤ)
    have h2 : π (k : Fin g → ℤ) = k := Submodule.linearProjOfIsCompl_apply_left hM.symm k
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, h2] at h1
    rw [h1, dotProduct_comm]
end GlobalTheory.CompanionTheory.Ar.RiemannLimit
