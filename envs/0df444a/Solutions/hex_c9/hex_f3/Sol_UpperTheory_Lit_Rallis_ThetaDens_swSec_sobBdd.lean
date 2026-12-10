-- Prove2me | solution 1 for UpperTheory.Lit.Rallis.ThetaDens.swSec_sobBdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T04:48:57.210268+00:00
-- url     : https://prove2.me/submissions/6c131b60-1887-4554-9934-c7674ad2f99d

import Mathlib
import Definitions.hex_9a.hex_2c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RallisInnerProduct_ExistsCommonLevelSobolevBoundWeilCompact
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SobContId
import Definitions.hex_9c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsOverVacuaDenseThetaFunctions
import Definitions.hex_87.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockOfVac
import Definitions.hex_5d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsONBasis
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilSectionDegeneratePrincipalSeriesLaw
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_46.hex_73.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RallisInnerProduct_ThetaFunApproxByFockVectorsOfCartanInvolutions
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_a3.hex_4c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RealDirectionThetaNonzero_ThetaFacts_std
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_c6.hex_4c.Thm_UpperTheory_Lit_Rallis_ThetaDensSup_sup_le_sobO
import Theorems.hex_ed.hex_93.Thm_UpperTheory_Lit_Rallis_ThetaDens_om_compact_sobCont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec delta ThetaClause)
open GlobalTheory.Core.Rk.SW (sch)
open GlobalTheory.Mem.AutSpace (SmFun)
open GlobalTheory.Size (sobO thetaLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ThetaDens
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Rallis UpperTheory.Lit.Rallis.ThetaDens
open GlobalTheory
namespace UpperTheory.Lit.Rallis.ThetaDens
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (A B : HSp D) (χ : (AE D)ˣ →* Circle) (om : GA D (dblSp A) × GA D B →* Module.End ℂ (WO (dblSp A) B → ℂ)), IsWeilDatumO ψ (dblSp A) B 1 χ om → ∀ θ : InfFam D, IsInfFam θ → ∀ (ν : Measure (WO A B)) (𝓨 : Set (WO A B)), IsCovolOne (ratL B A) ν 𝓨 → ∀ (μ : Measure (WO (dblSp A) B)) (𝓕 : Set (WO (dblSp A) B)), IsCovolOne (ratL B (dblSp A)) μ 𝓕 → SobBdd ψ θ μ 𝓕 fun φ y => ‖swSec A B om ν 𝓨 φ y‖ₑ := by
  intro D ψ A B χ om hom θ hθ ν 𝓨 hν μ 𝓕 hμ U hU K hK
  obtain ⟨U', hU', hlev, hb⟩ := UpperTheory.Lit.Rallis.ThetaDens.om_compact_sobCont D ψ (dblSp A) B 1 χ om hom θ hθ μ 𝓕 hμ
    ((fun y => (y, (1 : GA D B))) '' K) (hK.image (continuous_id.prodMk continuous_const)) U hU
  obtain ⟨d₁, C₁, h₁⟩ := UpperTheory.Lit.Rallis.ThetaDensSup.sup_le_sobO D ψ hom.std θ hθ (dblSp A) B μ 𝓕 hμ U' hU'
  obtain ⟨d', C', h'⟩ := hb d₁
  refine ⟨d', C₁ * C', fun f hf y hy => ?_⟩
  have hm : (y, (1 : GA D B)) ∈ (fun y => (y, (1 : GA D B))) '' K := ⟨y, hy, rfl⟩
  have hsup := h₁ _ (hlev f hf _ hm)
  have hle := h' f hf _ hm
  have hone : ν 𝓨 = 1 := hν.2.2
  unfold swSec GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.evZero
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  refine (lintegral_mono fun w => hsup _).trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ, hone, mul_one, ENNReal.coe_mul, mul_assoc]
  gcongr
end UpperTheory.Lit.Rallis.ThetaDens
