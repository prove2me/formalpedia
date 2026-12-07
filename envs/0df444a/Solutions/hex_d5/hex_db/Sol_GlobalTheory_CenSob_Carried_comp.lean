-- Prove2me | solution 1 for GlobalTheory.CenSob.Carried.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:18:13.067077+00:00
-- url     : https://prove2.me/submissions/84d81624-0ed2-4cfc-a20b-cc7e6b862108

import Mathlib
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SobContId
import Definitions.hex_d8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasDerivAtDOmT
import Definitions.hex_c6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOfHeisDer
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CarriedCentreAct
import Theorems.hex_50.hex_c8.Thm_GlobalTheory_CenSob_theta_of_tame
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_4b.hex_b0.Thm_GlobalTheory_Chain_LiftReg_Tame_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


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
noncomputable section
open GlobalTheory GlobalTheory.CenSob
open GlobalTheory.Chain.LiftReg GlobalTheory.Size
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}
  (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ))
namespace GlobalTheory.CenSob
namespace Carried
theorem _root_.solution {L₁ L₂ : (GA D T → ℂ) → (GA D T → ℂ)} (h₁ : Carried ψ θ om L₁) (h₂ : Carried ψ θ om L₂) :
    Carried ψ θ om fun φ => L₁ (L₂ φ) := by
  obtain ⟨Δ₁, r₁, t₁, e₁⟩ := h₁
  obtain ⟨Δ₂, r₂, t₂, e₂⟩ := h₂
  refine ⟨fun f => Δ₁ (Δ₂ f), r₁ + r₂, t₁.comp t₂, fun f hf g w => ?_⟩
  beta_reduce
  rw [e₂ f hf g w, e₁ (Δ₂ f) (theta_of_tame t₂ hf) g w]
end Carried
end GlobalTheory.CenSob
