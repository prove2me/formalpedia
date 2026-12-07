-- Prove2me | solution 1 for GlobalTheory.Core.Rk.ZcComm.isCarried_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:05:25.075724+00:00
-- url     : https://prove2.me/submissions/248d977f-2a63-4455-9225-153db7b2bb2b

import Mathlib
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_d8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasDerivAtDOmT
import Definitions.hex_39.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OmegaCentreLinear
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
open GlobalTheory.Core.Rk.IP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.Exh GlobalTheory.RegSW
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.ZcComm
variable {D : D7} {S T : HSp D}
variable {ψ : AddChar (AF D.host.F) ℂ} (om : WRep S T)
namespace GlobalTheory.Core.Rk.ZcComm
theorem _root_.solution {L₁ L₂ : (GA D T → ℂ) → (GA D T → ℂ)} (h₁ : IsCarried ψ om L₁)
    (h₂ : IsCarried ψ om L₂) : IsCarried ψ om fun φ => L₁ (L₂ φ) := by
  obtain ⟨Δ₁, t₁, a₁, s₁, e₁⟩ := h₁
  obtain ⟨Δ₂, t₂, a₂, s₂, e₂⟩ := h₂
  refine ⟨fun f => Δ₁ (Δ₂ f), fun f hf => t₁ _ (t₂ f hf), fun f f' hf hf' => ?_, fun c f hf => ?_,
    fun f hf g w => ?_⟩
  · beta_reduce
    rw [a₂ f f' hf hf', a₁ _ _ (t₂ f hf) (t₂ f' hf')]
  · beta_reduce
    rw [s₂ c f hf, s₁ c _ (t₂ f hf)]
  · beta_reduce
    rw [e₂ f hf g w, e₁ _ (t₂ f hf) g w]
end GlobalTheory.Core.Rk.ZcComm
