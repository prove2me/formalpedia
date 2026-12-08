-- Prove2me | solution 1 for GlobalTheory.Core.Rk.ZcComm.omCentreT_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T01:24:53.463382+00:00
-- url     : https://prove2.me/submissions/2540958e-4f97-4192-a7f7-c6c7a245c6a0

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
import Theorems.hex_e0.hex_c5.Thm_GlobalTheory_Core_Rk_ZcComm_isCarried_centreAct
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b6.hex_cc.Thm_GlobalTheory_Core_Rk_ZcDer_rderC_om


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
open GlobalTheory.Core.Rk.ZcComm
namespace GlobalTheory.Core.Rk.ZcComm
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle) (om : WRep S T), IsInfFam θ → IsWeilDatumO ψ S T χS χT om → ∀ (τ : D.what₂.Tau) (z : MvPolynomial ℕ ℂ), (∀ f f', IsThetaFunO ψ S T f → IsThetaFunO ψ S T f' → omCentreT om θ τ z (f + f') = omCentreT om θ τ z f + omCentreT om θ τ z f') ∧ (∀ (c : ℂ) f, IsThetaFunO ψ S T f → omCentreT om θ τ z (c • f) = c • omCentreT om θ τ z f) ∧ ∀ f, IsThetaFunO ψ S T f → ∀ g h, thetaKO om g h (omCentreT om θ τ z f) = centreAct θ τ T z (fun h' => thetaKO om g h' f) h := by
  intro D ψ θ S T χS χT om hθ hω τ z
  have hR : ∀ Z, IsCarried ψ om (Formalism.L2.Theta.RderC θ T τ Z) := fun Z =>
    GlobalTheory.Core.Rk.ZcDer.rderC_om D ψ θ S T χS χT om hθ hω τ Z
  obtain ⟨Δ, -, ha, hs, he⟩ := isCarried_centreAct om θ τ hR z
  have key : ∀ f, IsThetaFunO ψ S T f → omCentreT om θ τ z f = Δ f := by
    intro f hf
    funext w
    show centreAct θ τ T z (fun h => om (1, h) f w) 1 = Δ f w
    rw [he f hf 1 w]
    show om (1, 1) (Δ f) w = Δ f w
    rw [show ((1 : GA D S), (1 : GA D T)) = 1 from rfl, map_one]
    rfl
  refine ⟨fun f f' hf hf' => ?_, fun c f hf => ?_, fun f hf g h => ?_⟩
  · rw [key _ ((GlobalTheory.RealWeil.thetaSub ψ S T).add_mem hf hf'), key f hf, key f' hf', ha f f' hf hf']
  · rw [key _ ((GlobalTheory.RealWeil.thetaSub ψ S T).smul_mem c hf), key f hf, hs c f hf]
  · rw [key f hf]
    show om (g, h) (Δ f) 0 = centreAct θ τ T z (fun h' => om (g, h') f 0) h
    rw [he f hf g 0]
end GlobalTheory.Core.Rk.ZcComm
