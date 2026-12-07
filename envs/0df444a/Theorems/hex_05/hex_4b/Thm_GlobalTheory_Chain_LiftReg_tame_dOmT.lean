-- Prove2me | Theorems.hex_05.hex_4b.Thm_GlobalTheory_Chain_LiftReg_tame_dOmT
-- name    : GlobalTheory.Chain.LiftReg.tame_dOmT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:22:08.077997+00:00
-- url     : https://prove2.me/theorems/054b00fe-0ca3-5e95-99da-6a896b6ed55f
-- title:
--   Lift Reg: tame d Om T
-- statement:
--   The Lift Reg construction uses the tame d Om T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TameOfHeisDer.lean#L255-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TameOfHeisDer.lean#L255-L273

import Mathlib
import Definitions.hex_18.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RapidDecayLift
import Definitions.hex_36.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtWeilRepRealOneParamAdelicPointStatement
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLieActionThroughWeylAlgebra
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroup
import Definitions.hex_c6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOfHeisDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.Grow GlobalTheory.Size GlobalTheory.Mem.AutSpace GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.IndefiniteRowSideFullHecke.RapidDecayLift
open scoped ENNReal NNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.LiftReg
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D}
variable {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D}
variable {χS χT : (AE D)ˣ →* Circle} {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)}

theorem GlobalTheory.Chain.LiftReg.tame_dOmT (hθ : IsInfFam θ) (hω : IsWeilDatumO ψ V W χS χT ω) {τ : D.what₂.Tau}
    {Y : Matrix (Fin W.rank) (Fin W.rank) ℂ} (hY : Y ∈ lieAt W τ) :
    Tame ψ θ LinearMap.id 2 (dOmT θ ω τ Y) ∧ ∀ f, IsThetaFunO ψ V W f → ∀ p w,
      HasDerivAt (fun t => ω (p * (1, oneP θ W τ Y t)) f w) (ω p (dOmT θ ω τ Y f) w) 0 := by sorry
