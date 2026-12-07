-- Prove2me | Theorems.hex_0e.hex_21.Thm_GlobalTheory_Chain_LiftReg_lift_om
-- name    : GlobalTheory.Chain.LiftReg.lift_om
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:56:27.828479+00:00
-- url     : https://prove2.me/theorems/0e215eb9-36d4-5da1-b1c0-d8c70d73db5f
-- title:
--   Lift Reg: lift om
-- statement:
--   The Lift Reg construction uses the lift om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CuspRapidDecayOfSobolev.lean#L140-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CuspRapidDecayOfSobolev.lean#L140-L148

import Mathlib
import Definitions.hex_c6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOfHeisDer
import Definitions.hex_af.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOnOfRapidDec
import Definitions.hex_e6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegrationByPartsRightDerivativeAdelicQuotient
import Definitions.hex_3a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenLevelFixingThetaFunction
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_6a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspRapidDecayOfSobolev
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.Grow GlobalTheory.Size GlobalTheory.Mem.AutSpace GlobalTheory.Mem.Lift GlobalTheory.IndefiniteRowSideFullHecke.RapidDecayLift GlobalTheory.IndefiniteRowSideFullHecke.ThetaKernelGrowth GlobalTheory.Chain.LiftConv
open scoped ENNReal NNReal Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.LiftReg
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {ν : Measure (GA D W)} {𝓕 : Set (GA D W)}
  {f f' : WO V W → ℂ} {F : GA D W → ℂ} {A d : ℕ}

theorem GlobalTheory.Chain.LiftReg.lift_om (hω : IsWeilDatumO ψ V W χS χT ω) (hν : ν.IsHaarMeasure) (h𝓕 : IsFundamentalDomain (GQ W) 𝓕 ν)
    (hf : IsThetaFunO ψ V W f) (hF : ∀ γ ∈ GQ W, ∀ h, F (γ * h) = F h) (g₀ : GA D V) (h₀ : GA D W) :
    lift ω ν 𝓕 (ω (g₀, h₀) f) (rTr W h₀ F) = rTr V g₀ (lift ω ν 𝓕 f F) := by sorry
