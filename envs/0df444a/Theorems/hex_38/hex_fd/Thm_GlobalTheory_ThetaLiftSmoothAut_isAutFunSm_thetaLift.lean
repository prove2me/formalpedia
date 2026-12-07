-- Prove2me | Theorems.hex_38.hex_fd.Thm_GlobalTheory_ThetaLiftSmoothAut_isAutFunSm_thetaLift
-- name    : GlobalTheory.ThetaLiftSmoothAut.isAutFunSm_thetaLift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:10:38.154603+00:00
-- url     : https://prove2.me/theorems/38fd4bdb-5104-5128-941e-2aba116cd577
-- title:
--   Theta Lift Smooth Aut: is Aut Fun Sm theta Lift
-- statement:
--   The Theta Lift Smooth Aut construction uses the is Aut Fun Sm theta Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsAutFunSmThetaLift.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsAutFunSmThetaLift.lean#L17-L25

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_9f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToTWsmallZero
import Definitions.hex_a7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeThetaLevelFirst
import Definitions.hex_66.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAutFunSmThetaLift
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.ThetaLiftSmoothAut

theorem GlobalTheory.ThetaLiftSmoothAut.isAutFunSm_thetaLift {D : D7} (hP : GlobalTheory.Published.CuspRapidDecay) {θ : InfFam D} (hθ : IsInfFam θ)
    {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hω : IsWeilDatumO ψ S T χS χT om)
    {Φ : WO S T → ℂ} (hΦ : IsThetaFunO ψ S T Φ) {ν : Measure (GA D T)} {𝓕 : Set (GA D T)}
    (hν : ν.IsHaarMeasure) (h𝓕 : IsFundamentalDomain (GQ T) 𝓕 ν) {φ : GA D T → ℂ}
    (hφ : IsAutFunSm θ T φ) (hc : IsCuspFun T φ) :
    IsAutFunSm θ S fun h => ∫ g in 𝓕, thetaKO om h g Φ * φ g ∂ν := by sorry
