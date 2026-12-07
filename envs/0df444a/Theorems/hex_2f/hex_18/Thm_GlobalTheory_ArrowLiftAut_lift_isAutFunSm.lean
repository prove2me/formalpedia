-- Prove2me | Theorems.hex_2f.hex_18.Thm_GlobalTheory_ArrowLiftAut_lift_isAutFunSm
-- name    : GlobalTheory.ArrowLiftAut.lift_isAutFunSm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:39:34.774185+00:00
-- url     : https://prove2.me/theorems/2f182b63-0a68-53f7-98c3-fe24978bcba6
-- title:
--   Arrow Lift Aut: lift is Aut Fun Sm
-- statement:
--   The Arrow Lift Aut construction uses the lift is Aut Fun Sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NegativeThetaLevelSecond.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NegativeThetaLevelSecond.lean#L33-L43

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_9f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToTWsmallZero
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwist
import Definitions.hex_5b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompat
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_2b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeThetaLevelSecond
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
open GlobalTheory GlobalTheory.ArrowLiftAut

theorem GlobalTheory.ArrowLiftAut.lift_isAutFunSm (hCRD : GlobalTheory.Published.CuspRapidDecay) {D : D7} {θ : InfFam D} (hθ : IsInfFam θ)
    {ψ : AddChar (AF ↥D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle} {ω : GlobalTheory.Grid.WRep S T}
    (hω : IsWeilDatumO ψ (GlobalTheory.Grid.sgn true S) T χS χT (GlobalTheory.Grid.WRep.toSgn true ω))
    {ν : Measure (GA D T)} {𝓕 : Set (GA D T)} (hq : GlobalTheory.Mem.Th.IsQuot T ν 𝓕)
    {Φ : WO (GlobalTheory.Grid.sgn true S) T → ℂ} (hΦ : IsThetaFunO ψ (GlobalTheory.Grid.sgn true S) T Φ)
    {φ : GA D T → ℂ} (hφ : IsAutFunSm θ T φ) (hφc : IsCuspFun T φ) :
    IsAutFunSm θ S (fun h => ∫ g in 𝓕, thetaKO ω h g Φ * φ g ∂ν) := by sorry
