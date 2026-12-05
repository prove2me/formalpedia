-- Prove2me | Theorems.hex_02.hex_0c.Thm_GlobalTheory_ArchRec_Lift_isUAct_shift
-- name    : GlobalTheory.ArchRec.Lift.isUAct_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:11:36.843051+00:00
-- url     : https://prove2.me/theorems/020c7a92-ee33-52a2-bfbf-737973e52f7b
-- title:
--   Lift: is UAct shift
-- statement:
--   The Lift construction uses the is UAct shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaCorrespondenceModelsOfCoversRealPlace.lean#L68-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaCorrespondenceModelsOfCoversRealPlace.lean#L68-L86

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaCorrespondenceModelsOfCoversRealPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
noncomputable section
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.Lift

theorem GlobalTheory.ArchRec.Lift.isUAct_shift {r s n : ℕ} {fr : Mn n} (h : IsUnit fr) (br : Bool) (e : Ix r s ≃ Fin n) (c : ℚ)
    {L : Set (Mn n)} (hL : phiFr fr br e '' upq r s = L) {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {a : Mn n → Module.End ℂ U} (ha : IsUnitLieAct L a) :
    IsUAct (fun Z : Mat r s => a (phiFr fr br e Z) - ((c : ℂ) * Z.trace) • (1 : Module.End ℂ U)) := by sorry
