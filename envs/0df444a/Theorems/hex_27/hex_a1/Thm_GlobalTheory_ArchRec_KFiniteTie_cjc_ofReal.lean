-- Prove2me | Theorems.hex_27.hex_a1.Thm_GlobalTheory_ArchRec_KFiniteTie_cjc_ofReal
-- name    : GlobalTheory.ArchRec.KFiniteTie.cjc_ofReal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T18:46:43.553783+00:00
-- url     : https://prove2.me/theorems/27a1411b-6460-503a-b01c-ab58bca02d29
-- title:
--   KFinite Tie: cjc of Real
-- statement:
--   The KFinite Tie construction uses the cjc of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsKFiniteIsometryDiscreteSeriesModelDetCover.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsKFiniteIsometryDiscreteSeriesModelDetCover.lean#L30-L31

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_27.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModelsAreCoverSeries
import Definitions.hex_7b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsKFiniteIsometryDiscreteSeriesModelDetCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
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
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.KFiniteTie
open GlobalTheory.CoverModel GlobalTheory.Chain.RealIt.LocalFromCover
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (toFrame)
variable {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {cj : Bool} {U : H → H'}

theorem GlobalTheory.ArchRec.KFiniteTie.cjc_ofReal (cj : Bool) (r : ℝ) : cjc cj (r : ℂ) = r := by sorry
