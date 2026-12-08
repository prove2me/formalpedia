-- Prove2me | Theorems.hex_30.hex_e8.Thm_GlobalTheory_XCharBF_HatCoord_pair_mem
-- name    : GlobalTheory.XCharBF.HatCoord.pair_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:57:17.708957+00:00
-- url     : https://prove2.me/theorems/30e83235-6c26-5be4-9314-9b257494cebe
-- title:
--   Hat Coord: pair mem
-- statement:
--   The Hat Coord construction uses the pair mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompletedDiagonalCoordinateMemCompletionConjAA.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompletedDiagonalCoordinateMemCompletionConjAA.lean#L79-L84

import Mathlib
import Definitions.hex_d5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TmulMemComplId
import Definitions.hex_38.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselVertexLatticeSplitsAlongWitt
import Definitions.hex_54.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompletedDiagonalCoordinateMemCompletionConjAA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory.XCharBF
noncomputable section
open GlobalTheory GlobalTheory.XCharBF GlobalTheory.XCharBF.HatCoord
open GlobalTheory.MonoBes
open scoped Pointwise
variable {D : D7}
variable {A B B₀ : HSp D} {c ρ : ℕ}

theorem GlobalTheory.XCharBF.HatCoord.pair_mem (a : HermitianOrthogonalExtensionData A B c (-1)) (Λ : Lat A) (𝔟 : Fin c → FractionalIdeal (𝓞 D.host.E)⁰ D.host.E)
    (j : Fin c) (hj : j.rev ≠ j) {y : Fin B.rank → D.host.E} (hy : y ∈ a.lat Λ 𝔟) :
    ((a.aᴴ * B.gram) *ᵥ y) j ∈ 𝔟 j.rev := by sorry
