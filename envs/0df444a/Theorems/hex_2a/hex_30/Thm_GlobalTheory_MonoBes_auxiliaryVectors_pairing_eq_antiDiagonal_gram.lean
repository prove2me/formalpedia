-- Prove2me | Theorems.hex_2a.hex_30.Thm_GlobalTheory_MonoBes_auxiliaryVectors_pairing_eq_antiDiagonal_gram
-- name    : GlobalTheory.MonoBes.auxiliaryVectors_pairing_eq_antiDiagonal_gram
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:24:50.828116+00:00
-- url     : https://prove2.me/theorems/2a302ecc-6f36-50e7-88f4-760718bca819
-- title:
--   Mono Bes: auxiliary Vectors pairing eq anti Diagonal gram
-- statement:
--   The Mono Bes construction uses the auxiliary Vectors pairing eq anti Diagonal gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselVertexLatticeSplitsAlongWitt.lean#L105-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselVertexLatticeSplitsAlongWitt.lean#L105-L114

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_50.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSelfDualOrthAt
import Definitions.hex_38.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselVertexLatticeSplitsAlongWitt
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
noncomputable section
open GlobalTheory GlobalTheory.MonoBes
variable {D : D7}
variable {A B B₀ : HSp D} {c ρ : ℕ}

theorem GlobalTheory.MonoBes.auxiliaryVectors_pairing_eq_antiDiagonal_gram (a : HermitianOrthogonalExtensionData A B c (-1)) (y : Fin A.rank → D.host.E) (u : Fin c → D.host.E) :
    (a.aᴴ * B.gram) *ᵥ (frameMat B A a.ι *ᵥ y + a.a *ᵥ u) = antiDiagonalSignGramMatrix c (-1) *ᵥ u := by sorry
