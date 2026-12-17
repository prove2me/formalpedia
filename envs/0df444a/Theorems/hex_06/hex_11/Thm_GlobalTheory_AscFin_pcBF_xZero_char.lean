-- Prove2me | Theorems.hex_06.hex_11.Thm_GlobalTheory_AscFin_pcBF_xZero_char
-- name    : GlobalTheory.AscFin.pcBF_xZero_char
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:50:49.662024+00:00
-- url     : https://prove2.me/theorems/061123fe-33b2-526b-8d52-00be35fcd6d3
-- title:
--   Asc Fin: pc BF x Zero char
-- statement:
--   The Asc Fin construction uses the pc BF x Zero char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BasePointCharacterTrivialOnDepthLattice.lean#L37-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BasePointCharacterTrivialOnDepthLattice.lean#L37-L49

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_d5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TmulMemComplId
import Definitions.hex_87.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicTraceCharDifferentGenConjIdealCompletionAlStatement
import Definitions.hex_a4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepDiagonalCoordinatesMemComplementIdealStatement
import Definitions.hex_96.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompletedDiagonalCoordinateMemCompletionConjAAStatement
import Definitions.hex_28.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplementaryIdealMembershipCriterionStatement
import Definitions.hex_f7.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BasePointCharacterTrivialOnDepthLattice
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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

theorem GlobalTheory.AscFin.pcBF_xZero_char : OnStd fun {D} _ _ {sc} {G} W F =>
    ∀ ρ (h : 2 * ρ + 2 ≤ D.R.m), ∀ u ∈ latRow G (2 * ρ + 1),
      W.ψ (symplO (G.V (.grid (2 * ρ + 2) 0)) (G.V (.grid (2 * ρ + 1) 0))
        ((F.dB ρ h).extX (G.V (.grid (2 * ρ + 1) 0)) (xZero (F.dJ ρ h)))
        ((F.dB ρ h).extY (G.V (.grid (2 * ρ + 1) 0)) (u ⬝ (F.dB ρ h).jY))) = 1 := by sorry
