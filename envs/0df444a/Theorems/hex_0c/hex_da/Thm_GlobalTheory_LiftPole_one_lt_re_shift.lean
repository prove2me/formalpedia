-- Prove2me | Theorems.hex_0c.hex_da.Thm_GlobalTheory_LiftPole_one_lt_re_shift
-- name    : GlobalTheory.LiftPole.one_lt_re_shift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:09:39.20207+00:00
-- url     : https://prove2.me/theorems/0cdabc70-eb9f-528e-88f4-0af5dc6c8c4c
-- title:
--   Lift Pole: one lt re shift
-- statement:
--   The Lift Pole construction uses the one lt re shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyEqOfIsZetaCont.lean#L90-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyEqOfIsZetaCont.lean#L90-L97

import Mathlib
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SimplePoleTwistedLift
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_b4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyEqOfIsZetaCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LiftPole
open scoped Topology
open NumberField IsDedekindDomain Filter GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift
variable {K : Type} [Field K] [NumberField K] {T : Set (HeightOneSpectrum (𝓞 K))}

theorem GlobalTheory.LiftPole.one_lt_re_shift {t i : ℕ} (hi : i < t) {s : ℂ} (hs : ((t : ℝ) + 1) / 2 < s.re) :
    1 < (s + ((t : ℂ) - 1) / 2 - i).re := by sorry
