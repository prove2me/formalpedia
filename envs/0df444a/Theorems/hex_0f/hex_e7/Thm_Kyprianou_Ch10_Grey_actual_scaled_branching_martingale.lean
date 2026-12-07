-- Prove2me | Theorems.hex_0f.hex_e7.Thm_Kyprianou_Ch10_Grey_actual_scaled_branching_martingale
-- name    : Kyprianou.Ch10.Grey.actual_scaled_branching_martingale
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T14:37:11.441221+00:00
-- url     : https://prove2.me/theorems/0fe710dc-d468-5b9c-a48f-44d28c677f9b
-- title:
--   The scaled population is a martingale in its actual natural history
-- statement:
--   Use the exact conditional first moment under the original law on every past event. The exponential scaling cancels the decay, so uniqueness of conditional expectation gives the martingale.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Martingale.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.actual_scaled_branching_martingale {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hT : HasIdentifiedMechanism Y T) (hk : T.killing = 0)
    (ρ : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hn : 0 ≤ ρ)
    (x : Time) (hx : 0 < x) :
    ∃ F : Filtration Time m, (∀ t, F t = naturalPast Y t) ∧ OriginalLawMartingaleClause Y F ρ x := by sorry
