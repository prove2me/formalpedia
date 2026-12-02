-- Prove2me | Theorems.hex_07.hex_a0.Thm_SquareMaximality_ClosedWalk_centralBinomialEvenSeries
-- name    : SquareMaximality.ClosedWalk.centralBinomialEvenSeries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:13:09.170281+00:00
-- url     : https://prove2.me/theorems/07a06f86-1735-53a2-9902-da1605caca1e
-- title:
--   Closed Walk: central Binomial Even Series
-- statement:
--   Expanded, definition-free spelling of the endpoint identity.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Series.lean#L544-L549
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Series.lean#L544-L549

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
set_option autoImplicit true
open SquareMaximality
open SquareMaximality.ClosedWalk
open Filter Finset
open scoped Topology

theorem SquareMaximality.ClosedWalk.centralBinomialEvenSeries :
    (∑' a : ℕ,
      (Nat.choose (4 * (a + 1)) (2 * (a + 1)) : ℝ) /
        ((2 * (a + 1) : ℕ) * (4 : ℝ) ^ (2 * (a + 1)))) =
      Real.log (4 / (1 + Real.sqrt 2)) := by sorry
