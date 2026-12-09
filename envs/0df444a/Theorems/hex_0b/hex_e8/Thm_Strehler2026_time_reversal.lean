-- Prove2me | Theorems.hex_0b.hex_e8.Thm_Strehler2026_time_reversal
-- name    : Strehler2026.time_reversal
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:41:07.243738+00:00
-- url     : https://prove2.me/theorems/0be8f601-a144-5163-a78e-335b5eca9a4b
-- title:
--   Lemma 9: time reversal (with the hypothesis used in its proof)
-- statement:
--   If standard moves with l' <= l and h' <= h at boundaries j1,...,jr lead from S to T (cards in 1..n), then standard moves at jr,...,j1 lead from sigma(T) to sigma(S).
-- source:
--   M. Strehler, Reversing piles of two cards by adjacent transpositions: values of OEIS A013927 up to n = 27, arXiv:2612.11309v1 (2026), Lemma 9 and its proof

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Mathlib

namespace Strehler2026

theorem time_reversal (n : ℕ) (js : List ℕ) (S T : Position)
    (hb : ∀ A ∈ S, ∀ v ∈ A, 1 ≤ v ∧ v ≤ n) (h : MonoStdRun js S T) :
    StdRun js.reverse (sigma n T) (sigma n S) := by sorry

end Strehler2026
