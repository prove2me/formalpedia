-- Prove2me | Theorems.hex_30.hex_7b.Thm_RandAKR_zero_error_graph
-- name    : RandAKR.zero_error_graph
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:26:11.193869+00:00
-- url     : https://prove2.me/theorems/307b1efb-e3e2-5e2a-8c2a-f87578d60135
-- title:
--   Remark (zero-error complexity) — $R_0(f)=\Omega(n^{3/2})$ for monotone graph properties
-- statement:
--   Let $f$ be a nontrivial monotone property of graphs on $n$ vertices, and let $R_0(f)$ be the least worst-case expected number of adjacency queries of a randomized algorithm that computes $f$ without error.
--
--   There is an absolute constant $c>0$ such that for every $n$ and every such $f$,
--   $$R_0(f)\ \ge\ c\,n^{3/2}.$$
--
--   This is the zero-error form of Theorem 1. It improves the $\Omega(n^{4/3}(\log n)^{1/3})$ bound of Chakrabarti and Khot for the same quantity.
--
--   **Formalization Note** Monotone means increasing or decreasing. The inequality is stated in the extended nonnegative reals.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 2, Remark (Zero-error complexity), first sentence, applied to Theorem 1

import Mathlib
import Definitions.hex_f8.hex_51.Def_RandAKR_Graph

namespace RandAKR
theorem zero_error_graph :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (f : SimpleGraph (Fin n) → Bool),
      IsGraphProperty f → (Monotone f ∨ Antitone f) → IsNontrivial f →
        ENNReal.ofReal (c * (n : ℝ) ^ (3 / 2 : ℝ)) ≤ R0 (graphFn f) := by sorry
end RandAKR
