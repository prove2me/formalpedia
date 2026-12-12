-- Prove2me | Theorems.hex_13.hex_55.Thm_MinSharing_pairCode_cover
-- name    : MinSharing.pairCode_cover
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T01:19:34.332399+00:00
-- url     : https://prove2.me/theorems/1355f75f-7d2b-5de8-84ed-256a261b1bcd
-- title:
--   Every fPO consumption graph has a simultaneous pairwise threshold code
-- statement:
--   Let $v$ be a real valuation matrix with $m\ge1$ objects, and let $y$ be an fPO allocation. For every unordered agent pair $p$ there exist an anchor $a_p$ and a natural number $k_p$ strictly below the corresponding count $N_p$ of ternary strings, chosen simultaneously so that
--   $$y_{io}>0\iff \text{all pairs permit agent }i\text{ at object }o.$$
--   Here pair $p$ uses the threshold at $a_p$ and reads its ternary choices from $k_p/N_p$.
--
--   This is the coverage direction for an enumeration based on all pairs at once. No consistency of the chosen thresholds as ratios of a single weight vector is required after rounding.
-- source:
--   Sandomirskiy and Segal-Halevi, Efficient Fair Division with Minimal Sharing, https://arxiv.org/pdf/1908.01669v3, pp.16–18, proofs of Lemmas 3.8 and 3.9, with Corollary 2.4 on p.10. Auxiliary simultaneous pair encoding.

import Definitions.hex_68.hex_8f.Def_MinSharing_PairCode

set_option autoImplicit false
open CompetitiveChores.RichFamily

namespace MinSharing
open PairCode

theorem pairCode_cover {n m : ℕ} (hm : 1 ≤ m) (v y : Fin n → Fin m → ℝ)
    (hy : IsParetoOptimal v y) :
    ∃ (a : Pair n → Fin m) (k : Pair n → ℕ), (∀ p, k p < count v p (a p)) ∧
      ∀ i j, 0 < y i j ↔ allows v a (fun p => (k p : ℝ) / (count v p (a p) : ℝ)) i j := by sorry

end MinSharing
