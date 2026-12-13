-- Prove2me | Theorems.hex_47.hex_e1.Thm_HollandLeinhardt_card_pairsWith
-- name    : HollandLeinhardt.card_pairsWith
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:27:54.694801+00:00
-- url     : https://prove2.me/theorems/47e1387f-2a07-5955-8207-15b96c215c38
-- title:
--   The number of pairs of k-subgraphs sharing j nodes
-- statement:
--   Let $V$ be a finite set with $g$ elements. For all $k, j$, the number of ordered pairs $(K, L)$ of $k$-subsets of $V$ with exactly $j$ common nodes (`pairsWith`) is
--   $$\binom gk \binom{g-k}{k-j} \binom kj.$$
--
--   _Role:_ the normalising count in $\bar p_j(u, v)$, Holland and Leinhardt (1975); Wasserman and Faust, *Social Network Analysis* (1994), §14.3, p. 578.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Counting.lean#L77-L87

import Mathlib
import Definitions.hex_65.hex_b9.Def_HL_Counting

open Finset
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem HollandLeinhardt.card_pairsWith (k j : ℕ) :
    #(pairsWith V k j) = (Fintype.card V).choose k * (Fintype.card V - k).choose (k - j) *
      k.choose j := by sorry
