-- Prove2me | Theorems.hex_26.hex_65.Thm_Yao2026CycleCounts_sum_graphProb_subset
-- name    : Yao2026CycleCounts.sum_graphProb_subset
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:42.878009+00:00
-- url     : https://prove2.me/theorems/2665d8f7-1bc0-54aa-85dc-46233766049a
-- title:
--   Independence: P(C is present) = product of p_e over C
-- statement:
--   For a set C of possible edges, the probability that every edge of C is present is the product of p_e over e in C.
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Section 3, proof of Theorem 2.4

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem sum_graphProb_subset (N : ℕ) [NeZero N] (c α : ℝ) (C : Finset (Sym2 (ZMod N)))
    (hC : C ⊆ offDiag N) :
    ∑ E ∈ (offDiag N).powerset, (if C ⊆ E then graphProb N c α E else 0)
      = ∏ e ∈ C, pEdge c α e := by
  sorry

end Yao2026CycleCounts
