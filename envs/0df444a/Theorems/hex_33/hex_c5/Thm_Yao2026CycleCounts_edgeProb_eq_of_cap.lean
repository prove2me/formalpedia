-- Prove2me | Theorems.hex_33.hex_c5.Thm_Yao2026CycleCounts_edgeProb_eq_of_cap
-- name    : Yao2026CycleCounts.edgeProb_eq_of_cap
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:16.825891+00:00
-- url     : https://prove2.me/theorems/33c59393-25cb-5777-b7eb-f7384c2ed09d
-- title:
--   The cap min{.,1} is inactive when c N^(alpha-1) <= 1
-- statement:
--   For c >= 0, alpha >= 0, c N^(alpha-1) <= 1 and u != v, p(u,v) = c N^(alpha-1) rho(u,v)^(-alpha).
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Section 3, before Lemma 3.1

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem edgeProb_eq_of_cap {N : ℕ} [NeZero N] {c α : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α)
    (hcap : c * (N : ℝ) ^ (α - 1) ≤ 1) {u v : ZMod N} (huv : u ≠ v) :
    edgeProb c α u v = c * (N : ℝ) ^ (α - 1) * (rho u v : ℝ) ^ (-α) := by
  sorry

end Yao2026CycleCounts
