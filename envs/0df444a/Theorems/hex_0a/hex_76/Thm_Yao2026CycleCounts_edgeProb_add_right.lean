-- Prove2me | Theorems.hex_0a.hex_76.Thm_Yao2026CycleCounts_edgeProb_add_right
-- name    : Yao2026CycleCounts.edgeProb_add_right
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:53.96308+00:00
-- url     : https://prove2.me/theorems/0a76f699-c553-5950-8c28-47d7797ed24a
-- title:
--   Edge probability is rotation invariant
-- statement:
--   p(u+w, v+w) = p(u,v).
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Section 1, model

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem edgeProb_add_right {N : ℕ} (c α : ℝ) (u v w : ZMod N) :
    edgeProb c α (u + w) (v + w) = edgeProb c α u v := by
  sorry

end Yao2026CycleCounts
