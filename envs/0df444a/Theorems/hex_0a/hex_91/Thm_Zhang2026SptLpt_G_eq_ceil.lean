-- Prove2me | Theorems.hex_0a.hex_91.Thm_Zhang2026SptLpt_G_eq_ceil
-- name    : Zhang2026SptLpt.G_eq_ceil
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:00:10.919096+00:00
-- url     : https://prove2.me/theorems/0a91ccad-ba89-5aa6-8a4d-3733e04611f3
-- title:
--   Lemma 3 setup: G uses the ceiling ceil(t/r)
-- statement:
--   For r >= 1, G r q = sum_{t=1}^q ceil(t/r).
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 3, Lemma 3

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem G_eq_ceil (r q : ℕ) (hr : 1 ≤ r) :
    G r q = ∑ t ∈ Icc 1 q, ⌈(t : ℚ) / r⌉₊ := by
  sorry

end Zhang2026SptLpt
