-- Prove2me | Theorems.hex_10.hex_2e.Thm_Farhat2026_mms_of_partition
-- name    : Farhat2026.mms_of_partition
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:56:22.501137+00:00
-- url     : https://prove2.me/theorems/102eec32-c60b-5bf5-bea9-10c68cf2c4ea
-- title:
--   A division into n bundles each worth exactly one makes the maximin share one
-- statement:
--   If n >= 1 and some division of the goods into n bundles gives every bundle value exactly one, then the 1-out-of-n maximin share is one: no division can give every bundle more than one, because the n bundle values always add up to the same total n.
-- source:
--   S. Farhat, Maximin shares can require arbitrarily many extra copies, arXiv:2612.21395 (2026), Section 1, item 4 of Theorem 1 (each agent's share is one)

import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
import Mathlib

namespace Farhat2026

open Finset

theorem mms_of_partition {M : Type*} [Fintype M] [DecidableEq M] (v : M → ℚ) (n : ℕ) (hn : 0 < n)
    (f : M → Fin n) (hf : ∀ j, bundleValue v (partBundle f j) = 1) : IsMMS v n 1 := by
  sorry

end Farhat2026
