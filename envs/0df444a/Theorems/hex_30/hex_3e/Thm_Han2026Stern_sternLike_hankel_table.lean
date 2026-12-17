-- Prove2me | Theorems.hex_30.hex_3e.Thm_Han2026Stern_sternLike_hankel_table
-- name    : Han2026Stern.sternLike_hankel_table
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:45:46.951593+00:00
-- url     : https://prove2.me/theorems/303edffe-7d20-5439-b977-69f8b7ba15d7
-- title:
--   Hankel determinants of the Stern-like sequence of orders 1..5: 1, -1, -2, 8, -16
-- statement:
--   The Hankel determinants of G_1 of orders 1 to 5 are 1, -1, -2, 8, -16.
-- source:
--   G.-N. Han, Nonvanishing of the Hankel determinants of Stern's diatomic sequence, arXiv:2612.26228 (2026), Section 4, list of H_n(G_1)

import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
import Mathlib

namespace Han2026Stern

open Polynomial

theorem sternLike_hankel_table :
    hankel sternLike 1 = 1 ∧ hankel sternLike 2 = -1 ∧ hankel sternLike 3 = -2 ∧
      hankel sternLike 4 = 8 ∧ hankel sternLike 5 = -16 := by
  sorry

end Han2026Stern
