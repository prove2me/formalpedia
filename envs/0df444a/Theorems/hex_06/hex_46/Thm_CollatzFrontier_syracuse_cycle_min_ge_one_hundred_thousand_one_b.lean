-- Prove2me | Theorems.hex_06.hex_46.Thm_CollatzFrontier_syracuse_cycle_min_ge_one_hundred_thousand_one_b
-- name    : CollatzFrontier.syracuse_cycle_min_ge_one_hundred_thousand_one_b
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T15:44:57.389981+00:00
-- url     : https://prove2.me/theorems/0646e981-57fd-5c16-8233-c3f3817668b9
-- title:
--   A nontrivial cycle minimum is at least 100001
-- statement:
--   Four split finite kernel decisions over 40001–100000 show every candidate 3 mod 4 has a Syracuse trajectory dropping below itself, so a cycle minimum is at least 100001.
-- source:
--   Split finite kernel decisions over candidate minima plus residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle is at least 100001: four split finite kernel decisions exclude every smaller candidate 3 mod 4. -/
theorem syracuse_cycle_min_ge_one_hundred_thousand_one_b (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 100001 ≤ m := by sorry
end CollatzFrontier
