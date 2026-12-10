-- Prove2me | Theorems.hex_41.hex_38.Thm_JezernikReineke2026_eps_lt_one_lt
-- name    : JezernikReineke2026.eps_lt_one_lt
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:57:26.882648+00:00
-- url     : https://prove2.me/theorems/41383627-64c4-5770-8caf-a7ea6e85231b
-- title:
--   Section 2: 0 < eps_opt < 1 < epsHat for k >= 2
-- statement:
--   For k >= 2, 0 < eps_opt < 1 < epsHat.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 2

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem eps_lt_one_lt (k : ℕ) (hk : 2 ≤ k) : 0 < epsOpt k ∧ epsOpt k < 1 ∧ 1 < epsHat k := by
  sorry

end JezernikReineke2026
