-- Prove2me | Theorems.hex_3c.hex_e8.Thm_JezernikReineke2026_epsOpt_irrational
-- name    : JezernikReineke2026.epsOpt_irrational
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:57:48.242812+00:00
-- url     : https://prove2.me/theorems/3ce837da-fbf4-5a88-a804-ca46c335e724
-- title:
--   Section 2: eps_opt is irrational for k >= 2
-- statement:
--   For every k >= 2, eps_opt is irrational.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 2

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem epsOpt_irrational (k : ℕ) (hk : 2 ≤ k) : Irrational (epsOpt k) := by
  sorry

end JezernikReineke2026
