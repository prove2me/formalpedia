-- Prove2me | Theorems.hex_0e.hex_91.Thm_JezernikReineke2026_numbers_q_two
-- name    : JezernikReineke2026.numbers_q_two
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:00:26.773761+00:00
-- url     : https://prove2.me/theorems/0e912530-88d6-55f5-9aa0-3f38984254bf
-- title:
--   Section 3.4: C_2 ~ 3.463, lambda_2 ~ 5.995, lambda_2/(1 + lambda_2) > 0.857
-- statement:
--   3.4626 < C_2 < 3.4628, 5.995 < lambda_2 < 5.996 and lambda_2/(1 + lambda_2) > 0.857.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.4, after Theorem 3.7

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem numbers_q_two :
    3.4626 < Cq 2 ∧ Cq 2 < 3.4628 ∧ 5.995 < lam 2 ∧ lam 2 < 5.996 ∧
      0.857 < lam 2 / (1 + lam 2) := by
  sorry

end JezernikReineke2026
