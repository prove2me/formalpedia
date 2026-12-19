-- Prove2me | Theorems.hex_17.hex_a5.Thm_BuenoPerez2026_theorem_1_1
-- name    : BuenoPerez2026.theorem_1_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:23:51.084487+00:00
-- url     : https://prove2.me/theorems/17a51252-b8e0-57b1-8a74-801899a31a82
-- title:
--   Theorem 1.1: for n >= 4 the minimum of beta over graphs of order n is tau_n (open)
-- statement:
--   For every n >= 4, tau_n is the least value of beta(G) = max(lambda_2(G), lambda_2(complement)) over all graphs G on n labelled vertices: it is attained and every graph has beta(G) >= tau_n.
-- source:
--   M. I. Bueno and J. Pérez, Algebraic connectivity of complementary graphs at fixed order, arXiv:2612.17055 (2026), Theorem 1.1

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib

namespace BuenoPerez2026

open Matrix

theorem theorem_1_1 (n : ℕ) (hn : 4 ≤ n) :
    IsLeast {β : ℝ | ∃ G : SimpleGraph (Fin n), beta G = β} (tau n) := by
  sorry

end BuenoPerez2026
