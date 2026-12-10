-- Prove2me | Theorems.hex_1c.hex_5d.Thm_Dangalchev2026_thm3
-- name    : Dangalchev2026.thm3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:23:54.771275+00:00
-- url     : https://prove2.me/theorems/1c5dea21-334b-595d-8ee0-41cb4fd8dc87
-- title:
--   Theorem 3: closeness of $K_n\bar K_n$
-- statement:
--   $C(K_n\bar K_n)=(9n^2-n)/8$ for every $n$.
-- source:
--   C. Dangalchev, Closeness of Complementary Prism Graphs, arXiv:2612.06989v1 (2026), Theorem 3

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem thm3 (n : ℕ) :
    closeness (compPrism (⊤ : SimpleGraph (Fin n))) = (9 * (n : ℚ) ^ 2 - n) / 8 := by sorry

end Dangalchev2026
