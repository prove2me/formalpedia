-- Prove2me | Theorems.hex_21.hex_a3.Thm_Dewan2026Eventown_pairUnion_inter
-- name    : Dewan2026Eventown.pairUnion_inter
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:53.837816+00:00
-- url     : https://prove2.me/theorems/21a344ee-170f-54c5-a463-591f44a93c19
-- title:
--   Unions of pairs intersect as their index sets
-- statement:
--   pairUnion I ∩ pairUnion J = pairUnion (I ∩ J).
-- source:
--   A. Dewan, A Short Combinatorial Proof of the Eventown Theorem, arXiv:2612.16887 (2026), Construction in Section 1

import Definitions.hex_d2.hex_b8.Def_Dewan2026Eventown_Defs
import Mathlib

namespace Dewan2026Eventown

open Finset

theorem pairUnion_inter {n : ℕ} (I J : Finset (Fin (n / 2))) :
    pairUnion n I ∩ pairUnion n J = pairUnion n (I ∩ J) := by
  sorry

end Dewan2026Eventown
