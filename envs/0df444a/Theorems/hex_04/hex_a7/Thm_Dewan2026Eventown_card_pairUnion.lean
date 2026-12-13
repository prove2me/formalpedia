-- Prove2me | Theorems.hex_04.hex_a7.Thm_Dewan2026Eventown_card_pairUnion
-- name    : Dewan2026Eventown.card_pairUnion
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:07.076843+00:00
-- url     : https://prove2.me/theorems/04a7b23a-f3dc-59a8-b22a-8db88b4515da
-- title:
--   A union of |I| pairs has 2|I| elements
-- statement:
--   |pairUnion I| = 2|I|.
-- source:
--   A. Dewan, A Short Combinatorial Proof of the Eventown Theorem, arXiv:2612.16887 (2026), Construction in Section 1

import Definitions.hex_d2.hex_b8.Def_Dewan2026Eventown_Defs
import Mathlib

namespace Dewan2026Eventown

open Finset

theorem card_pairUnion {n : ℕ} (I : Finset (Fin (n / 2))) : (pairUnion n I).card = 2 * I.card := by
  sorry

end Dewan2026Eventown
