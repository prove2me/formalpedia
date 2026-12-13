-- Prove2me | Theorems.hex_2a.hex_a8.Thm_Dewan2026Eventown_distinguishes_univ
-- name    : Dewan2026Eventown.distinguishes_univ
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:59:31.555734+00:00
-- url     : https://prove2.me/theorems/2aa8daa9-894f-5282-8612-b9b805dc705b
-- title:
--   [n] distinguishes every family
-- statement:
--   The whole ground set [n] distinguishes every family F.
-- source:
--   A. Dewan, A Short Combinatorial Proof of the Eventown Theorem, arXiv:2612.16887 (2026), Proof of the Eventown theorem, first line

import Definitions.hex_d2.hex_b8.Def_Dewan2026Eventown_Defs
import Mathlib

namespace Dewan2026Eventown

open Finset

theorem distinguishes_univ {n : ℕ} (F : Finset (Finset (Fin n))) : Distinguishes F univ := by
  sorry

end Dewan2026Eventown
