-- Prove2me | Theorems.hex_48.hex_85.Thm_Dewan2026Eventown_erase_distinguishes
-- name    : Dewan2026Eventown.erase_distinguishes
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:01.903155+00:00
-- url     : https://prove2.me/theorems/48852225-a12b-5691-8392-97a854fa64eb
-- title:
--   S minus x still distinguishes
-- statement:
--   If S distinguishes F, D ⊆ S, x is in D and every member of F meets D evenly, then S minus x distinguishes F.
-- source:
--   A. Dewan, A Short Combinatorial Proof of the Eventown Theorem, arXiv:2612.16887 (2026), Proof of the Eventown theorem

import Definitions.hex_d2.hex_b8.Def_Dewan2026Eventown_Defs
import Mathlib

namespace Dewan2026Eventown

open Finset

theorem erase_distinguishes {n : ℕ} {F : Finset (Finset (Fin n))} {S D : Finset (Fin n)}
    {x : Fin n} (hS : Distinguishes F S) (hDS : D ⊆ S) (hx : x ∈ D)
    (hD : ∀ C ∈ F, Even (C ∩ D).card) : Distinguishes F (S.erase x) := by
  sorry

end Dewan2026Eventown
