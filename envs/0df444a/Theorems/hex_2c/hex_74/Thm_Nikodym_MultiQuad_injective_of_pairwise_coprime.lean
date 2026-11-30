-- Prove2me | Theorems.hex_2c.hex_74.Thm_Nikodym_MultiQuad_injective_of_pairwise_coprime
-- name    : Nikodym.MultiQuad.injective_of_pairwise_coprime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:04:06.015535+00:00
-- url     : https://prove2.me/theorems/2c74bc13-7f5a-567f-9c80-9c64e0ced6ee
-- title:
--   Multi Quad: injective of pairwise coprime
-- statement:
--   Blueprint K01 (auxiliary): pairwise coprime numbers `> 1` are pairwise distinct.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L314-L320
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L314-L320

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.injective_of_pairwise_coprime (hr1 : ∀ j, 1 < r j)
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) : Function.Injective r := by sorry
