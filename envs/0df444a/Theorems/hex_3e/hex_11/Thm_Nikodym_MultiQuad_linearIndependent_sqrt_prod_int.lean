-- Prove2me | Theorems.hex_3e.hex_11.Thm_Nikodym_MultiQuad_linearIndependent_sqrt_prod_int
-- name    : Nikodym.MultiQuad.linearIndependent_sqrt_prod_int
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:17:17.732776+00:00
-- url     : https://prove2.me/theorems/3e1173ea-e486-4a04-9f38-60cd8acb4b7c
-- title:
--   Multi Quad: linear Independent sqrt prod int
-- statement:
--   Blueprint K01 over `ℤ`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L388-L392
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L388-L392

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.linearIndependent_sqrt_prod_int
    (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) :
    LinearIndependent ℤ (fun S : Finset (Fin m) => Real.sqrt (∏ j ∈ S, (r j : ℝ))) := by sorry
