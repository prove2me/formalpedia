-- Prove2me | Theorems.hex_01.hex_ec.Thm_Nikodym_MultiQuad_mono_eq_prod_gen
-- name    : Nikodym.MultiQuad.mono_eq_prod_gen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:03:02.305187+00:00
-- url     : https://prove2.me/theorems/01ecb87a-e039-5ac3-8e7c-b6043732d7e6
-- title:
--   Multi Quad: mono eq prod gen
-- statement:
--   Blueprint K02: `mono S` is the product of the generators indexed by `S`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L53-L55
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L53-L55

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.mono_eq_prod_gen (r : Fin m → ℕ) (S : Finset (Fin m)) :
    mono r S = ∏ j ∈ S, gen r j := by sorry
