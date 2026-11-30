-- Prove2me | Theorems.hex_22.hex_9b.Thm_Nikodym_MultiQuad_gen_mul_mono_of_mem
-- name    : Nikodym.MultiQuad.gen_mul_mono_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:49:36.152912+00:00
-- url     : https://prove2.me/theorems/229bc2cf-10ab-5d3d-a8b8-d9fca490f431
-- title:
--   Multi Quad: gen mul mono of mem
-- statement:
--   Blueprint K02: if `j ∈ S` then `gen j * mono S = rⱼ * mono (S.erase j)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L84-L86
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L84-L86

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.gen_mul_mono_of_mem (r : Fin m → ℕ) {j : Fin m} {S : Finset (Fin m)}
    (hj : j ∈ S) : gen r j * mono r S = (r j : Order r) * mono r (S.erase j) := by sorry
