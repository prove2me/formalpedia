-- Prove2me | Theorems.hex_21.hex_cd.Thm_Nikodym_MultiQuad_reduce_gen
-- name    : Nikodym.MultiQuad.reduce_gen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:32:17.980056+00:00
-- url     : https://prove2.me/theorems/21cde23d-dfdb-5fe7-9f6f-c3005c08ba61
-- title:
--   Multi Quad: reduce gen
-- statement:
--   Blueprint L02: reduction sends `gen j` to `s j`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Legendre.lean#L81-L84
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Legendre.lean#L81-L84

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
set_option autoImplicit true
open MvPolynomial
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.reduce_gen (r : Fin m → ℕ) {F : Type*} [Field F] (s : Fin m → F)
    (hs : ∀ j, s j ^ 2 = (r j : F)) (j : Fin m) :
    reduce r s hs (gen r j) = s j := by sorry
