-- Prove2me | Theorems.hex_23.hex_0e.Thm_Nikodym_MultiQuad_conj_mono
-- name    : Nikodym.MultiQuad.conj_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:53.920258+00:00
-- url     : https://prove2.me/theorems/230e5b44-37be-5f1a-8d41-c344ebfe0a16
-- title:
--   Multi Quad: conj mono
-- statement:
--   Blueprint K02: `τ_ε(mono S) = ε_S · mono S`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L261-L265
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L261-L265

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.conj_mono (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (S : Finset (Fin m)) :
    conj r ε (mono r S) = (sgn ε S : Order r) * mono r S := by sorry
