-- Prove2me | Theorems.hex_13.hex_f5.Thm_Polynomial_eval_comp_X_sub_C
-- name    : Polynomial.eval_comp_X_sub_C
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:25:36.170373+00:00
-- url     : https://prove2.me/theorems/13f53b4a-ab88-43f8-9b64-4606de8b5865
-- title:
--   Polynomial: eval comp X sub C
-- statement:
--   Blueprint A04′ (polynomial lemmas): `(p.comp (X - C e)).eval x = p.eval (x - e)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/PolyAsymptotics.lean#L98-L99
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/PolyAsymptotics.lean#L98-L99

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
set_option autoImplicit true
open Polynomial
open Filter
variable {R : Type*} [CommRing R]

theorem Polynomial.eval_comp_X_sub_C (p : R[X]) (e x : R) : (p.comp (X - C e)).eval x = p.eval (x - e) := by sorry
