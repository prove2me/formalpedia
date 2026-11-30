-- Prove2me | Theorems.hex_48.hex_91.Thm_Nikodym_MultiQuad_sgn_eq_one_or
-- name    : Nikodym.MultiQuad.sgn_eq_one_or
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:07:28.248825+00:00
-- url     : https://prove2.me/theorems/4891176c-9e37-5f44-9b1b-bcf600571fff
-- title:
--   Multi Quad: sgn eq one or
-- statement:
--   Blueprint K03: `sgn ε S` is `±1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L96-L100
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L96-L100

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.sgn_eq_one_or (ε : Fin m → ℤˣ) (S : Finset (Fin m)) :
    sgn ε S = 1 ∨ sgn ε S = -1 := by sorry
