-- Prove2me | Theorems.hex_15.hex_bb.Thm_Nikodym_MultiQuad_abs_sgn
-- name    : Nikodym.MultiQuad.abs_sgn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:00:02.721241+00:00
-- url     : https://prove2.me/theorems/15bbd206-4329-5767-9917-411788ad1464
-- title:
--   Multi Quad: abs sgn
-- statement:
--   Blueprint K03: `|sgn ε S| = 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L104-L105
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L104-L105

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.abs_sgn (ε : Fin m → ℤˣ) (S : Finset (Fin m)) : |sgn ε S| = 1 := by sorry
