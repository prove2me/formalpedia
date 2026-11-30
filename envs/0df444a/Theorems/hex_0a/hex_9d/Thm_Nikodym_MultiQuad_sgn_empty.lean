-- Prove2me | Theorems.hex_0a.hex_9d.Thm_Nikodym_MultiQuad_sgn_empty
-- name    : Nikodym.MultiQuad.sgn_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:59:21.188136+00:00
-- url     : https://prove2.me/theorems/0a9d7a02-6857-5a31-85e3-04fee1943b8a
-- title:
--   Multi Quad: sgn empty
-- statement:
--   Blueprint K03: the sign of the empty set is `1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L92-L93
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L92-L93

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.sgn_empty (ε : Fin m → ℤˣ) : sgn ε ∅ = 1 := by sorry
