-- Prove2me | Theorems.hex_2a.hex_8c.Thm_Nikodym_MultiQuad_sgn_update_of_mem
-- name    : Nikodym.MultiQuad.sgn_update_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:07:39.963899+00:00
-- url     : https://prove2.me/theorems/2a8c3b96-a778-550d-8762-eb6cb4ff81b3
-- title:
--   Multi Quad: sgn update of mem
-- statement:
--   Blueprint K03: flipping the coordinate `j ∈ S` of the sign vector.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L108-L115
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L108-L115

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.sgn_update_of_mem (ε : Fin m → ℤˣ) {j : Fin m} {S : Finset (Fin m)} (hj : j ∈ S)
    (u : ℤˣ) :
    sgn (Function.update ε j u) S = (u : ℤ) * ∏ x ∈ S.erase j, (ε x : ℤ) := by sorry
