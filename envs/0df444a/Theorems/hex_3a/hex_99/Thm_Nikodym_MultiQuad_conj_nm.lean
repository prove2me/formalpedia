-- Prove2me | Theorems.hex_3a.hex_99.Thm_Nikodym_MultiQuad_conj_nm
-- name    : Nikodym.MultiQuad.conj_nm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:19:42.762212+00:00
-- url     : https://prove2.me/theorems/3a993770-3868-5394-8156-23a48c39ae11
-- title:
--   Multi Quad: conj nm
-- statement:
--   Blueprint K05: the conjugate norm is fixed by every conjugation.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Norm.lean#L37-L42
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Norm.lean#L37-L42

import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.conj_nm (r : Fin m → ℕ) (δ : Fin m → ℤˣ) (x : Order r) :
    conj r δ (nm r x) = nm r x := by sorry
