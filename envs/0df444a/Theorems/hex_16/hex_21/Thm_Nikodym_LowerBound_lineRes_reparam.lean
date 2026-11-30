-- Prove2me | Theorems.hex_16.hex_21.Thm_Nikodym_LowerBound_lineRes_reparam
-- name    : Nikodym.LowerBound.lineRes_reparam
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:46:51.301657+00:00
-- url     : https://prove2.me/theorems/16219c3f-45c5-5641-bc29-78316b289f9c
-- title:
--   Lower Bound: line Res reparam
-- statement:
--   Blueprint F04: reparametrizing the line by `T ↦ a + c T` composes the restriction with the
--   degree-one polynomial `a + c T`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L322-L331
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L322-L331

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem Nikodym.LowerBound.lineRes_reparam (a c : K) (f : MvPolynomial (Fin d) K) :
    lineRes (b + a • v) (c • v) f =
      (lineRes b v f).comp (Polynomial.C a + Polynomial.C c * Polynomial.X) := by sorry
