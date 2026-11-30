-- Prove2me | Theorems.hex_03.hex_bb.Thm_Nikodym_MultiQuad_monoBasis_repr_sum
-- name    : Nikodym.MultiQuad.monoBasis_repr_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:03:55.142212+00:00
-- url     : https://prove2.me/theorems/03bb1b53-56c7-518b-b787-bdc1e03ad020
-- title:
--   Multi Quad: mono Basis repr sum
-- statement:
--   Blueprint K03: every element is the sum of its coordinates times the monomials.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L73-L77
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L73-L77

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Theorems.hex_30.hex_1e.Thm_Nikodym_MultiQuad_Admissible_mono

set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.monoBasis_repr_sum (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) :
    ∑ S, ((monoBasis hr1 hsq hcop).repr x S : Order r) * mono r S = x := by sorry
