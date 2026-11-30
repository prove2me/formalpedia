-- Prove2me | Theorems.hex_2d.hex_1d.Thm_GroundTheory_Arith_Abelian_autPoint_some
-- name    : GroundTheory.Arith.Abelian.autPoint_some
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:11:26.531128+00:00
-- url     : https://prove2.me/theorems/2d1da469-0b66-413f-bf6d-e693c806ddc2
-- title:
--   Abelian: aut Point some
-- statement:
--   The Abelian construction uses the aut Point some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilGaloisFunctionField.lean#L179-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilGaloisFunctionField.lean#L179-L180

import Mathlib
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Definitions.hex_e2.hex_41.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TorsionGalois
import Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WithZero
open scoped Polynomial.Bivariate
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] (W₀ : WeierstrassCurve K)
variable {Fd : Type*} [Field Fd] (V : WeierstrassCurve Fd) (τ : Fd ≃+* Fd)
  (hV : V.map (τ : Fd →+* Fd) = V)
variable [DecidableEq Fd]

theorem GroundTheory.Arith.Abelian.autPoint_some {x y : Fd} (h : V.toAffine.Nonsingular x y) :
    autPoint V τ hV (.some x y h) = .some (τ x) (τ y) (nonsingular_aut V τ hV h) := by sorry
