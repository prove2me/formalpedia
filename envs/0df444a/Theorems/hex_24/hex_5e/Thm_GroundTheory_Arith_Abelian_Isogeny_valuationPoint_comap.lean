-- Prove2me | Theorems.hex_24.hex_5e.Thm_GroundTheory_Arith_Abelian_Isogeny_valuationPoint_comap
-- name    : GroundTheory.Arith.Abelian.Isogeny.valuationPoint_comap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:16:38.403145+00:00
-- url     : https://prove2.me/theorems/245e2763-a737-4843-9862-35449b4ed7f4
-- title:
--   Isogeny: valuation Point comap
-- statement:
--   The Isogeny construction uses the valuation Point comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyValuation.lean#L328-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyValuation.lean#L328-L331

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F]
variable [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic]
  [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny

theorem GroundTheory.Arith.Abelian.Isogeny.valuationPoint_comap (φ : Isogeny E E') (R : E.toAffine.Point)
    (f : E'.toAffine.FunctionField) :
    valuationPoint E R (φ.comap f) = valuationPoint E' (φ.pointMap R) f ^ φ.ramIdx := by sorry
