-- Prove2me | Theorems.hex_0b.hex_d5.Thm_GroundTheory_Arith_Abelian_ordPoint_some_poly_of_eval_ne
-- name    : GroundTheory.Arith.Abelian.ordPoint_some_poly_of_eval_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:03:33.679405+00:00
-- url     : https://prove2.me/theorems/0bd53e04-c8db-52d9-8f17-f7c25e863de5
-- title:
--   Abelian: ord Point some poly of eval ne
-- statement:
--   The Abelian construction uses the ord Point some poly of eval ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyRamification.lean#L40-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyRamification.lean#L40-L62

import Mathlib
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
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
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
variable (E)

theorem GroundTheory.Arith.Abelian.ordPoint_some_poly_of_eval_ne {x₀ y₀ : F} (h : E.toAffine.Nonsingular x₀ y₀) {p : F[X]}
    (hp : p.eval x₀ ≠ 0) :
    ordPoint E (.some x₀ y₀ h) (algebraMap F[X] E.toAffine.FunctionField p) = 0 := by sorry
