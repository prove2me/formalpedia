-- Prove2me | Theorems.hex_44.hex_ff.Thm_GroundTheory_Arith_Abelian_Isogeny_val_eq_some_x_y
-- name    : GroundTheory.Arith.Abelian.Isogeny.val_eq_some_x_y
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:31:47.201147+00:00
-- url     : https://prove2.me/theorems/44ff2672-b868-545d-9d30-eb936942997d
-- title:
--   Isogeny: val eq some x y
-- statement:
--   The Isogeny construction uses the val eq some x y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/SupersingularPowField.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/SupersingularPowField.lean#L21-L23

import Mathlib
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Definitions.hex_7e.hex_a7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SupersingularPowField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F] [DecidableEq F] (E E' : WeierstrassCurve F) (p : ℕ)
  [hp : Fact p.Prime] [CharP F p]
variable {E E'} [E.IsElliptic] [E'.IsElliptic]
omit [DecidableEq F] [E.IsElliptic] [E'.IsElliptic]

theorem GroundTheory.Arith.Abelian.Isogeny.val_eq_some_x_y (φ : Isogeny E E') : φ.1 = Point.some φ.x φ.y φ.nonsingular := by sorry
