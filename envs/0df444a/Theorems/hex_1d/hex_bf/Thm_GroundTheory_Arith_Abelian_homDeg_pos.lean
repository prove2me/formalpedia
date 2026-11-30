-- Prove2me | Theorems.hex_1d.hex_bf.Thm_GroundTheory_Arith_Abelian_homDeg_pos
-- name    : GroundTheory.Arith.Abelian.homDeg_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:55:40.933362+00:00
-- url     : https://prove2.me/theorems/1dbf441d-480f-493b-b783-de6c2626e664
-- title:
--   Abelian: hom Deg pos
-- statement:
--   The Abelian construction uses the hom Deg pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualQuadratic.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualQuadratic.lean#L22-L24

import Mathlib
import Definitions.hex_46.hex_6a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualWeil
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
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
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic]

theorem GroundTheory.Arith.Abelian.homDeg_pos {Q : isogHom E E'} (hQ : Q ≠ 0) : 0 < homDeg Q := by sorry
