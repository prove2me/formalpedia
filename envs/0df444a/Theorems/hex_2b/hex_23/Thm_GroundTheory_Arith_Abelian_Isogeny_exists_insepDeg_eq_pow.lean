-- Prove2me | Theorems.hex_2b.hex_23.Thm_GroundTheory_Arith_Abelian_Isogeny_exists_insepDeg_eq_pow
-- name    : GroundTheory.Arith.Abelian.Isogeny.exists_insepDeg_eq_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:12:22.674517+00:00
-- url     : https://prove2.me/theorems/2b232aac-9824-52af-be8a-8a5e8c979ac8
-- title:
--   Isogeny: exists insep Deg eq pow
-- statement:
--   The Isogeny construction uses the exists insep Deg eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenySeparable.lean#L169-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenySeparable.lean#L169-L173

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_6e.hex_cb.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenySeparable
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
open GroundTheory.Arith.Abelian.Isogeny

theorem GroundTheory.Arith.Abelian.Isogeny.exists_insepDeg_eq_pow (φ : Isogeny E E') : ∃ n, φ.insepDeg = ringExpChar F ^ n := by sorry
