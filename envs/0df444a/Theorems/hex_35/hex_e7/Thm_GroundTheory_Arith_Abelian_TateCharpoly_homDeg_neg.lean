-- Prove2me | Theorems.hex_35.hex_e7.Thm_GroundTheory_Arith_Abelian_TateCharpoly_homDeg_neg
-- name    : GroundTheory.Arith.Abelian.TateCharpoly.homDeg_neg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:04:38.342675+00:00
-- url     : https://prove2.me/theorems/35e75142-571d-5456-808c-9e53d37c0299
-- title:
--   Tate Charpoly: hom Deg neg
-- statement:
--   The Tate Charpoly construction uses the hom Deg neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/TateCharpoly.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/TateCharpoly.lean#L55-L57

import Mathlib
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
import Definitions.hex_a6.hex_7b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairingTate
import Definitions.hex_98.hex_0a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve PadicInt
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F]
open GroundTheory.Arith.Abelian.TateCharpoly
variable {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]

theorem GroundTheory.Arith.Abelian.TateCharpoly.homDeg_neg (Q : isogHom E E') : homDeg (-Q) = homDeg Q := by sorry
