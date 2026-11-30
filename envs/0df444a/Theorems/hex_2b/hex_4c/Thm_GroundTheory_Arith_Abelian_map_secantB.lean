-- Prove2me | Theorems.hex_2b.hex_4c.Thm_GroundTheory_Arith_Abelian_map_secantB
-- name    : GroundTheory.Arith.Abelian.map_secantB
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:00:06.187612+00:00
-- url     : https://prove2.me/theorems/2b4ce006-9c5b-55e9-aa93-72311bc91546
-- title:
--   Abelian: map secant B
-- statement:
--   The Abelian construction uses the map secant B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L148-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L148-L149

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {A : Type*} [CommRing A] (V : WeierstrassCurve A)

theorem GroundTheory.Arith.Abelian.map_secantB {B : Type*} [CommRing B] (f : A →+* B) (l : A) :
    f (secantB V l) = secantB (V.map f) (f l) := by sorry
