-- Prove2me | Theorems.hex_05.hex_a8.Thm_GroundTheory_Arith_Abelian_formalGroup_map
-- name    : GroundTheory.Arith.Abelian.formalGroup_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:31:43.334068+00:00
-- url     : https://prove2.me/theorems/05a80c55-d6c4-58e6-a096-350b3e2c5e3c
-- title:
--   Abelian: formal Group map
-- statement:
--   The Abelian construction uses the formal Group map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupLaw.lean#L604-L607
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupLaw.lean#L604-L607

import Mathlib
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Definitions.hex_29.hex_5d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

theorem GroundTheory.Arith.Abelian.formalGroup_map {S : Type*} [CommRing S] (f : R →+* S) :
    (formalGroup W).map f = formalGroup (W.map f) := by sorry
