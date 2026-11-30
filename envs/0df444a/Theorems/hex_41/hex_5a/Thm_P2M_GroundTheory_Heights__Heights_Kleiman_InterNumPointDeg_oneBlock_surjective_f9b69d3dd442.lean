-- Prove2me | Theorems.hex_41.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_InterNumPointDeg_oneBlock_surjective_f9b69d3dd442
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_InterNumPointDeg_oneBlock_surjective_f9b69d3dd442
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T07:57:11.306267+00:00
-- url     : https://prove2.me/theorems/415ad700-a2c6-4ba6-94b1-0a25de7174a6
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Inter Num Point Deg one Block surjective f9b69d3dd442: P2 M Ground Theory Heights  Heights Kleiman Inter Num Point Deg one Block surjective f9b69d3dd442
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Inter Num Point Deg one Block surjective f9b69d3dd442 construction uses the P2 M Ground Theory Heights  Heights Kleiman Inter Num Point Deg one Block surjective f9b69d3dd442 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PInterNumPointDeg.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PInterNumPointDeg.lean#L61-L64

import Mathlib
import Definitions.hex_2a.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StInterNumPointDeg
import Definitions.hex_f9.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_InterNumRestrictSt
import Definitions.hex_80.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PInterNumPoint
import Definitions.hex_9c.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PHilbertPoint
import Definitions.hex_2d.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PHilbertPositive
import Definitions.hex_04.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleDim
import Definitions.hex_56.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PInterNumPointDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.InterNumPointDeg
variable {k : Type u} [Field k] {N : ℕ}
variable [Small.{w} k] (pp : Ideal (Poly k N)) [pp.IsPrime]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_InterNumPointDeg_oneBlock_surjective_f9b69d3dd442 (f : Poly k N) :
    oneBlock (S := k) (N := N) (rename (HilbertPositive.blockEquiv N).symm f) = f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«InterNumPointDeg».«oneBlock_surjective» := P2M_GroundTheory_Heights__Heights_Kleiman_InterNumPointDeg_oneBlock_surjective_f9b69d3dd442
