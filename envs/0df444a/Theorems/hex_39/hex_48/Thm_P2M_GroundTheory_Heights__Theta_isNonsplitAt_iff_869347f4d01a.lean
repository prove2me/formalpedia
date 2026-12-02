-- Prove2me | Theorems.hex_39.hex_48.Thm_P2M_GroundTheory_Heights__Theta_isNonsplitAt_iff_869347f4d01a
-- name    : P2M_GroundTheory_Heights__Theta_isNonsplitAt_iff_869347f4d01a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T14:18:13.792529+00:00
-- url     : https://prove2.me/theorems/39482609-b732-5fac-ab89-c89f2f17d468
-- title:
--   P2 M Ground Theory Heights  Theta is Nonsplit At iff 869347f4d01a: P2 M Ground Theory Heights  Theta is Nonsplit At iff 869347f4d01a
-- statement:
--   The P2 M Ground Theory Heights  Theta is Nonsplit At iff 869347f4d01a construction uses the P2 M Ground Theory Heights  Theta is Nonsplit At iff 869347f4d01a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/RealPlace.lean#L132-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/RealPlace.lean#L132-L133

import Mathlib
import Definitions.hex_2b.hex_86.Def_GroundTheory_HeightsAndTheta_Theta_RealSignature
import Definitions.hex_86.hex_1e.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups
import Definitions.hex_bf.hex_10.Def_GroundTheory_AutomorphicForms_HermitianLocalForms
import Definitions.hex_92.hex_7b.Def_GroundTheory_HeightsAndTheta_Theta_RealPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open Matrix GroundTheory.Automorphic NumberField NumberField.InfinitePlace.Completion TensorProduct
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {w : InfinitePlace K} (hw : w.IsReal)

theorem P2M_GroundTheory_Heights__Theta_isNonsplitAt_iff_869347f4d01a : IsNonsplitAt E w ↔ realPlaceD (E := E) hw < 0 := by sorry

alias «GroundTheory».«Heights₂».«Theta».«isNonsplitAt_iff» := P2M_GroundTheory_Heights__Theta_isNonsplitAt_iff_869347f4d01a
