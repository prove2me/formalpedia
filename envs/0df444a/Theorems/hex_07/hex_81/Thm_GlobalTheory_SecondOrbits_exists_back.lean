-- Prove2me | Theorems.hex_07.hex_81.Thm_GlobalTheory_SecondOrbits_exists_back
-- name    : GlobalTheory.SecondOrbits.exists_back
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:05:40.883547+00:00
-- url     : https://prove2.me/theorems/0781db81-2fc8-45fc-8b97-7a33d2ea053d
-- title:
--   Second Orbits: exists back
-- statement:
--   The Second Orbits construction uses the exists back property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PlacesOffFirstOrbits.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PlacesOffFirstOrbits.lean#L21-L28

import Mathlib
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_d1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeOfLiesOver
import Definitions.hex_7a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlacesOffFirstOrbits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
open GlobalTheory GlobalTheory.SecondOrbits
variable {V H : Type} [AddCommGroup H] [Finite H] {h : H} {bs : H → H}

theorem GlobalTheory.SecondOrbits.exists_back (a : H) (i : ℕ) : ∃ k, k < addOrderOf h ∧ a + i • h + k • h = a := by sorry
