-- Prove2me | Theorems.hex_15.hex_a5.Thm_Formalism_MainNotions_ShortIntervalPrimes_prop_two_six_family_of_congruence_form
-- name    : Formalism.MainNotions.ShortIntervalPrimes.prop_two_six_family_of_congruence_form
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:48:25.365132+00:00
-- url     : https://prove2.me/theorems/15a5e3d8-811a-5ade-aebc-d6c82158660a
-- title:
--   Short Interval Primes: prop two six family of congruence form
-- statement:
--   The Short Interval Primes construction uses the prop two six family of congruence form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/ShortIntervalPrimes.lean#L408-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/ShortIntervalPrimes.lean#L408-L410

import Mathlib
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_a7.hex_10.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FiltrationCocycleLiftCriterion
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory NumberField Filter Topology MeasureTheory
variable {eps : ℝ}

theorem Formalism.MainNotions.ShortIntervalPrimes.prop_two_six_family_of_congruence_form (Fm : FamP eps) (h : FamilyPropTwoSixCongruenceForm Fm) : Conclusion6Family Fm := by sorry
