-- Prove2me | Theorems.hex_15.hex_14.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LTB_uniq
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.LTB.uniq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:39:38.914822+00:00
-- url     : https://prove2.me/theorems/15141ea3-ce7e-4974-ad30-f6d2f0f0fb94
-- title:
--   LTB: uniq
-- statement:
--   The LTB construction uses the uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ThetaAtRootAlt.lean#L132-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ThetaAtRootAlt.lean#L132-L160

import Mathlib
import Definitions.hex_e6.hex_1d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGLLatBasisOfIsSplitEquiv
import Definitions.hex_99.hex_d4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ThetaAtRootAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.LTB.uniq {x₀ : O} (hx : x₀ ∈ IsLocalRing.maximalIdeal O) {c : O}
    (hc : C c ∈ Ideal.span {X - C x₀}) : c = 0 := by sorry
