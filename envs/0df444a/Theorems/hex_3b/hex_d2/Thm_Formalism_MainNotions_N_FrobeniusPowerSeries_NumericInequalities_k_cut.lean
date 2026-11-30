-- Prove2me | Theorems.hex_3b.hex_d2.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_NumericInequalities_k_cut
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities.k_cut
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:49:51.064491+00:00
-- url     : https://prove2.me/theorems/3bd2ed5e-b569-5437-ad2e-45ddb68b6772
-- title:
--   Numeric Inequalities: k cut
-- statement:
--   The Numeric Inequalities construction uses the k cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InvSubOneSqLeInv.lean#L127-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InvSubOneSqLeInv.lean#L127-L141

import Mathlib
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities
variable {x : ℝ}

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities.k_cut (hx : 11 ≤ x) :
    (x - 1)⁻¹ - x⁻¹ + (x - 1)⁻¹ ^ 2 * (x - 2)⁻¹ ≤ 5 / 4 * x⁻¹ ^ 2 := by sorry
