-- Prove2me | Theorems.hex_02.hex_a4.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_sum_biUnion_le_sum_sum
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.sum_biUnion_le_sum_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:36:39.416937+00:00
-- url     : https://prove2.me/theorems/02a4679c-6257-4fa9-85b5-1bca2f7d6f74
-- title:
--   Frobenius Power Series: sum bi Union le sum sum
-- statement:
--   The Frobenius Power Series construction uses the sum bi Union le sum sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsSumPadicValIntWindowEq.lean#L204-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsSumPadicValIntWindowEq.lean#L204-L212

import Mathlib
import Definitions.hex_0d.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsSumPadicValIntWindowEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Finset

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.sum_biUnion_le_sum_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι → Finset ℤ)
    (f : ℤ → ℕ) : ∑ i ∈ s.biUnion t, f i ≤ ∑ k ∈ s, ∑ i ∈ t k, f i := by sorry
