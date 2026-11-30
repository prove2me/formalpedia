-- Prove2me | Theorems.hex_06.hex_6b.Thm_Formalism_MainNotions_G_GLWeightTheory_weighted_sum_shift_recombine
-- name    : Formalism.MainNotions.G.GLWeightTheory.weighted_sum_shift_recombine
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:19:50.329284+00:00
-- url     : https://prove2.me/theorems/066b6144-b681-57b0-bf35-279cbc4da1e1
-- title:
--   GLWeight Theory: weighted sum shift recombine
-- statement:
--   The GLWeight Theory construction uses the weighted sum shift recombine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/HeisenbergDividedPowerExpansion.lean#L11-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/HeisenbergDividedPowerExpansion.lean#L11-L34

import Definitions.hex_fb.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_RestAOfHighestVectorIntegrality
import Definitions.hex_8d.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HeisenbergDividedPowerExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.weighted_sum_shift_recombine {K M : Type*} [Field K] [AddCommGroup M] [Module K M] (c c' r : ℕ → K) (B : ℕ → M) (k : ℕ)
    (h0 : c' 0 = c 0) (hs : ∀ j, j < k + 1 → c' (j + 1) = c (j + 1) + c j * r j) (hz : c (k + 1) = 0) :
    ∑ j ∈ range (k + 1), c j • (B j + r j • B (j + 1)) = ∑ j ∈ range (k + 2), c' j • B j := by sorry
