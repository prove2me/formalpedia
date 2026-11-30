-- Prove2me | Theorems.hex_2d.hex_40.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_newton
-- name    : Formalism.MainNotions.G.GLWeightTheory.mah_newton
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:37:34.576492+00:00
-- url     : https://prove2.me/theorems/2d402fbf-9cba-5d21-b791-e620342b3da3
-- title:
--   GLWeight Theory: mah newton
-- statement:
--   The GLWeight Theory construction uses the mah newton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L81-L85

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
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

theorem Formalism.MainNotions.G.GLWeightTheory.mah_newton (f : ℕ → ℚ) (m : ℕ) : f m = ∑ j ∈ range (m + 1), mah f j * (m.choose j : ℚ) := by sorry
