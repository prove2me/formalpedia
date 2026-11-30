-- Prove2me | Theorems.hex_13.hex_29.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_add
-- name    : Formalism.MainNotions.G.GLWeightTheory.mah_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:47:26.187073+00:00
-- url     : https://prove2.me/theorems/132903fc-af04-4743-9622-c26ec6a1e724
-- title:
--   GLWeight Theory: mah add
-- statement:
--   The GLWeight Theory construction uses the mah add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L16-L17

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

theorem Formalism.MainNotions.G.GLWeightTheory.mah_add (f g : ℕ → ℚ) (j : ℕ) : mah (f + g) j = mah f j + mah g j := by sorry
