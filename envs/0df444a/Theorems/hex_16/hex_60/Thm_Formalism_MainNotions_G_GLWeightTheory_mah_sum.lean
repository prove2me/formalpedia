-- Prove2me | Theorems.hex_16.hex_60.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_sum
-- name    : Formalism.MainNotions.G.GLWeightTheory.mah_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:31:27.088154+00:00
-- url     : https://prove2.me/theorems/16608276-caf9-5c9a-ae9e-af876c300f45
-- title:
--   GLWeight Theory: mah sum
-- statement:
--   The GLWeight Theory construction uses the mah sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L46-L54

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

theorem Formalism.MainNotions.G.GLWeightTheory.mah_sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℚ) (j : ℕ) :
    mah (fun n => ∑ l ∈ s, F l n) j = ∑ l ∈ s, mah (F l) j := by sorry
