-- Prove2me | Theorems.hex_25.hex_08.Thm_KStar_Choice_levelSnd_le
-- name    : KStar.Choice.levelSnd_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:51:32.444161+00:00
-- url     : https://prove2.me/theorems/25089ba8-a34b-5c75-9572-e408f0b63ad4
-- title:
--   Choice: level Snd le
-- statement:
--   The Choice construction uses the level Snd le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/NCInhab.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/NCInhab.lean#L38-L54

import Definitions.hex_30.hex_be.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_NCField
import Definitions.hex_f6.hex_e5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_LevelEqThreeFiveIff
import Definitions.hex_ac.hex_5e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_NCInhab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open KStar KStar.Choice

theorem KStar.Choice.levelSnd_le {N : ℕ} (hN : N ≠ 0) {z : ℝ} (hz : 4 * N + 8 < z) :
    (levelSnd N : ℝ) ≤ z ∧ ∀ l : ℕ, z / 2 < Real.log l → levelSnd N < l := by sorry
