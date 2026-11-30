-- Prove2me | Theorems.hex_16.hex_04.Thm_Formalism_MainNotions_UnusedSlot80_RatAlg_crt_step
-- name    : Formalism.MainNotions.UnusedSlot80.RatAlg.crt_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:04:01.013268+00:00
-- url     : https://prove2.me/theorems/1604d968-5957-57de-90c1-09bec4ed290f
-- title:
--   Rat Alg: crt step
-- statement:
--   The Rat Alg construction uses the crt step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalInputsFromLiterature.lean#L43-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalInputsFromLiterature.lean#L43-L53

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_b4.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalInputsFromLiterature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.RatAlg
variable {R : Type*} [CommRing R]

theorem Formalism.MainNotions.UnusedSlot80.RatAlg.crt_step {t P a U : R} (hc : Cop t P a) (hP : ∃ k : ℕ, ∃ β : R, t ^ k * U = P * β)
    (ha : ∃ k : ℕ, ∃ α : R, t ^ k * U = a * α) : ∃ k : ℕ, ∃ γ : R, t ^ k * U = (P * a) * γ := by sorry
