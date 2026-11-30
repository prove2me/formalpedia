-- Prove2me | Theorems.hex_24.hex_0d.Thm_Formalism_MainNotions_closed_eventually_levelPrimeCoprimeStabiliser
-- name    : Formalism.MainNotions.closed_eventually_levelPrimeCoprimeStabiliser
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:58:57.863634+00:00
-- url     : https://prove2.me/theorems/240db309-c8b6-558a-9477-97b425742eea
-- title:
--   Main Notions: closed eventually level Prime Coprime Stabiliser
-- statement:
--   The Main Notions construction uses the closed eventually level Prime Coprime Stabiliser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/PlugDgt.lean#L102-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/PlugDgt.lean#L102-L106

import Definitions.hex_a7.hex_74.Def_Formalism_SharpRestriction_SmoothDesignExistence_FamilyLevelPrimeInputsOfSizes
import Definitions.hex_7a.hex_57.Def_Formalism_SharpRestriction_SmoothDesignExistence_DesignExistsDes
import Definitions.hex_71.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_PlugDgt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.Pk

theorem Formalism.MainNotions.closed_eventually_levelPrimeCoprimeStabiliser (𝒞 : FamClass) (C0 : ℝ) :
    Closed (Des 𝒞 C0) fun Fm _ => ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (_ : Fm.x1 < x) (i : Fm.Ix x), WeightDegreeSizes.LevelPrimeCoprimeStabiliser (Fm.D x i) := by sorry
