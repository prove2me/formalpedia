-- Prove2me | Theorems.hex_1c.hex_23.Thm_Formalism_MainNotions_LemmaBAlt_prin_lower
-- name    : Formalism.MainNotions.LemmaBAlt.prin_lower
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:36:04.641419+00:00
-- url     : https://prove2.me/theorems/1c239e72-e428-51bb-8e73-b56a2e602f09
-- title:
--   Lemma BAlt: prin lower
-- statement:
--   The Lemma BAlt construction uses the prin lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/IntegralJointTypeSumOfParts.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/IntegralJointTypeSumOfParts.lean#L58-L59

import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.LemmaBAlt.prin_lower {n : ℕ} (mu : Fin n → ℤ) : DomLowerSet (prin mu) := by sorry
