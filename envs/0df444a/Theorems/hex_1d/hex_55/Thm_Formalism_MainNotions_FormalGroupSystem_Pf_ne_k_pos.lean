-- Prove2me | Theorems.hex_1d.hex_55.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ne_k_pos
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ne_k_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:05:03.33222+00:00
-- url     : https://prove2.me/theorems/1d55e6a1-d9b5-5ff9-9735-aeceedf49657
-- title:
--   Pf: ne k pos
-- statement:
--   The Pf construction uses the ne k pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NeSumLe.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NeSumLe.lean#L50-L53

import Definitions.hex_e6.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PriceBoundLargePrimes
import Definitions.hex_e3.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeSumLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ne_k_pos : (1 : ℝ) ≤ D.R.k := by sorry
