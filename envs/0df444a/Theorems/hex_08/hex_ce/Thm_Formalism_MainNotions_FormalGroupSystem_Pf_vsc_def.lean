-- Prove2me | Theorems.hex_08.hex_ce.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vsc_def
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.vsc_def
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:01:16.175257+00:00
-- url     : https://prove2.me/theorems/08ceb75d-0511-42ad-9a70-0b9dc7f4e18f
-- title:
--   Pf: vsc def
-- statement:
--   The Pf construction uses the vsc def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L39-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L39-L39

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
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
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.vsc_def (g : ℝ) : X.vsc g = piK X ^ (⌈g * (X.eO : ℝ)⌉) := by sorry
