-- Prove2me | Theorems.hex_45.hex_2a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_ppow
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_ppow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:26:38.116117+00:00
-- url     : https://prove2.me/theorems/452ab75d-dcbd-44bf-a2e4-4f7bf9b06d1b
-- title:
--   Pf: v Ge K ppow
-- statement:
--   The Pf construction uses the v Ge K ppow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L285-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L285-L287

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_ppow (hfr : IsFractionRing X.G.O X.G.Kf) (k : ℤ) : X.vGeK ((p : X.G.Kf) ^ k) (k : ℝ) := by sorry
