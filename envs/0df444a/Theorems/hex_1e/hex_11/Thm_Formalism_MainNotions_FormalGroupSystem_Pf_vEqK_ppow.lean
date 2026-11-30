-- Prove2me | Theorems.hex_1e.hex_11.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ppow
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.vEqK_ppow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:29:19.786111+00:00
-- url     : https://prove2.me/theorems/1e11063c-77ed-5b7c-a6b6-c09d05502049
-- title:
--   Pf: v Eq K ppow
-- statement:
--   The Pf construction uses the v Eq K ppow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L289-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L289-L293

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.vEqK_ppow (hfr : IsFractionRing X.G.O X.G.Kf) (he : 0 < X.eO) (k : ℤ) :
    X.vEqK ((p : X.G.Kf) ^ k) (k : ℝ) := by sorry
