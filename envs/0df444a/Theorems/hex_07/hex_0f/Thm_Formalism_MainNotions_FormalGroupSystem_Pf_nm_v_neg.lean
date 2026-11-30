-- Prove2me | Theorems.hex_07.hex_0f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_v_neg
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nm_v_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:26:55.577129+00:00
-- url     : https://prove2.me/theorems/070fdc26-98dd-5116-9776-578a9a42a848
-- title:
--   Pf: nm v neg
-- statement:
--   The Pf construction uses the nm v neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RationalLowerBounds.lean#L181-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RationalLowerBounds.lean#L181-L198

import Definitions.hex_93.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PrimeCastNeZero
import Definitions.hex_b6.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RationalLowerBounds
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
variable {K : Type*} [Field K] {R : Subring K} {p : ℕ}
variable (R p)
variable {R p}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nm_v_neg (h : nm_Hyp R p) {x : K} (hxR : x ∉ R) : nm_v R p x < 0 := by sorry
