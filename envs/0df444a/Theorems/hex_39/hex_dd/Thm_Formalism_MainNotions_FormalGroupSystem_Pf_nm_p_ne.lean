-- Prove2me | Theorems.hex_39.hex_dd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_p_ne
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nm_p_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T09:59:57.566857+00:00
-- url     : https://prove2.me/theorems/39dd046b-b9c3-473a-a852-35c66fcefe5f
-- title:
--   Pf: nm p ne
-- statement:
--   The Pf construction uses the nm p ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RationalLowerBounds.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RationalLowerBounds.lean#L15-L19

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nm_p_ne (h : nm_Hyp R p) : (p : K) ≠ 0 := by sorry
