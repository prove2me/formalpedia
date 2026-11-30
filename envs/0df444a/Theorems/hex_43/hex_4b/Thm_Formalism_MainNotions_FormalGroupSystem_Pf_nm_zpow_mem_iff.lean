-- Prove2me | Theorems.hex_43.hex_4b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_zpow_mem_iff
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nm_zpow_mem_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:55:15.978052+00:00
-- url     : https://prove2.me/theorems/434b06ae-d406-5729-8528-bc30768f87fc
-- title:
--   Pf: nm zpow mem iff
-- statement:
--   The Pf construction uses the nm zpow mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RationalLowerBounds.lean#L30-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RationalLowerBounds.lean#L30-L44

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nm_zpow_mem_iff (h : nm_Hyp R p) (k : ℤ) : (p : K) ^ k ∈ R ↔ 0 ≤ k := by sorry
