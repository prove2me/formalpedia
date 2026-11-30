-- Prove2me | Theorems.hex_03.hex_44.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_N_p
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nm_N_p
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:58:36.294706+00:00
-- url     : https://prove2.me/theorems/0344bb6f-a318-5f72-bf07-41782a6abfb1
-- title:
--   Pf: nm N p
-- statement:
--   The Pf construction uses the nm N p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NmNEqZero.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NmNEqZero.lean#L64-L65

import Definitions.hex_b6.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RationalLowerBounds
import Definitions.hex_d9.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NmNEqZero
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
open scoped Classical
variable {K : Type*} [Field K] {R : Subring K} {p : ℕ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nm_N_p (h : nm_Hyp R p) : nm_N R p (p : K) = (p : ℝ)⁻¹ := by sorry
