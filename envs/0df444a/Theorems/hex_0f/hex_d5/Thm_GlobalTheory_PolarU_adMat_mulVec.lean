-- Prove2me | Theorems.hex_0f.hex_d5.Thm_GlobalTheory_PolarU_adMat_mulVec
-- name    : GlobalTheory.PolarU.adMat_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:07:58.286369+00:00
-- url     : https://prove2.me/theorems/0fd545b8-6ee0-55c3-a7d4-180191e49745
-- title:
--   Polar U: ad Mat mul Vec
-- statement:
--   The Polar U construction uses the ad Mat mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousExptPY.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousExptPY.lean#L44-L52

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolarU
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Matrix
variable {p q : ℕ}

theorem GlobalTheory.PolarU.adMat_mulVec (Y V : Mat p q) : adMat Y *ᵥ vecM V = vecM (Y * V - V * Y) := by sorry
