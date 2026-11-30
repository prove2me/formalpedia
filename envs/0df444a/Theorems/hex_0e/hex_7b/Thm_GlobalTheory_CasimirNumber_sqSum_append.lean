-- Prove2me | Theorems.hex_0e.hex_7b.Thm_GlobalTheory_CasimirNumber_sqSum_append
-- name    : GlobalTheory.CasimirNumber.sqSum_append
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:50:00.091053+00:00
-- url     : https://prove2.me/theorems/0e7bbf33-3a28-4efe-a552-1ab2872eb4c8
-- title:
--   Casimir Number: sq Sum append
-- statement:
--   The Casimir Number construction uses the sq Sum append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CasimirNumberIdentityDualPair.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CasimirNumberIdentityDualPair.lean#L11-L13

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_78.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasimirNumberIdentityDualPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.CasimirNumber

theorem GlobalTheory.CasimirNumber.sqSum_append (l₁ l₂ : List ℚ) : sqSum (l₁ ++ l₂) = sqSum l₁ + sqSum l₂ := by sorry
