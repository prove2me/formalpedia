-- Prove2me | Theorems.hex_1c.hex_80.Thm_GlobalTheory_PolarU_continuous_matG
-- name    : GlobalTheory.PolarU.continuous_matG
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:07:57.948709+00:00
-- url     : https://prove2.me/theorems/1c80cd15-3577-557e-a03b-83209cabc325
-- title:
--   Polar U: continuous mat G
-- statement:
--   The Polar U construction uses the continuous mat G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousExptPY.lean#L117-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousExptPY.lean#L117-L119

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

theorem GlobalTheory.PolarU.continuous_matG (T : GrpData p q) : Continuous (matG T) := by sorry
