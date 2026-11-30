-- Prove2me | Theorems.hex_3a.hex_cb.Thm_GlobalTheory_LKRes_Model_Kres_ne_top
-- name    : GlobalTheory.LKRes.Model.Kres_ne_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:34:41.995135+00:00
-- url     : https://prove2.me/theorems/3acb0ced-197e-5050-85a5-fdfe9c262e26
-- title:
--   Model: Kres ne top
-- statement:
--   The Model construction uses the Kres ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MapInclKMemTwCentResOne.lean#L86-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MapInclKMemTwCentResOne.lean#L86-L99

import Mathlib
import Definitions.hex_5b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CycFieldA
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.Model
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))

theorem GlobalTheory.LKRes.Model.Kres_ne_top (r : ℕ) : Kres p K 1 r ≠ ⊤ := by sorry
