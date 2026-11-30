-- Prove2me | Theorems.hex_26.hex_d3.Thm_GlobalTheory_LKRes_Model_isTopologicalRing_KQ
-- name    : GlobalTheory.LKRes.Model.isTopologicalRing_KQ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:34:39.824199+00:00
-- url     : https://prove2.me/theorems/26d3c823-e926-5956-9df5-4f4afba822f6
-- title:
--   Model: is Topological Ring KQ
-- statement:
--   The Model construction uses the is Topological Ring KQ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MapInclKMemTwCentResOne.lean#L212-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MapInclKMemTwCentResOne.lean#L212-L217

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

theorem GlobalTheory.LKRes.Model.isTopologicalRing_KQ (hK : FiniteDimensional ℚ_[p] K) {r : ℕ} (hr : 0 < r) :
    IsTopologicalRing (KQ p K r) := by sorry
