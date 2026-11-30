-- Prove2me | Theorems.hex_1f.hex_03.Thm_GlobalTheory_FixBound_norm_algebraMap_rat
-- name    : GlobalTheory.FixBound.norm_algebraMap_rat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:07:22.93479+00:00
-- url     : https://prove2.me/theorems/1f0319b7-e3c7-526f-b643-22800de6a941
-- title:
--   Fix Bound: norm algebra Map rat
-- statement:
--   The Fix Bound construction uses the norm algebra Map rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatProductFormula.lean#L151-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatProductFormula.lean#L151-L152

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatProductFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.FixBound
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.FixBound.norm_algebraMap_rat (q : ℚ) : ‖algebraMap ℚ (PadicAlgCl p) q‖ = ‖(q : ℚ_[p])‖ := by sorry
