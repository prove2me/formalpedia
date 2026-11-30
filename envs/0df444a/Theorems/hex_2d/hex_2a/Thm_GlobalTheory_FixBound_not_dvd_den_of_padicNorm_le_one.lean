-- Prove2me | Theorems.hex_2d.hex_2a.Thm_GlobalTheory_FixBound_not_dvd_den_of_padicNorm_le_one
-- name    : GlobalTheory.FixBound.not_dvd_den_of_padicNorm_le_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:07:23.000233+00:00
-- url     : https://prove2.me/theorems/2d2ad6ff-2b37-5742-b65c-d55dac329776
-- title:
--   Fix Bound: not dvd den of padic Norm le one
-- statement:
--   The Fix Bound construction uses the not dvd den of padic Norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatProductFormula.lean#L154-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatProductFormula.lean#L154-L167

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatProductFormula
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

theorem GlobalTheory.FixBound.not_dvd_den_of_padicNorm_le_one (q : ℚ) (hq : padicNorm p q ≤ 1) : ¬ p ∣ q.den := by sorry
