-- Prove2me | Theorems.hex_1c.hex_e7.Thm_GlobalTheory_T_rational_points_dense_in_wall
-- name    : GlobalTheory.T.rational_points_dense_in_wall
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:54:35.76661+00:00
-- url     : https://prove2.me/theorems/1ce72c53-f168-4de9-a08b-2495ac382149
-- title:
--   T: rational points dense in wall
-- statement:
--   The T construction uses the rational points dense in wall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalPointsDenseInWallStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalPointsDenseInWallStatement.lean#L8-L9

import Mathlib
import Definitions.hex_74.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsDenseInWall
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_b2.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsDenseInWallStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rational_points_dense_in_wall : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ) (τ₀ : ι), 1 ≤ j → j < N → wallSet (N := N) j τ₀ (1 / (4 * (N : ℝ))) ⊆ closure {u | u ∈ wallSet (N := N) j τ₀ (1 / (4 * (N : ℝ))) ∧ ∀ τ i, ∃ q : ℚ, u τ i = (q : ℝ)} := by sorry
