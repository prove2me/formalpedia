-- Prove2me | Theorems.hex_1e.hex_11.Thm_GlobalTheory_T_test_class_self_intersection
-- name    : GlobalTheory.T.test_class_self_intersection
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:50:43.951577+00:00
-- url     : https://prove2.me/theorems/1e11ea44-926b-5047-ba60-c6a5fa00ef34
-- title:
--   T: test class self intersection
-- statement:
--   The T construction uses the test class self intersection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TestClassSelfIntersectionStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TestClassSelfIntersectionStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestClassSelfIntersection
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_a0.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestClassSelfIntersectionStatement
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

theorem GlobalTheory.T.test_class_self_intersection : ∀ (D : D7) (Y : ShimX D.what₂.Tau), Propor Y → let Q : D.what₂.Tau → ℕ → Pol D.what₂.Tau Y.N := fun _ k => if k = 2 then curveCl D.what₂.Tau Y.N Y.j else 0; Cof Y Q ∧ comb Y Q = testF Y ∧ testI Y < 0 ∧ shAll Y (testF Y) = 2 * testI Y ∧ totAll Y (testF Y) = 0 ∧ ∀ p : ℕ, 2 ≤ p → restTerm Y p Q = 2 * testI Y * Y.vol * (Real.log p / ((p : ℝ) ^ 2 - 1)) := by sorry
