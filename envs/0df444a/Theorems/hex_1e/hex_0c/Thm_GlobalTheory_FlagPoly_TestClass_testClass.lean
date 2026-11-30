-- Prove2me | Theorems.hex_1e.hex_0c.Thm_GlobalTheory_FlagPoly_TestClass_testClass
-- name    : GlobalTheory.FlagPoly.TestClass.testClass
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:53:03.884656+00:00
-- url     : https://prove2.me/theorems/1e0cc539-727f-51ed-8763-2beff4ebc86b
-- title:
--   Test Class: test Class
-- statement:
--   The Test Class construction uses the test Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveClassDegreeComputations.lean#L66-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveClassDegreeComputations.lean#L66-L96

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_8b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalPowerSumStatement
import Definitions.hex_a8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveClassDegreeComputations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.TestClass
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagPoly.TestClass.testClass : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) [Nonempty ι] (j : ℕ), 1 ≤ j → j < N → let I : ℝ := ∑ τ : ι, degFl ι N (pLow j τ 1 * curveCl ι N j); (∑ σ : ι, shF j σ (∑ τ : ι, pSum τ 2 * curveCl ι N j)) = 2 * I ∧ (∀ σ : ι, totF σ (∑ τ : ι, pSum τ 2 * curveCl ι N j) = 0) ∧ degFl ι N (lamA ι N j ^ dimGr ι N j * fibPt ι N j) = -2 * I ∧ degFl ι N (-lamA ι N j * curveCl ι N j) = 2 * I ∧ (curveCl ι N j).IsHomogeneous (dimFl ι N - 1) := by sorry
