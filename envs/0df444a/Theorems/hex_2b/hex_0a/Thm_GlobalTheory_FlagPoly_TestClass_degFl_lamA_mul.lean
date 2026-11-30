-- Prove2me | Theorems.hex_2b.hex_0a.Thm_GlobalTheory_FlagPoly_TestClass_degFl_lamA_mul
-- name    : GlobalTheory.FlagPoly.TestClass.degFl_lamA_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:43:15.55552+00:00
-- url     : https://prove2.me/theorems/2b0a319f-acfc-55d2-b359-3fde9d592cb4
-- title:
--   Test Class: deg Fl lam A mul
-- statement:
--   The Test Class construction uses the deg Fl lam A mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveClassDegreeComputations.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveClassDegreeComputations.lean#L31-L39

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

theorem GlobalTheory.FlagPoly.TestClass.degFl_lamA_mul (j : ℕ) (Q : Pol ι N) :
    degFl ι N (lamA ι N j * Q) = -2 * ∑ τ : ι, degFl ι N (pLow j τ 1 * Q) := by sorry
