-- Prove2me | solution 1 for GlobalTheory.T.limits_of_shift_functionals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:24:24.412397+00:00
-- url     : https://prove2.me/submissions/ef779ac3-1194-45f9-9f0e-cf65786acad7

import Mathlib
import Definitions.hex_14.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitsOfShiftFunctionals
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_3a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitsOfShiftFunctionalsStatement
import Theorems.hex_c4.hex_91.Thm_GlobalTheory_FlagPoly_coefficients_converge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) [Nonempty ι] (j : ℕ) (a b : ℕ → ℝ), 1 ≤ j → j < N → (∀ F : Pol ι N, F.IsHomogeneous (dimFl ι N + 1) → ∃ L : ℝ, Filter.Tendsto (fun B => a B * (∑ τ, shF j τ F) + b B * (∑ τ, totF τ F)) Filter.atTop (nhds L)) → ∃ A b₀ : ℝ, Filter.Tendsto a Filter.atTop (nhds A) ∧ Filter.Tendsto b Filter.atTop (nhds b₀) := by
  first | exact @GlobalTheory.FlagPoly.coefficients_converge | exact GlobalTheory.FlagPoly.coefficients_converge | (intros; apply GlobalTheory.FlagPoly.coefficients_converge <;> assumption)
end _root_.GlobalTheory.T
