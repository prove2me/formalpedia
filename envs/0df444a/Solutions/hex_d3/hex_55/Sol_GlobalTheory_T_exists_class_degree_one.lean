-- Prove2me | solution 1 for GlobalTheory.T.exists_class_degree_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:10:09.507802+00:00
-- url     : https://prove2.me/submissions/de6b4477-c3bc-4d06-80e0-da645daa8772

import Mathlib
import Definitions.hex_11.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassDegreeOne
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_c5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassDegreeOneStatement
import Theorems.hex_b0.hex_d9.Thm_GlobalTheory_FlagPoly_exists_dual_pLow_one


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
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j : ℕ) (τ : ι), 1 ≤ j → j < N → ∃ Q : Pol ι N, Q.IsHomogeneous (dimFl ι N - 1) ∧ degFl ι N (pLow j τ 1 * Q) = 1 := by
  first | exact @GlobalTheory.FlagPoly.exists_dual_pLow_one | exact GlobalTheory.FlagPoly.exists_dual_pLow_one | (intros; apply GlobalTheory.FlagPoly.exists_dual_pLow_one <;> assumption)
end _root_.GlobalTheory.T
