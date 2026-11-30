-- Prove2me | solution 1 for GlobalTheory.FlagPoly.degFl_monomial_staircase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:44:39.807879+00:00
-- url     : https://prove2.me/submissions/3f6588c6-8779-45ba-be37-f526278ae501

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_11.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassDegreeOne
import Theorems.hex_91.hex_f5.Thm_Formalism_DegreeFormula_PermutationPointDegree_permExp_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly
namespace GlobalTheory.FlagPoly
theorem _root_.solution (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) :
    degFl ι N (monomial (permExp (fun _ : ι => (1 : Equiv.Perm (Fin N)))) (1 : ℝ)) =
      (-1) ^ dimFl ι N := by
  unfold degFl
  rw [Finset.sum_eq_single (fun _ => 1)]
  · rw [coeff_monomial, if_pos rfl]
    simp
  · intro σ _ hσ
    rw [coeff_monomial, if_neg]
    · simp
    · intro h; exact hσ (PermutationPointDegree.permExp_inj _ _ h).symm
  · simp
end GlobalTheory.FlagPoly
