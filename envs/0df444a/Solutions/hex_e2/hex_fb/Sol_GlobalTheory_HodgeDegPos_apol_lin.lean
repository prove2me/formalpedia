-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.apol_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:12:01.941972+00:00
-- url     : https://prove2.me/submissions/8716ace1-ca56-4246-9b4b-c02ae441c0dd

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
import Theorems.hex_8a.hex_22.Thm_GlobalTheory_HodgeDegPos_facM_sub
import Theorems.hex_0f.hex_2c.Thm_GlobalTheory_HodgeDegPos_apol_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.HodgeDegPos
variable {S : Type} [Fintype S] [DecidableEq S]
namespace GlobalTheory.HodgeDegPos
theorem _root_.solution (c : S → ℝ) (P Q : MvPolynomial S ℝ) :
    apol ((∑ s, C (c s) * X s) * P) Q = apol P (∑ s, c s • pderiv s Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [apol_monomial, map_sum, Finset.sum_mul, coeff_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, pderiv_monomial, apol_monomial, mul_assoc, coeff_C_mul, coeff_X_mul', smul_eq_mul]
    by_cases h : u s = 0
    · simp [h]
    · rw [if_pos (by simpa using h), facM_sub u s h]; ring
  | add p q hp hq =>
    simp only [map_add, smul_add, Finset.sum_add_distrib, hp, hq]
end GlobalTheory.HodgeDegPos
