-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.degFl_hodge_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:39:10.566645+00:00
-- url     : https://prove2.me/submissions/f8e3bfd7-bf76-4f11-8ec6-61aac890007d

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
import Theorems.hex_37.hex_17.Thm_GlobalTheory_HodgeDegPos_apol_monomial_left
import Theorems.hex_2e.hex_d8.Thm_GlobalTheory_HodgeDegPos_dirD_X
import Theorems.hex_5e.hex_9d.Thm_GlobalTheory_HodgeDegPos_apol_pow
import Theorems.hex_e9.hex_cf.Thm_GlobalTheory_HodgeDegPos_iter_prod
import Theorems.hex_ec.hex_17.Thm_GlobalTheory_HodgeDegPos_deriv_prod_zero
import Theorems.hex_5b.hex_54.Thm_GlobalTheory_HodgeDegPos_degFl_eq_apol
import Theorems.hex_8d.hex_f8.Thm_GlobalTheory_HodgeDegPos_lamA_eq
import Theorems.hex_67.hex_84.Thm_GlobalTheory_HodgeDegPos_card_crossP
import Theorems.hex_bb.hex_e7.Thm_GlobalTheory_HodgeDegPos_prod_split
import Theorems.hex_4d.hex_d2.Thm_GlobalTheory_HodgeDegPos_coeff_sameP
import Theorems.hex_b2.hex_92.Thm_GlobalTheory_HodgeDegPos_dim_add
import Theorems.hex_3f.hex_eb.Thm_Formalism_DegreeFormula_PermutationPointDegree_prod_negX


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
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.HodgeDegPos
theorem _root_.solution (j : ℕ) (hj : j ≤ N) :
    facM (permExp (fun _ : ι => (1 : Equiv.Perm (Fin N)))) * degFl ι N (lamA ι N j ^ dimGr ι N j * fibPt ι N j) =
      ((dimGr ι N j).factorial : ℝ) * 2 ^ dimGr ι N j * facM (Finsupp.equivFunOnFinite.symm (fibExp ι N j)) := by
  have hfib : fibPt ι N j = monomial (Finsupp.equivFunOnFinite.symm (fibExp ι N j))
      ((-1 : ℝ) ^ (∑ x, fibExp ι N j x)) := by
    have := PermutationPointDegree.prod_negX (fibExp ι N j)
    rw [C_mul_monomial, mul_one] at this
    exact this
  have hD : ∀ p : ι × Fin N × Fin N, dirD (cf j) (rootP p) = C (cf j (p.1, p.2.1) - cf j (p.1, p.2.2)) := by
    intro p; rw [rootP, map_sub, dirD_X, dirD_X, map_sub]
  have hit := iter_prod (dirD (cf (ι := ι) (N := N) j)) (crossP ι N j) rootP (∏ p ∈ sameP ι N j, rootP p) (-2)
    (deriv_prod_zero _ _ _ fun p hp => by
      have h := (Finset.mem_filter.mp hp).2
      rw [Fin.lt_def] at h
      rw [hD]
      unfold cf
      by_cases h1 : (p.2.1 : ℕ) < j
      · rw [if_pos h1, if_pos (show (p.2.2 : ℕ) < j by omega)]; simp
      · rw [if_neg h1, if_neg (show ¬ (p.2.2 : ℕ) < j by omega)]; simp)
    (fun p hp => by
      have h := (Finset.mem_filter.mp hp).2
      rw [hD]
      unfold cf
      rw [if_pos h.1, if_neg (show ¬ (p.2.2 : ℕ) < j by omega), algebraMap_eq]
      norm_num)
  rw [card_crossP j hj] at hit
  rw [degFl_eq_apol, lamA_eq, apol_pow, prod_split j, hit, map_smul, hfib, apol_monomial_left,
    coeff_sameP j hj, dim_add j hj, smul_eq_mul, pow_add, neg_pow (2 : ℝ)]
  have e1 : ∀ n : ℕ, ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; simp
  linear_combination (((dimGr ι N j).factorial : ℝ) * 2 ^ dimGr ι N j *
    facM (Finsupp.equivFunOnFinite.symm (fibExp ι N j))) *
      (((-1 : ℝ) ^ (∑ x, fibExp ι N j x)) ^ 2 * e1 (dimGr ι N j) + e1 (∑ x, fibExp ι N j x))
end GlobalTheory.HodgeDegPos
