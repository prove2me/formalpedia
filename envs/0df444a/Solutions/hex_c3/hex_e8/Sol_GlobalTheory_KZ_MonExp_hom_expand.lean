-- Prove2me | solution 1 for GlobalTheory.KZ.MonExp.hom_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:11:01.927803+00:00
-- url     : https://prove2.me/submissions/1fb3a2ff-661b-404f-ab4d-837e45e0f083

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_8b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BinaryMonomialDegreeSubstExpansion
import Theorems.hex_3b.hex_9b.Thm_GlobalTheory_KZ_MonExp_ex_zero
import Theorems.hex_ee.hex_17.Thm_GlobalTheory_KZ_MonExp_ex_one
import Theorems.hex_71.hex_97.Thm_GlobalTheory_KZ_MonExp_C_mul_mon
import Theorems.hex_16.hex_e4.Thm_GlobalTheory_KZ_MonExp_coeff_sum_mon
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.MonExp
namespace GlobalTheory.KZ.MonExp
theorem _root_.solution (R : Type) [CommRing R] (w : ℕ) (p : MvPolynomial (Fin 2) R) (hp : p.IsHomogeneous w) :
    p = ∑ i : Fin (w + 1), MvPolynomial.C (MvPolynomial.coeff (ex w i) p) * mon R w i := by
  ext d
  by_cases hd : ∃ j : Fin (w + 1), ex w j = d
  · obtain ⟨j, rfl⟩ := hd
    rw [coeff_sum_mon]
  · have h0 : MvPolynomial.coeff d p = 0 := by
      apply hp.coeff_eq_zero
      intro hdeg
      apply hd
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
      refine ⟨⟨d 0, by omega⟩, ?_⟩
      ext k
      fin_cases k
      · simp [ex_zero]
      · simp [ex_one]; omega
    rw [h0, MvPolynomial.coeff_sum]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [C_mul_mon, MvPolynomial.coeff_monomial, if_neg]
    intro h; exact hd ⟨i, h⟩
end GlobalTheory.KZ.MonExp
