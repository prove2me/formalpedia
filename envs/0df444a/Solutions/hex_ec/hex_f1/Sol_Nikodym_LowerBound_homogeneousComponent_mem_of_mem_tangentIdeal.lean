-- Prove2me | solution 1 for Nikodym.LowerBound.homogeneousComponent_mem_of_mem_tangentIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:07:19.329851+00:00
-- url     : https://prove2.me/submissions/93ca7ac0-fd72-4b1f-a44c-06ca640127b9

import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Theorems.hex_8f.hex_43.Thm_Nikodym_LowerBound_mul_mem_sup_pow_idealOfVars_of_isHomogeneous
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
variable {I}
namespace Nikodym.LowerBound
theorem _root_.solution {F : MvPolynomial (Fin d) K}
    (hF : F ∈ tangentIdeal I) (n : ℕ) :
    homogeneousComponent n F ∈ I ⊔ idealOfVars (Fin d) K ^ (n + 1) := by
  refine Submodule.span_induction
    (p := fun F _ ↦ ∀ n, homogeneousComponent n F ∈ I ⊔ idealOfVars (Fin d) K ^ (n + 1))
    ?_ ?_ ?_ ?_ hF n
  · rintro F ⟨m, hFm, hFmem⟩ n
    rw [homogeneousComponent_of_mem hFm]
    split_ifs with h
    · subst h
      exact hFmem
    · exact zero_mem _
  · intro n
    simp
  · intro F G _ _ hF hG n
    rw [map_add]
    exact add_mem (hF n) (hG n)
  · intro a F _ hF n
    rw [smul_eq_mul, ← sum_homogeneousComponent a, ← sum_homogeneousComponent F,
      Finset.sum_mul_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [homogeneousComponent_of_mem
      ((homogeneousComponent_isHomogeneous i a).mul (homogeneousComponent_isHomogeneous j F))]
    split_ifs with h
    · subst h
      exact mul_mem_sup_pow_idealOfVars_of_isHomogeneous (homogeneousComponent_isHomogeneous i a)
        (hF j)
    · exact zero_mem _
end Nikodym.LowerBound
