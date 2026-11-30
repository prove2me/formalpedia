-- Prove2me | solution 1 for Nikodym.LowerBound.span_image_mk_eq_top_of_pow_idealOfVars_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:52:37.089135+00:00
-- url     : https://prove2.me/submissions/6dd8343e-dd33-4095-b911-0cba4161f09a

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Theorems.hex_a3.hex_fa.Thm_Nikodym_LowerBound_eq_top_of_sup_span_range_eq_top
import Theorems.hex_70.hex_32.Thm_Nikodym_LowerBound_exists_eq_add_sum_mul_of_pow_idealOfVars_le
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_26.hex_5a.Thm_Nikodym_LowerBound_mem_exponentsLE
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
set_option synthInstance.maxHeartbeats 80000
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) K)}
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) {s N : ℕ}
    {y : Fin s → MvPolynomial (Fin n) K} (hy : ∀ i, (y i).IsHomogeneous 1)
    (hN : idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y))
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom) :
    ∃ gens : Finset (MvPolynomial (Fin n) K), (∀ g ∈ gens, ∃ u < N, g.IsHomogeneous u) ∧
      Submodule.span (MvPolynomial (Fin s) K) (Ideal.Quotient.mk J '' gens) = ⊤ := by
  classical
  set gens : Finset (MvPolynomial (Fin n) K) :=
    ((exponentsLE n N).filter fun α ↦ α.degree < N).image fun α ↦ monomial α (1 : K) with hgens
  refine ⟨gens, fun g hg ↦ ?_, ?_⟩
  · rw [hgens, Finset.mem_image] at hg
    obtain ⟨α, hα, rfl⟩ := hg
    rw [Finset.mem_filter] at hα
    exact ⟨α.degree, hα.2, isHomogeneous_monomial _ rfl⟩
  set M := Submodule.span (MvPolynomial (Fin s) K) (Ideal.Quotient.mk J '' gens) with hM
  have hX : ∀ i, algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) (X i) =
      Ideal.Quotient.mk J (y i) := fun i ↦ by
    rw [halg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
  have hC : ∀ a : K, algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) (C a) =
      Ideal.Quotient.mk J (C a) := fun a ↦ by
    rw [halg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, ← Ideal.Quotient.mk_algebraMap,
      MvPolynomial.algebraMap_eq]
  -- every form lies in `M`
  have hform : ∀ t : ℕ, ∀ F : MvPolynomial (Fin n) K, F.IsHomogeneous t →
      Ideal.Quotient.mk J F ∈ M := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro F hF
      by_cases ht : t < N
      · -- `F` is a `K`-combination of monomials of degree `t < N`
        rw [F.as_sum, map_sum]
        refine Submodule.sum_mem _ fun d hd ↦ ?_
        have hdeg : d.degree = t := by
          rw [Finsupp.degree_eq_weight_one]
          exact hF (mem_support_iff.mp hd)
        have hmon : monomial d (1 : K) ∈ gens := by
          rw [hgens, Finset.mem_image]
          exact ⟨d, Finset.mem_filter.mpr ⟨mem_exponentsLE.mpr (by omega), by omega⟩, rfl⟩
        have hmem : Ideal.Quotient.mk J (monomial d (1 : K)) ∈ M :=
          Submodule.subset_span (Set.mem_image_of_mem _ hmon)
        have heq : Ideal.Quotient.mk J (monomial d (coeff d F)) =
            (C (coeff d F) : MvPolynomial (Fin s) K) •
              Ideal.Quotient.mk J (monomial d (1 : K)) := by
          rw [Algebra.smul_def, hC, ← map_mul, C_mul_monomial, mul_one]
        rw [heq]
        exact M.smul_mem _ hmem
      · replace ht := not_lt.mp ht
        obtain _ | t := t
        · -- `N = 0`, so `J = ⊤`
          have hN0 : N = 0 := Nat.eq_zero_of_le_zero ht
          subst hN0
          have hJtop : J = ⊤ :=
            eq_top_of_sup_span_range_eq_top hJh hy (top_le_iff.mp (by simpa using hN))
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hJtop ▸ Submodule.mem_top)]
          exact M.zero_mem
        · obtain ⟨G, H, hG, hH, hFGH⟩ :=
            exists_eq_add_sum_mul_of_pow_idealOfVars_le hJh hy hN ht hF
          rw [hFGH, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hG, zero_add, map_sum]
          refine Submodule.sum_mem _ fun i _ ↦ ?_
          rw [map_mul, ← hX, ← Algebra.smul_def]
          exact M.smul_mem _ (ih t (Nat.lt_succ_self t) (H i) (hH i))
  rw [eq_top_iff]
  rintro v -
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [← sum_homogeneousComponent f, map_sum]
  exact Submodule.sum_mem _ fun t _ ↦ hform t _ (homogeneousComponent_isHomogeneous t f)
end Nikodym.LowerBound
