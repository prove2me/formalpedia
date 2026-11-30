-- Prove2me | solution 1 for PvsNP.AlternatingFeatureSeparation.card_zero_left_contractions_mul_card_patterns_le
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T18:42:30.973625+00:00
-- url     : https://prove2.me/submissions/9ea07bf9-2a18-42bb-8ab0-ddb24c52e352

import Mathlib

namespace PvsNPAlternatingFeatureSeparation

/-- At a tuple on which an alternating form is nonzero, the
single-coordinate replacement evaluations can be prescribed independently. -/
theorem update_evaluations_surjective
    {Scalar Index Vector : Type*} [Field Scalar] [Fintype Index] [DecidableEq Index]
    [AddCommGroup Vector] [Module Scalar Vector]
    (form : Vector [⋀^Index]→ₗ[Scalar] Scalar) (witness : Index → Vector)
    (nonzero : form witness ≠ 0) :
    Function.Surjective (fun v : Vector => fun i => form (Function.update witness i v)) := by
  intro requested
  refine ⟨∑ j, (requested j / form witness) • witness j, ?_⟩
  funext i
  change form (Function.update witness i (∑ j, (requested j / form witness) • witness j)) = _
  rw [form.map_update_sum]
  simp_rw [form.map_update_smul, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Function.update_eq_self]
    field_simp
  · intro j _ different
    rw [form.map_update_self witness different.symm, mul_zero]
  · simp

/-- A family of directions on which all coordinate replacements vanish
occupies at most one equal-sized fiber of the coordinate evaluation map. -/
theorem card_vanishing_directions_mul_card_patterns_le
    {Scalar Index Vector : Type*} [Field Scalar] [Fintype Scalar]
    [Fintype Index] [DecidableEq Index] [Fintype Vector]
    [AddCommGroup Vector] [Module Scalar Vector]
    (form : Vector [⋀^Index]→ₗ[Scalar] Scalar) (witness : Index → Vector)
    (nonzero : form witness ≠ 0) (vanishing : Finset Vector)
    (vanishes : ∀ v ∈ vanishing, ∀ i, form (Function.update witness i v) = 0) :
    vanishing.card * Fintype.card Scalar ^ Fintype.card Index ≤ Fintype.card Vector := by
  classical
  let evaluations : Vector →ₗ[Scalar] (Index → Scalar) :=
    LinearMap.pi (fun i => form.toMultilinearMap.toLinearMap witness i)
  have onto : Function.Surjective evaluations :=
    update_evaluations_surjective form witness nonzero
  choose realize realizes using onto
  have vanish (v : ↥vanishing) : evaluations v.val = 0 := by
    funext i
    exact vanishes v.val v.property i
  let place (pair : ↥vanishing × (Index → Scalar)) : Vector :=
    pair.1.val + realize pair.2
  have injective : Function.Injective place := by
    intro first second same
    obtain ⟨v, pattern⟩ := first
    obtain ⟨w, other⟩ := second
    change (v.val + realize pattern) = w.val + realize other at same
    have equalPatterns : pattern = other := by
      simpa only [map_add, vanish, realizes, zero_add] using congrArg evaluations same
    subst other
    have equalVectors : v = w := Subtype.ext (add_right_cancel same)
    rw [equalVectors]
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun] using
    Fintype.card_le_of_injective place injective

/-- The vectors with zero left contraction of a nonzero form have
proportion at most the reciprocal of the field size to the arity. -/
theorem card_zero_left_contractions_mul_card_patterns_le
    {Scalar Vector : Type*} [Field Scalar] [Fintype Scalar] [Fintype Vector]
    [AddCommGroup Vector] [Module Scalar Vector] {k : ℕ}
    (form : Vector [⋀^Fin (k + 1)]→ₗ[Scalar] Scalar) (witness : Fin (k + 1) → Vector)
    (nonzero : form witness ≠ 0) (vanishing : Finset Vector)
    (vanishes : ∀ v ∈ vanishing, form.curryLeft v = 0) :
    vanishing.card * Fintype.card Scalar ^ (k + 1) ≤ Fintype.card Vector := by
  rw [← Fintype.card_fin (k + 1)]
  apply card_vanishing_directions_mul_card_patterns_le form witness nonzero vanishing
  intro v member i
  have zeroAtFront (tuple : Fin (k + 1) → Vector) (atFront : tuple 0 = v) :
      form tuple = 0 := by
    have fused : Matrix.vecCons v (Fin.tail tuple) = tuple := by
      funext index
      refine Fin.cases ?_ ?_ index
      · simpa using atFront.symm
      · intro j
        simp [Fin.tail]
    simpa only [AlternatingMap.curryLeft_apply_apply, AlternatingMap.zero_apply, fused] using
      DFunLike.congr_fun (vanishes v member) (Fin.tail tuple)
  by_cases isFirst : i = 0
  · subst i
    exact zeroAtFront _ (Function.update_self ..)
  · have swapped := zeroAtFront (Function.update witness i v ∘ Equiv.swap 0 i) (by
      simp [Function.comp_apply])
    rw [form.map_swap _ (Ne.symm isFirst)] at swapped
    exact neg_eq_zero.mp swapped

end PvsNPAlternatingFeatureSeparation

theorem solution
    {Scalar Vector : Type*} [Field Scalar] [Fintype Scalar] [Fintype Vector]
    [AddCommGroup Vector] [Module Scalar Vector] {k : ℕ}
    (form : Vector [⋀^Fin (k + 1)]→ₗ[Scalar] Scalar) (witness : Fin (k + 1) → Vector)
    (nonzero : form witness ≠ 0) (vanishing : Finset Vector)
    (vanishes : ∀ v ∈ vanishing, form.curryLeft v = 0) :
    vanishing.card * Fintype.card Scalar ^ (k + 1) ≤ Fintype.card Vector := by
  exact PvsNPAlternatingFeatureSeparation.card_zero_left_contractions_mul_card_patterns_le
    form witness nonzero vanishing vanishes
