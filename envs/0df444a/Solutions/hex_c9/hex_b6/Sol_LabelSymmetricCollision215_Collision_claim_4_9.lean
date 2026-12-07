-- Prove2me | solution 1 for LabelSymmetricCollision215.Collision.claim_4_9
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T13:51:42.633959+00:00
-- url     : https://prove2.me/submissions/c26487cb-d3be-4364-9690-a1195650f388

import Definitions.hex_cb.hex_b7.Def_LabelSymmetricCollision215_Collision_Tensor

set_option autoImplicit false

namespace LabelSymmetricCollision215.Collision
attribute [local instance] Classical.propDecidable

theorem lsc49_mat_apply {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ ℂ) (v : H κ)
    (a : ι) : mat m v a = ∑ b, m a b * v b := by
  simp [mat, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

theorem lsc49_adj {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ ℂ) :
    (mat m).adjoint = mat m.conjTranspose := by
  unfold mat
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rfl

/-- The Gram entries of the deletion matrix. -/
theorem lsc49_gram (N s : ℕ) [NeZero N] (i y : InjectiveTuple N s) :
    ∑ z : Deleted N s,
      star (if ∀ j : {j : Fin s // j ≠ z.1}, z.2.val j = i.val j.val then (1 : ℂ) else 0) *
      (if ∀ j : {j : Fin s // j ≠ z.1}, z.2.val j = y.val j.val then (1 : ℂ) else 0) =
    (if (Finset.univ.filter (fun j => i.val j ≠ y.val j)).card = 1 then 1 else 0) +
      (if i = y then (s : ℂ) else 0) := by
  rw [Fintype.sum_sigma]
  have hinner : ∀ r : Fin s,
      (∑ z : {z : ({j : Fin s // j ≠ r} → ZMod N) // Function.Injective z},
        star (if ∀ j : {j : Fin s // j ≠ r}, z.val j = i.val j.val then (1 : ℂ) else 0) *
        (if ∀ j : {j : Fin s // j ≠ r}, z.val j = y.val j.val then (1 : ℂ) else 0)) =
      (if ∀ j : {j : Fin s // j ≠ r}, i.val j.val = y.val j.val then 1 else 0) := by
    intro r
    let z0 : {z : ({j : Fin s // j ≠ r} → ZMod N) // Function.Injective z} :=
      ⟨fun j => i.val j.val, fun a b h => Subtype.ext (i.2 h)⟩
    rw [Finset.sum_eq_single z0]
    · simp only [z0, implies_true, if_true, star_one, one_mul]
    · intro z _ hz
      rw [if_neg, star_zero, zero_mul]
      intro h
      exact hz (Subtype.ext (funext h))
    · simp
  simp only [hinner]
  set D := Finset.univ.filter (fun j => i.val j ≠ y.val j) with hD
  have hiff : ∀ r : Fin s, (∀ j : {j : Fin s // j ≠ r}, i.val j.val = y.val j.val) ↔ D ⊆ {r} := by
    intro r
    constructor
    · intro h j hj
      simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_contra hjr
      exact hj (h ⟨j, by simpa using hjr⟩)
    · intro h j
      by_contra hne
      have := h (show j.val ∈ D by simp [hD, hne])
      exact j.2 (by simpa using this)
  simp only [hiff]
  by_cases hiy : i = y
  · subst hiy
    have hD0 : D = ∅ := by simp [hD]
    simp [hD0]
  · rw [if_neg hiy, add_zero]
    have hne : D.Nonempty := by
      by_contra h0
      apply hiy
      apply Subtype.ext
      funext j
      by_contra hj
      exact h0 ⟨j, by simp [hD, hj]⟩
    by_cases h1 : D.card = 1
    · obtain ⟨r0, hr0⟩ := Finset.card_eq_one.1 h1
      rw [if_pos h1, hr0]
      simp only [Finset.singleton_subset_iff, Finset.mem_singleton]
      rw [Finset.sum_ite_eq]; simp
    · rw [if_neg h1]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg]
      intro hsub
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      have : 0 < D.card := Finset.card_pos.2 hne
      omega

end LabelSymmetricCollision215.Collision

open LabelSymmetricCollision215.Collision in
/-- Magniez–Zur, Claim 4.9, PDF 25 / printed 23. -/
theorem solution (N s : ℕ) [NeZero N] (hs : 1 ≤ s) :
    (deletion N s).toLinearMap.ker =
      ((deletion N s).adjoint.comp (deletion N s)).toLinearMap.ker ∧
    ((deletion N s).adjoint.comp (deletion N s)).toLinearMap.ker =
      (arrangement N s + (s : ℂ) • ContinuousLinearMap.id ℂ _).toLinearMap.ker := by
  refine ⟨(ContinuousLinearMap.ker_adjoint_comp_self _).symm, ?_⟩
  have hop : (deletion N s).adjoint.comp (deletion N s) =
      arrangement N s + (s : ℂ) • ContinuousLinearMap.id ℂ _ := by
    let Dm : Matrix (Deleted N s) (InjectiveTuple N s) ℂ := fun z y =>
      if ∀ j : {j : Fin s // j ≠ z.1}, z.2.val j = y.val j.val then 1 else 0
    have hdel : deletion N s = mat Dm := rfl
    let Am : Matrix (InjectiveTuple N s) (InjectiveTuple N s) ℂ := fun y z =>
      if (Finset.univ.filter (fun j => y.val j ≠ z.val j)).card = 1 then 1 else 0
    have harr : arrangement N s = mat Am := rfl
    rw [hdel, harr, lsc49_adj]
    ext1 v
    ext i
    rw [ContinuousLinearMap.comp_apply, lsc49_mat_apply]
    simp only [lsc49_mat_apply, Matrix.conjTranspose_apply]
    rw [ContinuousLinearMap.add_apply, PiLp.add_apply, lsc49_mat_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
      smul_eq_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : (s : ℂ) * v i = ∑ y, (if i = y then (s : ℂ) else 0) * v y := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← add_mul, ← lsc49_gram N s i y, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [hop]

#print axioms solution
