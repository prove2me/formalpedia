-- Prove2me | solution 1 for HilbertEmbedding.exists_linearIsometry_l2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:22:00.56107+00:00
-- url     : https://prove2.me/submissions/42d157f3-b6a4-409a-b110-919c0a4fbfe8

import Mathlib

set_option autoImplicit false

open Function

namespace HE_aux

/-- Extension by zero along an injection `ι → ℕ` is a linear isometry `ℓ²(ι) → ℓ²(ℕ)`. -/
noncomputable def extendIso {ι : Type} (e : ι → ℕ) (he : Injective e) :
    lp (fun _ : ι => ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2 := by
  classical
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hext_norm : ∀ x : lp (fun _ : ι => ℝ) 2,
      (fun n => ‖extend e (⇑x) 0 n‖ ^ (2 : ENNReal).toReal) =
        extend e (fun i => ‖x i‖ ^ (2 : ENNReal).toReal) 0 := by
    intro x; funext n
    by_cases h : ∃ i, e i = n
    · obtain ⟨i, rfl⟩ := h
      simp [he.extend_apply]
    · simp [extend_apply' _ _ _ h]
  have hmem : ∀ x : lp (fun _ : ι => ℝ) 2, Memℓp (extend e (⇑x) 0) 2 := by
    intro x
    rw [memℓp_gen_iff hp, hext_norm x]
    have hs : Summable (fun i => ‖x i‖ ^ (2 : ENNReal).toReal) :=
      (memℓp_gen_iff hp).1 (lp.memℓp x)
    exact (summable_extend_zero he).2 hs
  refine
    { toFun := fun x => ⟨extend e (⇑x) 0, hmem x⟩
      map_add' := ?_
      map_smul' := ?_
      norm_map' := ?_ }
  · intro x y
    ext n
    simp only [lp.coeFn_add, Pi.add_apply]
    show extend e (⇑(x + y)) 0 n = extend e (⇑x) 0 n + extend e (⇑y) 0 n
    by_cases h : ∃ i, e i = n
    · obtain ⟨i, rfl⟩ := h
      rw [he.extend_apply, he.extend_apply, he.extend_apply]; simp
    · rw [extend_apply' _ _ _ h, extend_apply' _ _ _ h, extend_apply' _ _ _ h]; simp
  · intro r x
    ext n
    show extend e (⇑(r • x)) 0 n = r • extend e (⇑x) 0 n
    by_cases h : ∃ i, e i = n
    · obtain ⟨i, rfl⟩ := h
      rw [he.extend_apply, he.extend_apply]; simp
    · rw [extend_apply' _ _ _ h, extend_apply' _ _ _ h]; simp
  · intro x
    have h1 := lp.norm_rpow_eq_tsum hp (⟨extend e (⇑x) 0, hmem x⟩ : lp (fun _ : ℕ => ℝ) 2)
    have h2 := lp.norm_rpow_eq_tsum hp x
    have h3 : (∑' n, ‖extend e (⇑x) 0 n‖ ^ (2 : ENNReal).toReal) =
        ∑' i, ‖x i‖ ^ (2 : ENNReal).toReal := by
      rw [hext_norm x]
      exact tsum_extend_zero he _
    have key : ‖(⟨extend e (⇑x) 0, hmem x⟩ : lp (fun _ : ℕ => ℝ) 2)‖ ^ (2 : ENNReal).toReal =
        ‖x‖ ^ (2 : ENNReal).toReal := by
      rw [h1, h2]; exact h3
    have h22 : (2 : ENNReal).toReal = 2 := by norm_num
    rw [h22, Real.rpow_two, Real.rpow_two] at key
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 key

end HE_aux

theorem solution (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] :
    Nonempty (E →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2) := by
  classical
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ E
  have hon := b.orthonormal
  -- distinct basis vectors are at distance `√2 ≥ 1`
  have hdist : ∀ i j : w, i ≠ j → 1 ≤ dist (i : E) (j : E) := by
    intro i j hij
    have hi : ‖b i‖ = 1 := hon.1 i
    have hj : ‖b j‖ = 1 := hon.1 j
    have hij0 : @inner ℝ _ _ (b i) (b j) = 0 := hon.2 hij
    have hsq : ‖b i - b j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq_real, hi, hj, hij0]; norm_num
    rw [hb] at hsq
    rw [dist_eq_norm]
    nlinarith [norm_nonneg ((i : E) - (j : E))]
  have hcount : Countable w := by
    refine Pairwise.countable_of_isOpen_disjoint (s := fun i : w => Metric.ball (i : E) (1/2))
      ?_ (fun _ => Metric.isOpen_ball) (fun i => ⟨i, Metric.mem_ball_self (by norm_num)⟩)
    intro i j hij
    exact Metric.ball_disjoint_ball (by have := hdist i j hij; linarith)
  obtain ⟨e, he⟩ := exists_injective_nat w
  exact ⟨(HE_aux.extendIso e he).comp b.repr.toLinearIsometry⟩
