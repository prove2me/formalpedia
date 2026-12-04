-- Prove2me | solution 1 for QuadMatIneq.Stabilization.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:59:50.389332+00:00
-- url     : https://prove2.me/submissions/9e669568-2166-4ca7-91b7-328312abbdfc

import Mathlib
import Definitions.hex_76.hex_9f.Def_QuadMatIneq_Stabilization_QMI
import Theorems.hex_05.hex_a4.Thm_QuadMatIneq_Stabilization_lemma_4_1

open Matrix

namespace StrictSAux

variable {k : Type*} [Fintype k]

lemma quad_cont (A : Matrix k k ℝ) : Continuous fun x : k → ℝ => x ⬝ᵥ (A *ᵥ x) := by
  simp only [dotProduct, mulVec]
  fun_prop

lemma quad_smul (A : Matrix k k ℝ) (c : ℝ) (x : k → ℝ) :
    (c • x) ⬝ᵥ (A *ᵥ (c • x)) = c ^ 2 * (x ⬝ᵥ (A *ᵥ x)) := by
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

lemma quad_sub_smul (A B : Matrix k k ℝ) (α : ℝ) (x : k → ℝ) :
    x ⬝ᵥ ((A - α • B) *ᵥ x) = x ⬝ᵥ (A *ᵥ x) - α * (x ⬝ᵥ (B *ᵥ x)) := by
  simp [sub_mulVec, dotProduct_sub, smul_mulVec]

lemma self_pos {x : k → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  simpa using (dotProduct_star_self_pos_iff (v := x)).2 hx

lemma unit_scale {x : k → ℝ} (hx : x ≠ 0) :
    ∃ c : ℝ, (c • x) ⬝ᵥ (c • x) = 1 ∧ c ^ 2 * (x ⬝ᵥ x) = 1 := by
  have hp := self_pos hx
  have h2 : (Real.sqrt (x ⬝ᵥ x))⁻¹ ^ 2 * (x ⬝ᵥ x) = 1 := by
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  refine ⟨(Real.sqrt (x ⬝ᵥ x))⁻¹, ?_, h2⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  linear_combination h2

lemma isCompact_unit : IsCompact {x : k → ℝ | x ⬝ᵥ x = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (by simp only [dotProduct]; fun_prop) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hx' : x ⬝ᵥ x = 1 := hx
    have : x i * x i ≤ x ⬝ᵥ x :=
      Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma exists_eps (M : Matrix k k ℝ) (C : Set (k → ℝ)) (hC : IsClosed C)
    (hsc : ∀ x ∈ C, ∀ c : ℝ, c • x ∈ C)
    (h : ∀ x ∈ C, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)) :
    ∃ ε > 0, ∀ x ∈ C, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  have hK : IsCompact (C ∩ {x : k → ℝ | x ⬝ᵥ x = 1}) := isCompact_unit.inter_left hC
  rcases (C ∩ {x : k → ℝ | x ⬝ᵥ x = 1}).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · exfalso
      obtain ⟨c, hc, -⟩ := unit_scale hx0
      have : c • x ∈ C ∩ {x : k → ℝ | x ⬝ᵥ x = 1} := ⟨hsc x hx c, hc⟩
      rw [he] at this; exact this
  · obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne (quad_cont M).continuousOn
    have hx0ne : x0 ≠ 0 := by
      rintro rfl; have := hx0.2; simp at this
    refine ⟨x0 ⬝ᵥ (M *ᵥ x0), h x0 hx0.1 hx0ne, fun x hx => ?_⟩
    by_cases hxz : x = 0
    · simp [hxz]
    obtain ⟨c, hc1, hc2⟩ := unit_scale hxz
    have hm := isMinOn_iff.mp hmin (c • x) ⟨hsc x hx c, hc1⟩
    rw [quad_smul] at hm
    have hs := self_pos hxz
    have e : c ^ 2 * (x ⬝ᵥ (M *ᵥ x)) * (x ⬝ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
      linear_combination (x ⬝ᵥ (M *ᵥ x)) * hc2
    nlinarith [mul_le_mul_of_nonneg_right hm hs.le]

lemma herm_sub (M N : Matrix k k ℝ) (hM : M.IsHermitian) (hN : N.IsHermitian) (α : ℝ) :
    (M - α • N).IsHermitian := hM.sub (hN.smul (IsSelfAdjoint.all α))

end StrictSAux

open StrictSAux in
theorem solution {k : Type*} [Fintype k] [DecidableEq k]
    (M N : Matrix k k ℝ) (hM : M.IsHermitian) (hN : N.IsHermitian)
    (hpos : ∃ i, 0 < hN.eigenvalues i) :
    (∀ x : k → ℝ, x ≠ 0 → 0 ≤ x ⬝ᵥ (N *ᵥ x) → 0 < x ⬝ᵥ (M *ᵥ x)) ↔
      ∃ α : ℝ, 0 ≤ α ∧ (M - α • N).PosDef := by
  constructor
  · intro H
    obtain ⟨ε, hε, hεC⟩ := exists_eps M {x | 0 ≤ x ⬝ᵥ (N *ᵥ x)}
      (isClosed_le continuous_const (quad_cont N))
      (fun x hx c => by
        simp only [Set.mem_setOf_eq, quad_smul] at hx ⊢; exact mul_nonneg (sq_nonneg c) hx)
      (fun x hx hx0 => H x hx0 hx)
    have hM' : (M - ε • (1 : Matrix k k ℝ)).IsHermitian := herm_sub M 1 hM isHermitian_one ε
    obtain ⟨α, hα0, hα⟩ := (QuadMatIneq.Stabilization.lemma_4_1 _ N hM' hN hpos).mp
      (fun z hz => by rw [quad_sub_smul, one_mulVec]; linarith [hεC z hz])
    refine ⟨α, hα0, ?_⟩
    have e : M - α • N = (M - ε • (1 : Matrix k k ℝ) - α • N) + ε • (1 : Matrix k k ℝ) := by
      abel
    rw [e]
    exact PosDef.posSemidef_add hα (PosDef.one.smul hε)
  · rintro ⟨α, hα0, hα⟩ x hx hgx
    have := hα.dotProduct_mulVec_pos hx
    rw [star_trivial, quad_sub_smul] at this
    nlinarith [mul_nonneg hα0 hgx]
