-- Prove2me | solution 1 for MindUploadOpen.HeterogeneousStability.common_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T21:02:55.479652+00:00
-- url     : https://prove2.me/submissions/bbac87ea-f0c8-4cf1-b86b-3f33fda5befc

import Definitions.hex_93.hex_ec.Def_MOP_HeterogeneousStability

open MindUploadOpen.HeterogeneousStability
theorem solution
    (n : ℕ) (hn : 0 < n) (W : Matrix (Fin n) (Fin n) ℝ) (d u : State n)
    (hd : PositiveLeak d) (τ : ℝ) (hτ : 0 < τ) (x : State n)
    (hx : x ∈ rateBox d) :
    tauField W d u τ x = 0 ↔ rateField W d u x = 0 := by
  have key : ∀ y s : ℝ, 0 ≤ y → y ≤ 1 →
      (clipped (y + τ * (s - y)) = y ↔ clipped s = y) := by
    intro y s h0 h1
    have ht : (s < y ∧ τ * (s - y) < 0) ∨ (s = y ∧ τ * (s - y) = 0) ∨ (y < s ∧ 0 < τ * (s - y)) := by
      rcases lt_trichotomy s y with h | h | h
      · exact Or.inl ⟨h, mul_neg_of_pos_of_neg hτ (by linarith)⟩
      · exact Or.inr (Or.inl ⟨h, by rw [h]; ring⟩)
      · exact Or.inr (Or.inr ⟨h, mul_pos hτ (by linarith)⟩)
    generalize τ * (s - y) = t at ht
    unfold clipped
    rcases ht with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    constructor <;> intro h <;> simp only [max_def, min_def] at h ⊢ <;> split_ifs at h ⊢ <;> linarith
  have hsum : ∀ i, (∑ j, driftMatrix W d i j * x j) = (∑ j, W i j * x j) - d i * x i := by
    intro i
    simp [driftMatrix, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.diagonal_apply, ite_mul]
  rw [funext_iff, funext_iff]
  apply forall_congr'
  intro i
  have hxi := hx i
  simp only [tauField, rateField, Pi.zero_apply, div_eq_zero_iff, hτ.ne', or_false]
  rw [hsum i]
  have e1 : d i * x i + τ * ((∑ j, W i j * x j) - d i * x i + u i)
      = d i * x i + τ * (((∑ j, W i j * x j) + u i) - d i * x i) := by ring
  rw [e1]
  have := key (d i * x i) ((∑ j, W i j * x j) + u i) hxi.1 hxi.2
  constructor
  · intro h; have : -d i * x i + clipped ((∑ j, W i j * x j) + u i) = 0 := by
      have h' := this.1 (by linarith); linarith
    exact this
  · intro h; have h' := this.2 (by linarith); linarith
