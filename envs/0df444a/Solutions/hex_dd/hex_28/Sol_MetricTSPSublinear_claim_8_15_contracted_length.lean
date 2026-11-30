-- Prove2me | solution 1 for MetricTSPSublinear.claim_8_15_contracted_length
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:58:45.788502+00:00
-- url     : https://prove2.me/submissions/6c6747c8-dd7d-4ba1-a803-c96378e74730

import Mathlib

theorem solution {κ : Type} [DecidableEq κ] (Cells Con Buf Hp : Finset κ) (w m : κ → ℝ)
    (M Q ℓ Bbound : ℝ) (Nhp : ℕ)
    (hw0 : ∀ P, 0 ≤ w P) (hm0 : ∀ P ∈ Cells, 0 ≤ m P) (hsum : ∑ P ∈ Cells, m P ≤ 2 * M)
    (hQ : 0 < Q) (hℓ : 0 < ℓ) (hlen : ∀ P ∈ Cells, w P ≤ ℓ)
    (hBuf : ∑ P ∈ Buf, w P ≤ Bbound) (hHp : Hp ⊆ Cells) (hHpc : Hp.card ≤ Nhp)
    (hCon : ∀ P ∈ Con, P ∈ Buf ∨ P ∈ Hp ∨ (P ∈ Cells ∧ Q * ℓ ≤ m P)) :
    ((Cells.filter (fun P => Q * ℓ ≤ m P)).card : ℝ) ≤ 2 * M / (Q * ℓ) ∧
    ∑ P ∈ Con, w P ≤ Bbound + Nhp * ℓ + 2 * M / Q := by
  set Hv := Cells.filter (fun P => Q * ℓ ≤ m P) with hHv
  have hQl : 0 < Q * ℓ := mul_pos hQ hℓ
  have hcnt : (Hv.card : ℝ) * (Q * ℓ) ≤ 2 * M := by
    calc (Hv.card : ℝ) * (Q * ℓ) = ∑ _P ∈ Hv, Q * ℓ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ Hv, m P := Finset.sum_le_sum fun P hP => (Finset.mem_filter.1 hP).2
      _ ≤ ∑ P ∈ Cells, m P := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun P hP _ => hm0 P hP)
      _ ≤ 2 * M := hsum
  have h1 : (Hv.card : ℝ) ≤ 2 * M / (Q * ℓ) := by rw [le_div_iff₀ hQl]; exact hcnt
  refine ⟨h1, ?_⟩
  have hunion : ∀ s t : Finset κ, ∑ P ∈ s ∪ t, w P ≤ ∑ P ∈ s, w P + ∑ P ∈ t, w P := by
    intro s t
    have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := w)
    have h0 : 0 ≤ ∑ P ∈ s ∩ t, w P := Finset.sum_nonneg fun P _ => hw0 P
    linarith
  have hsub : Con ⊆ Buf ∪ Hp ∪ Hv := by
    intro P hP
    rcases hCon P hP with h | h | ⟨h1, h2⟩
    · simp [h]
    · simp [h]
    · simp [hHv, h1, h2]
  have hlenS : ∀ s ⊆ Cells, ∑ P ∈ s, w P ≤ s.card * ℓ := by
    intro s hs
    calc ∑ P ∈ s, w P ≤ ∑ _P ∈ s, ℓ := Finset.sum_le_sum fun P hP => hlen P (hs hP)
      _ = s.card * ℓ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hHpS : ∑ P ∈ Hp, w P ≤ Nhp * ℓ :=
    (hlenS Hp hHp).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hHpc) hℓ.le)
  have hHvS : ∑ P ∈ Hv, w P ≤ 2 * M / Q := by
    refine (hlenS Hv (Finset.filter_subset _ _)).trans ?_
    calc (Hv.card : ℝ) * ℓ ≤ 2 * M / (Q * ℓ) * ℓ := mul_le_mul_of_nonneg_right h1 hℓ.le
      _ = 2 * M / Q := by field_simp
  calc ∑ P ∈ Con, w P ≤ ∑ P ∈ Buf ∪ Hp ∪ Hv, w P :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun P _ _ => hw0 P)
    _ ≤ ∑ P ∈ Buf ∪ Hp, w P + ∑ P ∈ Hv, w P := hunion _ _
    _ ≤ ∑ P ∈ Buf, w P + ∑ P ∈ Hp, w P + ∑ P ∈ Hv, w P := by linarith [hunion Buf Hp]
    _ ≤ Bbound + Nhp * ℓ + 2 * M / Q := by linarith
