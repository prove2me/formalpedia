-- Prove2me | solution 1 for IDPDilation.theorem_20_encoding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:02:46.692215+00:00
-- url     : https://prove2.me/submissions/8ea1df5d-49df-40e8-8619-dc7b2146c564

import Mathlib



theorem solution {n r s t : ℕ} (Δ : ℕ) (a : Fin r → ℤ) (c : Fin n → Fin s → ℤ)
    (B : Fin n → Matrix (Fin r) (Fin t) ℤ) (D : Fin n → Matrix (Fin s) (Fin t) ℤ)
    (hB : ∀ i p k, |B i p k| ≤ Δ) (hD : ∀ i q k, |D i q k| ≤ Δ)
    (b0 : Fin r → ℤ) (b : Fin n → Fin s → ℤ)
    (A : Matrix (Fin r ⊕ (Fin n × Fin s)) (Fin n × Fin t) ℤ)
    (hA1 : ∀ p i k, A (Sum.inl p) (i, k) = B i p k)
    (hA2 : ∀ i q i' k, A (Sum.inr (i, q)) (i', k) = if i = i' then D i q k else 0)
    (C : Fin r ⊕ (Fin n × Fin s) → ℤ)
    (hC1 : ∀ p, C (Sum.inl p) = a p) (hC2 : ∀ i q, C (Sum.inr (i, q)) = c i q)
    (bb : Fin r ⊕ (Fin n × Fin s) → ℤ)
    (hb1 : ∀ p, bb (Sum.inl p) = b0 p) (hb2 : ∀ i q, bb (Sum.inr (i, q)) = b i q) :
    (∀ (x0 : ℤ) (x : Fin n → Fin t → ℤ),
      ((∀ p, a p * x0 + ∑ i, ∑ k, B i p k * x i k = b0 p) ∧
        (∀ i q, c i q * x0 + ∑ k, D i q k * x i k = b i q)) ↔
      (∀ row, C row * x0 + A.mulVec (fun ik => x ik.1 ik.2) row = bb row)) ∧
    (∀ row, ∑ col, |A row col| ≤ (t * n * Δ : ℕ)) ∧
    ((Finset.univ.filter (fun e : (Fin r ⊕ (Fin n × Fin s)) × (Fin n × Fin t) =>
        A e.1 e.2 ≠ 0)).card ≤ n * (r + s) * t) := by
  have hmv : ∀ (x : Fin n → Fin t → ℤ) row,
      A.mulVec (fun ik => x ik.1 ik.2) row = ∑ i, ∑ k, A row (i, k) * x i k := by
    intro x row
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
  refine ⟨?_, ?_, ?_⟩
  · intro x0 x
    constructor
    · rintro ⟨h1, h2⟩ row
      rcases row with p | ⟨i, q⟩
      · rw [hC1, hb1, hmv]; simp only [hA1]; exact h1 p
      · rw [hC2, hb2, hmv]; simp only [hA2]
        rw [Finset.sum_eq_single i]
        · simpa using h2 i q
        · intro j _ hj; simp [Ne.symm hj]
        · simp
    · intro h
      refine ⟨fun p => ?_, fun i q => ?_⟩
      · have := h (Sum.inl p); rw [hC1, hb1, hmv] at this; simpa only [hA1] using this
      · have := h (Sum.inr (i, q)); rw [hC2, hb2, hmv] at this
        simp only [hA2] at this
        rw [Finset.sum_eq_single i] at this
        · simpa using this
        · intro j _ hj; simp [Ne.symm hj]
        · simp
  · intro row
    rw [Fintype.sum_prod_type]
    push_cast
    rcases row with p | ⟨i, q⟩
    · simp only [hA1]
      calc (∑ i, ∑ k, |B i p k|) ≤ ∑ _i : Fin n, ∑ _k : Fin t, (Δ : ℤ) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hB i p k
        _ = (t * n * Δ : ℤ) := by simp; ring
    · simp only [hA2]
      rw [Finset.sum_eq_single i]
      · simp only [if_true]
        have hn : (1 : ℤ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by have := i.pos; omega)
        calc (∑ k, |D i q k|) ≤ ∑ _k : Fin t, (Δ : ℤ) := Finset.sum_le_sum fun k _ => hD i q k
          _ = t * Δ := by simp
          _ ≤ t * n * Δ := by
            have : (0:ℤ) ≤ t * Δ := by positivity
            nlinarith
      · intro j _ hj; simp [Ne.symm hj]
      · simp
  · classical
    let S1 : Finset ((Fin r ⊕ (Fin n × Fin s)) × (Fin n × Fin t)) :=
      (Finset.univ : Finset (Fin r × (Fin n × Fin t))).image (fun e => (Sum.inl e.1, e.2))
    let S2 : Finset ((Fin r ⊕ (Fin n × Fin s)) × (Fin n × Fin t)) :=
      (Finset.univ : Finset ((Fin n × Fin s) × Fin t)).image
        (fun e => (Sum.inr e.1, (e.1.1, e.2)))
    have hsub : (Finset.univ.filter (fun e : (Fin r ⊕ (Fin n × Fin s)) × (Fin n × Fin t) =>
        A e.1 e.2 ≠ 0)) ⊆ S1 ∪ S2 := by
      rintro ⟨row, i', k⟩ he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases row with p | ⟨i, q⟩
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨(p, (i', k)), Finset.mem_univ _, rfl⟩
      · apply Finset.mem_union_right
        rw [hA2] at he
        by_cases hii : i = i'
        · subst hii
          exact Finset.mem_image.mpr ⟨((i, q), k), Finset.mem_univ _, rfl⟩
        · simp [hii] at he
    calc _ ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
      _ ≤ S1.card + S2.card := Finset.card_union_le _ _
      _ ≤ r * (n * t) + n * s * t := by
          gcongr
          · exact Finset.card_image_le.trans (by simp)
          · exact Finset.card_image_le.trans (by simp)
      _ = n * (r + s) * t := by ring


