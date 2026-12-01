-- Prove2me | solution 1 for MultiStoreAssort.SMR.storeRevM_eq_revA1
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-30T19:53:51.763871+00:00
-- url     : https://prove2.me/submissions/948cc4d5-3389-45c7-9dec-54b52d081740

import Mathlib
import Definitions.hex_6e.hex_0f.Def_MultiStoreAssort_SMR_Model

open MultiStoreAssort MultiStoreAssort.SMR

/-- The union `S_2̂ = ⋃_{j ≠ i} S_j` of the other stores' assortments, minus `S i`,
is exactly the "outside" set `Sbar S \ S i` used in `pM` and `denomM` for store `i`. -/
lemma s2diff_sbar {m n : ℕ} (S : Fin m → Finset (Fin n)) (i : Fin m) :
    (Finset.univ.filter (fun j => j ≠ i)).sup S \ S i = Sbar S \ S i := by
  ext k
  simp only [Finset.mem_sdiff, Sbar]
  constructor
  · intro hk
    have hsub : (Finset.univ.filter (fun j => j ≠ i)).sup S ⊆ Finset.univ.sup S :=
      Finset.sup_mono (Finset.filter_subset (fun j => j ≠ i) Finset.univ)
    exact ⟨hsub hk.1, hk.2⟩
  · rintro ⟨hk, hni⟩
    obtain ⟨j, _, hjk⟩ : ∃ j ∈ Finset.univ, k ∈ S j := Finset.mem_sup.1 hk
    have hjne : j ≠ i := by
      intro hji
      rw [hji] at hjk
      exact hni hjk
    refine ⟨Finset.mem_sup.2 ⟨j, ⟨Finset.mem_filter.2 ⟨Finset.mem_univ j, hjne⟩, hjk⟩⟩, hni⟩

namespace P2MHole02_d0261db7
universe u_1
/- For each k, the SMR-style summand: `f k * ite(...) = ite` of the full product with the
   quotient attached to the product itself. -/
lemma hole_pointwise {α : Type u_1} [Fintype α] [DecidableEq α] (f v β : α → ℝ)
    (A B : Finset α) (D : ℝ) (k : α) :
    f k * (if k ∈ A then v k / D else if k ∈ B \ A then v k * β k / D else (0 : ℝ)) =
      (if k ∈ A then f k * v k / D else if k ∈ B \ A then f k * v k * β k / D else (0 : ℝ)) := by
  by_cases ha : k ∈ A
  · have hb : k ∉ B \ A := by
      rw [Finset.mem_sdiff]
      intro h
      exact h.2 ha
    simp [ha, hb]
    ring
  · by_cases hb : k ∈ B \ A
    · simp [ha, hb]
      ring
    · simp [ha, hb]

theorem solution {α : Type u_1} [inst : Fintype α] [inst_1 : DecidableEq α] (f v β : α → ℝ)
  (A B : Finset α) (D : ℝ) :
  (∑ k : α, f k * (if k ∈ A then v k / D else if k ∈ B \ A then v k * β k / D else (0 : ℝ))) =
    (∑ k ∈ A, f k * v k + ∑ k ∈ B \ A, f k * v k * β k) / D := by
  -- (1) Pointwise rewrite of the summand.
  have h1 :
      (∑ k : α, f k * (if k ∈ A then v k / D else if k ∈ B \ A then v k * β k / D else (0 : ℝ))) =
        ∑ k : α, (if k ∈ A then f k * v k / D else if k ∈ B \ A then f k * v k * β k / D else (0 : ℝ)) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact hole_pointwise f v β A B D k
  rw [h1]
  -- (2) Split the ite-sum over A and B \ A.
  have h2 :
      (∑ k : α, (if k ∈ A then f k * v k / D else if k ∈ B \ A then f k * v k * β k / D else (0 : ℝ))) =
        ∑ k ∈ A, f k * v k / D + ∑ k ∈ B \ A, f k * v k * β k / D := by
    set F : Finset α := Finset.univ.filter (fun k => ¬ k ∈ A)
    have uA : Finset.univ.filter (fun k : α => k ∈ A) = A := by
      ext k
      simp
    have uC : F.filter (fun k => k ∈ B \ A) = B \ A := by
      ext k
      have hF : k ∈ F ↔ k ∉ A := by
        unfold F
        simp [Finset.mem_filter]
      simp [hF, Finset.mem_filter, Finset.mem_sdiff]
    have s2 : (∑ k ∈ F, (if k ∈ B \ A then f k * v k * β k / D else (0 : ℝ))) =
        (∑ k ∈ F.filter (fun k => k ∈ B \ A), f k * v k * β k / D) +
        ∑ k ∈ F.filter (fun k => ¬ k ∈ B \ A), (0 : ℝ) := by
      rw [Finset.sum_ite]
    calc
      _ = ∑ k ∈ A, f k * v k / D + ∑ k ∈ Finset.univ.filter (fun k => ¬ k ∈ A), (if k ∈ B \ A then f k * v k * β k / D else (0 : ℝ)) := by
        rw [Finset.sum_ite]
        rw [uA]
      _ = ∑ k ∈ A, f k * v k / D + (∑ k ∈ F.filter (fun k => k ∈ B \ A), f k * v k * β k / D + ∑ k ∈ F.filter (fun k => ¬ k ∈ B \ A), (0 : ℝ)) := by
        rw [s2]
      _ = ∑ k ∈ A, f k * v k / D + (∑ k ∈ B \ A, f k * v k * β k / D + ∑ k ∈ F.filter (fun k => ¬ k ∈ B \ A), (0 : ℝ)) := by
        rw [uC]
      _ = ∑ k ∈ A, f k * v k / D + ∑ k ∈ B \ A, f k * v k * β k / D := by
        rw [show ∑ k ∈ F.filter (fun k => ¬ k ∈ B \ A), (0 : ℝ) = 0 by
          rw [Finset.sum_const (0 : ℝ), smul_zero]]
        rw [add_zero]
  -- (3) Pull each quotient out of its sum: ∑ (x / D) = (∑ x) * D⁻¹.
  have h3 : (∑ k ∈ A, f k * v k / D) = (∑ k ∈ A, f k * v k) * D⁻¹ := by
    have hp (k : α) (_ : k ∈ A) : f k * v k / D = (f k * v k) * D⁻¹ := by rw [div_eq_mul_inv]
    rw [Finset.sum_congr rfl hp]
    rw [Finset.sum_mul A (fun k => f k * v k) D⁻¹]
  have h4 : (∑ k ∈ B \ A, f k * v k * β k / D) = (∑ k ∈ B \ A, f k * v k * β k) * D⁻¹ := by
    have hp (k : α) (_ : k ∈ B \ A) : f k * v k * β k / D = (f k * v k * β k) * D⁻¹ := by rw [div_eq_mul_inv]
    rw [Finset.sum_congr rfl hp]
    rw [Finset.sum_mul (B \ A) (fun k => f k * v k * β k) D⁻¹]
  -- (4) Assemble: (s * D⁻¹ + t * D⁻¹) = (s + t) * D⁻¹ = (s + t) / D.
  have h5 : (∑ k ∈ A, f k * v k) * D⁻¹ + (∑ k ∈ B \ A, f k * v k * β k) * D⁻¹ =
      (∑ k ∈ A, f k * v k + ∑ k ∈ B \ A, f k * v k * β k) * D⁻¹ := by
    ring
  calc
    _ = ∑ k ∈ A, f k * v k / D + ∑ k ∈ B \ A, f k * v k * β k / D := by rw [h2]
    _ = (∑ k ∈ A, f k * v k) * D⁻¹ + (∑ k ∈ B \ A, f k * v k * β k) * D⁻¹ := by
      rw [h3, h4]
    _ = (∑ k ∈ A, f k * v k + ∑ k ∈ B \ A, f k * v k * β k) * D⁻¹ := by rw [h5]
    _ = (∑ k ∈ A, f k * v k + ∑ k ∈ B \ A, f k * v k * β k) / D := by rw [div_eq_mul_inv]
end P2MHole02_d0261db7

/-- The sum-split step: an MNL-like sum over the whole product space — full value `v k / D`
on `A`, `β k`-discounted value on `B \ A`, and `0` elsewhere — collapses to the (A.2)
fraction `(∑_{k∈A} f_k v_k + ∑_{k∈B\A} f_k v_k β_k) / D`, for arbitrary weights and any
denominator `D` (including `D = 0`, where both sides are `0`). -/
-- riskiest
lemma sum_split_over_A_and_diffB {α : Type*} [Fintype α] [DecidableEq α] (f v β : α → ℝ)
    (A B : Finset α) (D : ℝ) :
    ∑ k, f k * (if k ∈ A then v k / D else if k ∈ B \ A then v k * β k / D else 0) =
      (∑ k ∈ A, f k * v k + ∑ k ∈ B \ A, f k * v k * β k) / D := by
  (first | exact P2MHole02_d0261db7.solution f v β A B D | (apply P2MHole02_d0261db7.solution <;> assumption))

/-- Proof of Theorem 1, Online Supplement p. 1: store `i`'s SMR revenue under `S` is
`R(S_i, h)` of (A.2), where the other stores offer `S_2̂ = ⋃_{j ≠ i} S_j` and
`exp(−h^k) = exp(−c_i^k(S))`. -/
theorem solution {m n : ℕ} (r v : Fin n → ℝ) (c : Fin m → Fin m → Fin n → ℝ)
    (S : Fin m → Finset (Fin n)) (i : Fin m) :
    storeRevM r v c S i =
      revA1 r v ((Finset.univ.filter (fun j => j ≠ i)).sup S) (discFactor c S i) (S i) := by
  set S2 := (Finset.univ.filter (fun j => j ≠ i)).sup S with hS2
  have hdiff : S2 \ S i = Sbar S \ S i := s2diff_sbar S i
  calc
    storeRevM r v c S i
        = ∑ k, r k * pM v c S i k := rfl
    _ = ∑ k, r k * (if k ∈ S i then v k / denomM v c S i
              else if k ∈ Sbar S \ S i then v k * discFactor c S i k / denomM v c S i else 0) := by
      simp [pM]
    _ = (∑ k ∈ S i, r k * v k + ∑ k ∈ Sbar S \ S i, r k * v k * discFactor c S i k) /
        denomM v c S i :=
      sum_split_over_A_and_diffB (α := Fin n) r v (discFactor c S i) (S i) (Sbar S) (denomM v c S i)
    _ = (∑ k ∈ S i, r k * v k + ∑ k ∈ S2 \ S i, r k * v k * discFactor c S i k) /
        (1 + ∑ k ∈ S i, v k + ∑ k ∈ S2 \ S i, v k * discFactor c S i k) := by
      rw [denomM, hdiff.symm]
    _ = revA1 r v S2 (discFactor c S i) (S i) := by
      rw [revA1]
