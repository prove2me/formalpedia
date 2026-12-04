-- Prove2me | solution 1 for OrderedExperts.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T03:13:33.092483+00:00
-- url     : https://prove2.me/submissions/afb8f515-1a18-4781-a73d-1ff829aea9c6

import Definitions.hex_cf.hex_fe.Def_OrderedExperts_pathFlow
import Definitions.hex_d3.hex_7b.Def_OrderedExperts_massCC
open Finset

open OrderedExperts

theorem solution (m : ℕ) (π : ℕ → ℝ) (hπ : ∀ r ∈ Icc 1 m, 0 < π r) (j : ℕ) (hj : j ∈ Icc 1 m) :
    (∀ a ∈ Icc 1 j, pathFlow π j 0 a = π a / massCC π 1 j) ∧
    (∀ a b : ℕ, 1 ≤ a → a < b → b ≤ j →
      pathFlow π j a b = π a * π b / (massCC π a j * massOC π a j)) ∧
    (∀ a b : ℕ, ¬ (a < b ∧ b ≤ j) → pathFlow π j a b = 0) := by
  rw [mem_Icc] at hj
  have hOCpos : ∀ a, a < j → 0 < massOC π a j := by
    intro a ha
    unfold massOC
    exact lt_of_lt_of_le (hπ j (mem_Icc.mpr hj)) (Finset.single_le_sum (f := π)
      (fun r hr => (hπ r (mem_Icc.mpr ⟨by have := (mem_Ioc.mp hr).1; omega,
        by have := (mem_Ioc.mp hr).2; omega⟩)).le) (mem_Ioc.mpr ⟨ha, le_rfl⟩))
  have hOCrec : ∀ b, b < j → massOC π b j = π (b + 1) + massOC π (b + 1) j := by
    intro b hb
    unfold massOC
    have : Ioc b j = insert (b + 1) (Ioc (b + 1) j) := by
      ext r
      simp only [mem_Ioc, mem_insert]
      omega
    rw [this, sum_insert (by simp)]
  have hOCCC : ∀ b, massOC π b j = massCC π (b + 1) j := by
    intro b
    unfold massOC massCC
    congr 1
    ext r
    simp only [mem_Ioc, mem_Icc]
    omega
  have hOCCC0 : massOC π 0 j = massCC π 1 j := hOCCC 0
  have hreach : ∀ b, b + 1 ≤ j → reach π j (b + 1) =
      π (b + 1) * ∑ a ∈ range (b + 1), reach π j a / massOC π a j := by
    intro b hb
    have hu : reach π j (b + 1) =
        ∑ a : Fin (b + 1), reach π j a * (π (b + 1) / massOC π a j) := by
      rw [reach, if_pos hb]
    rw [hu, Fin.sum_univ_eq_sum_range (fun a => reach π j a * (π (b + 1) / massOC π a j)) (b + 1),
      Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  have hreach0 : reach π j 0 = 1 := by rw [reach]
  have hS : ∀ b, b < j → ∑ a ∈ range (b + 1), reach π j a / massOC π a j = 1 / massOC π b j := by
    intro b
    induction b with
    | zero => intro _; rw [sum_range_one, hreach0]
    | succ b ih =>
      intro hb
      rw [sum_range_succ, ih (by omega), hreach b (by omega), ih (by omega)]
      have h1 := hOCpos b (by omega)
      have h2 := hOCpos (b + 1) hb
      have h3 := hOCrec b (by omega)
      have h4 : 0 < π (b + 1) + massOC π (b + 1) j := h3 ▸ h1
      rw [h3]
      first
        | (field_simp; ring)
        | field_simp
  have hR : ∀ b, b + 1 ≤ j → reach π j (b + 1) = π (b + 1) / massCC π (b + 1) j := by
    intro b hb
    rw [hreach b hb, hS b (by omega), hOCCC b, mul_one_div]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rw [mem_Icc] at ha
    unfold pathFlow
    rw [if_pos ⟨by omega, ha.2⟩, hreach0, one_mul, hOCCC0]
  · intro a b ha hab hbj
    unfold pathFlow
    rw [if_pos ⟨hab, hbj⟩]
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [hR a' (by omega), div_mul_div_comm]
  · intro a b h
    unfold pathFlow
    rw [if_neg h]
