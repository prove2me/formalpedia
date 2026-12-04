-- Prove2me | solution 1 for OrderedExperts.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T03:07:20.565282+00:00
-- url     : https://prove2.me/submissions/1b96270f-be6d-4533-a2fe-e0a4c1d73029

import Definitions.hex_19.hex_1f.Def_OrderedExperts_est
import Definitions.hex_13.hex_2f.Def_OrderedExperts_IsFloored
open Finset

open OrderedExperts

namespace OrderedExpertsAux

theorem aux (pj pa pb C1 C2 O Λ x M : ℝ) (hpj : 0 < pj) (hpa : 0 < pa) (hpb : 0 < pb)
    (hC1 : 0 < C1) (hC : C1 ≤ C2) (hO : pj ≤ O) (hΛ : 1 ≤ Λ) (hx : |x| ≤ M) :
    pj * |pa * pb / (C2 * O) / (2 * (1 / (4 * Λ) * (pa * pb / C1))) * x| ≤ 2 * Λ * M := by
  have hC2 : 0 < C2 := lt_of_lt_of_le hC1 hC
  have hO0 : 0 < O := lt_of_lt_of_le hpj hO
  have hΛ0 : 0 < Λ := by linarith
  have e : pa * pb / (C2 * O) / (2 * (1 / (4 * Λ) * (pa * pb / C1))) = 2 * Λ * (C1 / (C2 * O)) := by
    field_simp
    ring
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  have hr : pj * (C1 / (C2 * O)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one (by positivity), mul_comm C2 O]
    exact mul_le_mul hO hC hC1.le hO0.le
  have h0 : 0 ≤ pj * (C1 / (C2 * O)) := by positivity
  have h1 : pj * (C1 / (C2 * O)) * |x| ≤ 1 * M := mul_le_mul hr hx (abs_nonneg x) zero_le_one
  calc pj * (2 * Λ * (C1 / (C2 * O)) * |x|) = 2 * Λ * (pj * (C1 / (C2 * O)) * |x|) := by ring
    _ ≤ 2 * Λ * (1 * M) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = 2 * Λ * M := by ring

end OrderedExpertsAux

theorem solution (m : ℕ) (ξ : ℝ) (π : ℕ → ℝ) (hπ : IsFloored m ξ π) (g : ℕ → ℝ) (hg0 : g 0 = 0) :
    (∀ M : ℝ, (∀ a b : ℕ, a < b → b ≤ m → |g b - g a| ≤ M) →
      ∀ A ∈ Icc 1 m, ∀ B ∈ Icc 1 m, ∀ j ∈ Icc 1 m,
        π j * |est m ξ π g A B j| ≤ 3 * bigLambda m ξ * M) ∧
    ((∀ j ∈ Icc 1 m, 0 ≤ g j ∧ g j ≤ 1) →
      ∀ A ∈ Icc 1 m, ∀ B ∈ Icc 1 m, ∀ j ∈ Icc 1 m,
        π j * |est m ξ π g A B j| ≤ 3 * bigLambda m ξ) := by
  obtain ⟨hξ0, hξ1, hfl, hsum⟩ := hπ
  have part1 : ∀ M : ℝ, (∀ a b : ℕ, a < b → b ≤ m → |g b - g a| ≤ M) →
      ∀ A ∈ Icc 1 m, ∀ B ∈ Icc 1 m, ∀ j ∈ Icc 1 m,
        π j * |est m ξ π g A B j| ≤ 3 * bigLambda m ξ * M := by
    intro M hM A hA B hB j hj
    rw [mem_Icc] at hA hB hj
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast (le_trans hj.1 hj.2)
    have hπpos : ∀ r ∈ Icc 1 m, 0 < π r := fun r hr =>
      lt_of_lt_of_le (by positivity) (hfl r hr)
    have hΛ : 1 ≤ bigLambda m ξ := by
      unfold bigLambda
      have : 0 ≤ Real.log (m / ξ) := Real.log_nonneg (by rw [le_div_iff₀ hξ0]; linarith)
      linarith
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 A (by omega) hA.2)
    have hgA : |g A| ≤ M := by
      have := hM 0 A (by omega) hA.2
      rwa [hg0, sub_zero] at this
    have hπj := hπpos j (mem_Icc.mpr hj)
    have h1 : π j * |phi π j 0 A / π A * g A| ≤ M := by
      unfold phi
      by_cases hAj : A ≤ j
      · rw [if_pos ⟨rfl, hA.1, hAj⟩]
        have hπA := hπpos A (mem_Icc.mpr hA)
        have hcc : π j ≤ massCC π 1 j := by
          unfold massCC
          exact Finset.single_le_sum (f := π) (fun r hr => (hπpos r (mem_Icc.mpr
            ⟨(mem_Icc.mp hr).1, by have := (mem_Icc.mp hr).2; omega⟩)).le)
            (mem_Icc.mpr ⟨hj.1, le_rfl⟩)
        have hccpos : 0 < massCC π 1 j := lt_of_lt_of_le hπj hcc
        have e : π A / massCC π 1 j / π A * g A = g A / massCC π 1 j := by field_simp
        rw [e, abs_div, abs_of_pos hccpos]
        have e2 : π j * (|g A| / massCC π 1 j) = π j / massCC π 1 j * |g A| := by ring
        rw [e2]
        have hr : π j / massCC π 1 j ≤ 1 := (div_le_one hccpos).mpr hcc
        calc π j / massCC π 1 j * |g A| ≤ 1 * M := mul_le_mul hr hgA (abs_nonneg _) zero_le_one
          _ = M := one_mul M
      · rw [if_neg (by omega : ¬ ((0 : ℕ) = 0 ∧ 1 ≤ A ∧ A ≤ j)),
          if_neg (by omega : ¬ (1 ≤ (0 : ℕ) ∧ 0 < A ∧ A ≤ j)), zero_div, zero_mul, abs_zero,
          mul_zero]
        exact hM0
    have h2 : π j * |(if A ≠ B then
          phi π j (min A B) (max A B) / (2 * gamma m ξ π A B) * (g (max A B) - g (min A B))
        else 0)| ≤ 2 * bigLambda m ξ * M := by
      have hnn : 0 ≤ 2 * bigLambda m ξ * M := mul_nonneg (by linarith) hM0
      by_cases hAB : A = B
      · rw [if_neg (not_not.mpr hAB), abs_zero, mul_zero]
        exact hnn
      · rw [if_pos hAB]
        obtain ⟨a, ha⟩ : ∃ a, a = min A B := ⟨_, rfl⟩
        obtain ⟨b, hb⟩ : ∃ b, b = max A B := ⟨_, rfl⟩
        have hab : a < b := by omega
        have ha1 : 1 ≤ a := by omega
        have hbm : b ≤ m := by omega
        unfold gamma
        rw [← ha, ← hb]
        have hgd : |g b - g a| ≤ M := hM a b hab hbm
        unfold phi
        by_cases hbj : b ≤ j
        · rw [if_neg (by omega : ¬ (a = 0 ∧ 1 ≤ b ∧ b ≤ j)), if_pos ⟨ha1, hab, hbj⟩]
          have hπa := hπpos a (mem_Icc.mpr ⟨ha1, by omega⟩)
          have hπb := hπpos b (mem_Icc.mpr ⟨by omega, hbm⟩)
          have hC1 : 0 < massCC π a b := by
            unfold massCC
            exact lt_of_lt_of_le hπa (Finset.single_le_sum (f := π) (fun r hr => (hπpos r
              (mem_Icc.mpr ⟨by have := (mem_Icc.mp hr).1; omega,
                by have := (mem_Icc.mp hr).2; omega⟩)).le) (mem_Icc.mpr ⟨le_rfl, hab.le⟩))
          have hC : massCC π a b ≤ massCC π a j := by
            unfold massCC
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro r hr
              rw [mem_Icc] at hr ⊢
              omega
            · intro r hr _
              exact (hπpos r (mem_Icc.mpr ⟨by have := (mem_Icc.mp hr).1; omega,
                by have := (mem_Icc.mp hr).2; omega⟩)).le
          have hO : π j ≤ massOC π a j := by
            unfold massOC
            exact Finset.single_le_sum (f := π) (fun r hr => (hπpos r (mem_Icc.mpr
              ⟨by have := (mem_Ioc.mp hr).1; omega, by have := (mem_Ioc.mp hr).2; omega⟩)).le)
              (mem_Ioc.mpr ⟨by omega, le_rfl⟩)
          exact OrderedExpertsAux.aux _ _ _ _ _ _ _ _ _ hπj hπa hπb hC1 hC hO hΛ hgd
        · rw [if_neg (by omega : ¬ (a = 0 ∧ 1 ≤ b ∧ b ≤ j)),
            if_neg (by omega : ¬ (1 ≤ a ∧ a < b ∧ b ≤ j)), zero_div, zero_mul, abs_zero, mul_zero]
          exact hnn
    have h3 := abs_add_le (phi π j 0 A / π A * g A) (if A ≠ B then
          phi π j (min A B) (max A B) / (2 * gamma m ξ π A B) * (g (max A B) - g (min A B))
        else 0)
    unfold est
    nlinarith [mul_le_mul_of_nonneg_left h3 hπj.le, h1, h2, mul_nonneg (sub_nonneg.mpr hΛ) hM0]
  refine ⟨part1, ?_⟩
  intro hg A hA B hB j hj
  have h := part1 1 (fun a b hab hbm => by
    have hb := hg b (mem_Icc.mpr ⟨by omega, hbm⟩)
    rw [abs_le]
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, hg0]
      constructor <;> linarith [hb.1, hb.2]
    · have ha := hg a (mem_Icc.mpr ⟨h0, by omega⟩)
      constructor <;> linarith [hb.1, hb.2, ha.1, ha.2]) A hA B hB j hj
  rwa [mul_one] at h
