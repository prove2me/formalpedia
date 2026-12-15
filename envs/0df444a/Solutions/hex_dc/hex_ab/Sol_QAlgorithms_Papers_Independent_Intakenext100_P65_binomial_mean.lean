-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P65.binomial_mean
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:40:57.095241+00:00
-- url     : https://prove2.me/submissions/88a32a54-ea8c-43a5-9fc4-713a7a48695d

import Definitions.hex_df.hex_9b.Def_QAlgorithms_Papers_Independent_Intakenext100_P65

noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P65

open MeasureTheory Filter

open QAlgorithms.Papers.Independent.Frontier18.P14 (displacementEntry)

open QAlgorithms.Papers.Independent.Dependency50.P40 (outputFirstChoi)

open scoped ComplexConjugate Matrix Topology

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

lemma bm_tsum {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [T2Space α] (S M : ℕ) (G : ℕ → α) :
    Summable (fun n : ℕ => if n % (S + 1) = 0 ∧ n / (S + 1) ≤ M then G (n / (S + 1)) else 0) ∧
    ∑' n : ℕ, (if n % (S + 1) = 0 ∧ n / (S + 1) ≤ M then G (n / (S + 1)) else 0) =
      ∑ m ∈ Finset.range (M + 1), G m := by
  have hz : ∀ n ∉ (Finset.range (M + 1)).image (fun m => m * (S + 1)),
      (if n % (S + 1) = 0 ∧ n / (S + 1) ≤ M then G (n / (S + 1)) else 0) = 0 := by
    intro n hn
    split_ifs with h
    · exfalso
      apply hn
      rw [Finset.mem_image]
      exact ⟨n / (S + 1), Finset.mem_range.mpr (Nat.lt_succ_of_le h.2),
        Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.1)⟩
    · rfl
  refine ⟨summable_of_ne_finset_zero hz, ?_⟩
  rw [tsum_eq_sum hz, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro m hm
    have hm' : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp [Nat.mul_div_cancel _ (Nat.succ_pos S), hm']
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos S) hab

def bmAnti (M : ℕ) (mu : Fin 2) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ (mu.val * m) * ((Real.sqrt (Nat.choose M m) / Real.sqrt ((2 : ℝ) ^ M) : ℝ) : ℂ)

lemma bm_code (N S : ℕ) (mu : Fin 2) (n : ℕ) :
    binomialCodeCoordinates N S mu n =
      if n % (S + 1) = 0 ∧ n / (S + 1) ≤ N + 1 then bmAnti (N + 1) mu (n / (S + 1)) else 0 := by
  unfold binomialCodeCoordinates
  split_ifs <;> rfl

lemma bm_sq (M m : ℕ) : (Real.sqrt (Nat.choose M m) / Real.sqrt ((2 : ℝ) ^ M)) *
    (Real.sqrt (Nat.choose M m) / Real.sqrt ((2 : ℝ) ^ M)) = (Nat.choose M m : ℝ) / 2 ^ M := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]

lemma bm_normSq (M : ℕ) (mu : Fin 2) (m : ℕ) :
    Complex.normSq (bmAnti M mu m) = (Nat.choose M m : ℝ) / 2 ^ M := by
  unfold bmAnti
  rw [Complex.normSq_mul, map_pow, Complex.normSq_neg, map_one, one_pow, one_mul,
    Complex.normSq_ofReal, bm_sq]

lemma bm_sum_choose (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1 + 1), ((m : ℝ) * ((N + 1).choose m : ℝ)) = (N + 1 : ℝ) * 2 ^ N := by
  have h : ∑ m ∈ Finset.range (N + 1 + 1), (m * (N + 1).choose m) = (N + 1) * 2 ^ N := by
    rw [Finset.sum_range_succ']
    simp only [zero_mul, add_zero]
    rw [← Nat.sum_range_choose N, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_one_mul_choose_eq N j, mul_comm]
  exact_mod_cast h

theorem solution (N S : ℕ) :
    (∀ mu : Fin 2, fockDomain (binomialCodeCoordinates N S mu) ∧ fockNormSq (binomialCodeCoordinates N S mu) = 1 ∧
      fockMomentDomain (binomialCodeCoordinates N S mu) 1) ∧
    fockInner (binomialCodeCoordinates N S 0) (binomialCodeCoordinates N S 1) = 0 ∧
    codeMoment (binomialCodeCoordinates N S) 1 = ((N + 1 : ℕ) : ℝ) * (S + 1) / 2 := by
  have hns : ∀ (mu : Fin 2) (n : ℕ), Complex.normSq (binomialCodeCoordinates N S mu n) =
      if n % (S + 1) = 0 ∧ n / (S + 1) ≤ N + 1 then ((N + 1).choose (n / (S + 1)) : ℝ) / 2 ^ (N + 1) else 0 := by
    intro mu n
    rw [bm_code]
    split_ifs
    · exact bm_normSq _ _ _
    · simp
  have hmom : ∀ (mu : Fin 2) (n : ℕ), (n : ℝ) ^ 1 * Complex.normSq (binomialCodeCoordinates N S mu n) =
      if n % (S + 1) = 0 ∧ n / (S + 1) ≤ N + 1 then
        (fun m : ℕ => (m : ℝ) * (S + 1) * (((N + 1).choose m : ℝ) / 2 ^ (N + 1))) (n / (S + 1)) else 0 := by
    intro mu n
    rw [hns]
    split_ifs with h
    · have h1 : n / (S + 1) * (S + 1) = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.1)
      have h2 : ((n / (S + 1) : ℕ) : ℝ) * ((S : ℝ) + 1) = n := by exact_mod_cast h1
      simp only [pow_one]
      rw [h2]
    · simp
  have hsum1 : ∑ m ∈ Finset.range (N + 1 + 1), ((N + 1).choose m : ℝ) / 2 ^ (N + 1) = 1 := by
    rw [← Finset.sum_div]
    have : ∑ m ∈ Finset.range (N + 1 + 1), ((N + 1).choose m : ℝ) = 2 ^ (N + 1) := by
      exact_mod_cast Nat.sum_range_choose (N + 1)
    rw [this]
    field_simp
  have hnm : ∀ mu : Fin 2, numberMoment (binomialCodeCoordinates N S mu) 1 = ((N + 1 : ℕ) : ℝ) * (S + 1) / 2 := by
    intro mu
    unfold numberMoment
    simp_rw [hmom mu]
    refine Eq.trans (bm_tsum S (N + 1) (fun m : ℕ => (m : ℝ) * (S + 1) * (((N + 1).choose m : ℝ) / 2 ^ (N + 1)))).2 ?_
    have : ∀ m ∈ Finset.range (N + 1 + 1), (m : ℝ) * (S + 1) * (((N + 1).choose m : ℝ) / 2 ^ (N + 1)) =
        ((S : ℝ) + 1) / 2 ^ (N + 1) * ((m : ℝ) * ((N + 1).choose m : ℝ)) := by
      intro m _; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, bm_sum_choose]
    push_cast
    field_simp
    ring
  refine ⟨fun mu => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold fockDomain
    simp_rw [hns mu]
    exact (bm_tsum S (N + 1) (fun m : ℕ => ((N + 1).choose m : ℝ) / 2 ^ (N + 1))).1
  · unfold fockNormSq
    simp_rw [hns mu]
    exact Eq.trans (bm_tsum S (N + 1) (fun m : ℕ => ((N + 1).choose m : ℝ) / 2 ^ (N + 1))).2 hsum1
  · unfold fockMomentDomain
    simp_rw [hmom mu]
    exact (bm_tsum S (N + 1) (fun m : ℕ => (m : ℝ) * (S + 1) * (((N + 1).choose m : ℝ) / 2 ^ (N + 1)))).1
  · unfold fockInner
    have hin : ∀ n : ℕ, conj (binomialCodeCoordinates N S 0 n) * binomialCodeCoordinates N S 1 n =
        if n % (S + 1) = 0 ∧ n / (S + 1) ≤ N + 1 then
          (fun m : ℕ => (((-1 : ℤ) ^ m * ((N + 1).choose m : ℤ) : ℤ) : ℂ) / 2 ^ (N + 1)) (n / (S + 1)) else 0 := by
      intro n
      rw [bm_code, bm_code]
      split_ifs with h
      · unfold bmAnti
        simp only [Fin.val_zero, zero_mul, pow_zero, one_mul, Fin.val_one, Complex.conj_ofReal]
        rw [mul_left_comm, ← Complex.ofReal_mul, bm_sq]
        push_cast
        ring
      · simp
    simp_rw [hin]
    refine Eq.trans (bm_tsum S (N + 1) (fun m : ℕ => (((-1 : ℤ) ^ m * ((N + 1).choose m : ℤ) : ℤ) : ℂ) / 2 ^ (N + 1))).2 ?_
    rw [← Finset.sum_div, ← Int.cast_sum, Int.alternating_sum_range_choose]
    simp
  · unfold codeMoment
    rw [hnm 0, hnm 1]
    ring
