-- Prove2me | solution 1 for ABC.erdos_woods_fixed_a_finite
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T09:41:59.177483+00:00
-- url     : https://prove2.me/submissions/e6c542af-f08f-4751-b5e8-97478e21eec5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_07.hex_79.Thm_abc_conjecture_strong

open scoped BigOperators

namespace ABCErdosWoods

/-- Squarefree kernel as a product over the prime factors (ℕ-valued radical). -/
noncomputable def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem ew_fixed_a (a : ℕ) (ha : 1 ≤ a) :
    {d : ℕ | 1 ≤ d ∧ ∀ i : Fin 2, ∀ p : ℕ, Nat.Prime p →
      (p ∣ a + (i : ℕ) ↔ p ∣ a + d + (i : ℕ))}.Finite := by
  classical
  obtain ⟨K, hKpos, hK⟩ := abc_conjecture_strong (1 / 2 : ℝ) (by norm_num)
  set R : ℕ := rad (a * (a + 1)) with hRdef
  refine Set.Finite.subset (Set.finite_Iic (Nat.ceil (K * (R : ℝ) ^ ((3 : ℝ) / 2)))) ?_
  intro d hd
  obtain ⟨hd1, hcond⟩ := hd
  -- the two conditions, specialised to i = 0 and i = 1
  have h0 : ∀ p : ℕ, Nat.Prime p → (p ∣ a ↔ p ∣ a + d) := by
    intro p hp
    have := hcond ⟨0, by norm_num⟩ p hp
    simpa using this
  have h1 : ∀ p : ℕ, Nat.Prime p → (p ∣ a + 1 ↔ p ∣ a + d + 1) := by
    intro p hp
    have := hcond ⟨1, by norm_num⟩ p hp
    simpa using this
  have hpf0 : a.primeFactors = (a + d).primeFactors := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hpd, -⟩
      exact ⟨hp, (h0 p hp).1 hpd, by omega⟩
    · rintro ⟨hp, hpd, -⟩
      exact ⟨hp, (h0 p hp).2 hpd, by omega⟩
  have hpf1 : (a + 1).primeFactors = (a + d + 1).primeFactors := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hpd, -⟩
      exact ⟨hp, (h1 p hp).1 hpd, by omega⟩
    · rintro ⟨hp, hpd, -⟩
      exact ⟨hp, (h1 p hp).2 hpd, by omega⟩
  -- abc on the coprime triple (a+d, 1, a+d+1)
  have hxpos : 0 < a + d := by omega
  have habc := hK (a + d) 1 (a + d + 1) hxpos (by norm_num) (by omega)
    (Nat.coprime_one_right (a + d)) (Nat.coprime_one_left (a + d + 1))
    (Nat.coprime_self_add_right.2 (Nat.coprime_one_right (a + d))) rfl
  -- the radical of that triple only involves primes of a (a+1)
  have hsub : ((a + d) * 1 * (a + d + 1)).primeFactors ⊆ (a * (a + 1)).primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    obtain ⟨hpp, hpdvd, -⟩ := hp
    refine ⟨hpp, ?_, Nat.mul_ne_zero (by omega) (by omega)⟩
    have hxa : p ∣ a + d → p ∣ a := by
      intro h
      have hmem : p ∈ (a + d).primeFactors := Nat.mem_primeFactors.2 ⟨hpp, h, by omega⟩
      rw [← hpf0] at hmem
      exact (Nat.mem_primeFactors.1 hmem).2.1
    have hx1a : p ∣ a + d + 1 → p ∣ a + 1 := by
      intro h
      have hmem : p ∈ (a + d + 1).primeFactors := Nat.mem_primeFactors.2 ⟨hpp, h, by omega⟩
      rw [← hpf1] at hmem
      exact (Nat.mem_primeFactors.1 hmem).2.1
    rcases hpp.dvd_mul.mp hpdvd with h | h
    · rcases hpp.dvd_mul.mp h with h' | h'
      · exact dvd_mul_of_dvd_left (hxa h') _
      · have hp1 : p = 1 := Nat.dvd_one.mp h'
        have := hpp.two_le
        omega
    · exact dvd_mul_of_dvd_right (hx1a h) _
  have hprod : (∏ p ∈ ((a + d) * 1 * (a + d + 1)).primeFactors, (p : ℝ)) ≤ (R : ℝ) := by
    have h1' : (∏ p ∈ ((a + d) * 1 * (a + d + 1)).primeFactors, (p : ℝ)) ≤
        ∏ p ∈ (a * (a + 1)).primeFactors, (p : ℝ) := by
      refine Finset.prod_le_prod_of_subset_of_one_le (f := fun p : ℕ => (p : ℝ)) hsub ?_ ?_
      · intro p _
        positivity
      · intro p hp _
        have := (Nat.mem_primeFactors.mp hp).1.one_lt
        exact_mod_cast this.le
    have h2 : ((R : ℕ) : ℝ) = ∏ p ∈ (a * (a + 1)).primeFactors, (p : ℝ) := by
      rw [hRdef]
      unfold rad
      push_cast
      rfl
    rw [h2]
    exact h1'
  have hbound : (((a + d + 1 : ℕ)) : ℝ) < K * (R : ℝ) ^ ((3 : ℝ) / 2) := by
    have hpow : (∏ p ∈ ((a + d) * 1 * (a + d + 1)).primeFactors, (p : ℝ)) ^ (1 + 1 / 2 : ℝ) ≤
        (R : ℝ) ^ ((3 : ℝ) / 2) := by
      have h32 : (1 + 1 / 2 : ℝ) = 3 / 2 := by norm_num
      rw [h32]
      exact Real.rpow_le_rpow (by positivity) hprod (by norm_num)
    calc (((a + d + 1 : ℕ)) : ℝ)
        < K * (∏ p ∈ ((a + d) * 1 * (a + d + 1)).primeFactors, (p : ℝ)) ^ (1 + 1 / 2 : ℝ) := habc
      _ ≤ K * (R : ℝ) ^ ((3 : ℝ) / 2) := mul_le_mul_of_nonneg_left hpow hKpos.le
  have hbox : d ≤ Nat.ceil (K * (R : ℝ) ^ ((3 : ℝ) / 2)) := by
    have hcancel : (d : ℝ) ≤ (((a + d + 1 : ℕ)) : ℝ) := by
      have : d ≤ a + d + 1 := by omega
      exact_mod_cast this
    have hle : (d : ℝ) ≤ ((Nat.ceil (K * (R : ℝ) ^ ((3 : ℝ) / 2)) : ℕ) : ℝ) :=
      le_trans hcancel (le_trans hbound.le (Nat.le_ceil _))
    exact_mod_cast hle
  exact hbox

end ABCErdosWoods

open ABCErdosWoods

theorem solution (a : ℕ) (ha : 1 ≤ a) :
    {d : ℕ | 1 ≤ d ∧ ∀ i : Fin 2, ∀ p : ℕ, Nat.Prime p →
      (p ∣ a + (i : ℕ) ↔ p ∣ a + d + (i : ℕ))}.Finite := by
  exact ew_fixed_a a ha
