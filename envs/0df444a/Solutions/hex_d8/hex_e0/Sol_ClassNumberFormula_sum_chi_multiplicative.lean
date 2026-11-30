-- Prove2me | solution 1 for ClassNumberFormula.sum_chi_multiplicative
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T19:19:20.562509+00:00
-- url     : https://prove2.me/submissions/c84f27bc-668c-4509-bbd8-863423d707e9

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

open NumberField Finset

theorem solution {N : ℕ} (χ : DirichletCharacter ℂ N)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : Nat.Coprime m n) :
    (∑ d ∈ (m * n).divisors, χ d) =
      (∑ d ∈ m.divisors, χ d) * (∑ d ∈ n.divisors, χ d) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hm hn⟩
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_product, Nat.mem_divisors] at hp1 hp2
    have hcop12 : Nat.Coprime p1.1 p2.2 := (hmn.coprime_dvd_left hp1.1.1).coprime_dvd_right hp2.2.1
    have hcop21 : Nat.Coprime p2.1 p1.2 := (hmn.coprime_dvd_left hp2.1.1).coprime_dvd_right hp1.2.1
    have hd12 : p1.1 ∣ p2.1 := hcop12.dvd_of_dvd_mul_right ⟨p1.2, by linarith [heq]⟩
    have hd21 : p2.1 ∣ p1.1 := hcop21.dvd_of_dvd_mul_right ⟨p2.2, by linarith [heq]⟩
    have ha : p1.1 = p2.1 := Nat.dvd_antisymm hd12 hd21
    have ha_ne : p1.1 ≠ 0 := ne_zero_of_dvd_ne_zero hm hp1.1.1
    have heq' : p1.1 * p1.2 = p1.1 * p2.2 := by
      calc p1.1 * p1.2 = p2.1 * p2.2 := heq
        _ = p1.1 * p2.2 := by rw [ha]
    have hb : p1.2 = p2.2 := mul_left_cancel₀ ha_ne heq'
    exact Prod.ext ha hb
  · intro d hd
    rw [Nat.mem_divisors] at hd
    refine ⟨(Nat.gcd d m, Nat.gcd d n), ?_, ?_⟩
    · simp only [Finset.mem_product, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right d m, hm⟩, ⟨Nat.gcd_dvd_right d n, hn⟩⟩
    · let a : ℕ := Nat.gcd d m
      let b : ℕ := Nat.gcd d n
      change a * b = d
      have hcop_gcd : Nat.Coprime a b :=
        (hmn.coprime_dvd_left (Nat.gcd_dvd_right d m)).coprime_dvd_right (Nat.gcd_dvd_right d n)
      have hdvd_lhs : a * b ∣ d :=
        hcop_gcd.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d m) (Nat.gcd_dvd_left d n)
      have ha_ne : a ≠ 0 := ne_zero_of_dvd_ne_zero hm (Nat.gcd_dvd_right d m)
      have hdvd_an : d ∣ a * n := by
        dsimp [a]
        rw [← Nat.gcd_mul_right]
        exact Nat.dvd_gcd (dvd_mul_right d n) hd.1
      obtain ⟨q, hq⟩ := Nat.gcd_dvd_left d m
      change d = a * q at hq
      have hqn : q ∣ n := by
        obtain ⟨k, hk⟩ := hdvd_an
        refine ⟨k, mul_left_cancel₀ ha_ne ?_⟩
        calc a * n = d * k := hk
          _ = (a * q) * k := by rw [hq]
          _ = a * (q * k) := by ring
      have hqd : q ∣ d := ⟨a, by rw [hq, mul_comm]⟩
      have hqg : q ∣ b := Nat.dvd_gcd hqd hqn
      have hdvd_rhs : d ∣ a * b := by
        rw [hq]
        exact mul_dvd_mul_left a hqg
      exact Nat.dvd_antisymm hdvd_lhs hdvd_rhs
  · intro p _
    simp [Nat.cast_mul, map_mul]
