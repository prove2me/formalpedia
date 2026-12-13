-- Prove2me | solution 1 for ThreePrimes.norm_S_sub_major_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:27:16.373437+00:00
-- url     : https://prove2.me/submissions/8a3b45a4-70f0-4d79-8a61-5f35bb761108

import Mathlib
import Definitions.hex_15.hex_b0.Def_TP_ThreePrimes_MajorArcs
import Theorems.hex_ee.hex_91.Thm_ThreePrimes_ram_of_isCoprime
import Theorems.hex_00.hex_47.Thm_ThreePrimes_sum_vonMangoldt_not_coprime_le
import Theorems.hex_2a.hex_49.Thm_ThreePrimes_norm_sum_res_sub_le

section
open Finset

namespace ElliottHalberstam

theorem eC_intCast (n : ℤ) : eC n = 1 := by
  rw [eC, ← Complex.exp_int_mul_two_pi_mul_I n]; congr 1; push_cast; ring

variable {ι : Type*}

variable [DecidableEq ι]

end ElliottHalberstam
end

section
open Finset Complex ArithmeticFunction

namespace ThreePrimes

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, ofReal_add]
  rw [← Complex.exp_add]
  ring_nf

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, Complex.norm_exp]
  simp

end ThreePrimes
end

section
open Finset Complex ArithmeticFunction ElliottHalberstam

namespace ThreePrimes

theorem e_eq_eC (x : ℝ) : e x = eC x := by
  simp only [e, eC]
  congr 1
  push_cast
  ring

end ThreePrimes
end

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius
open ThreePrimes
theorem solution {q : ℕ} (hq : 0 < q) {a : ℤ} (ha : IsCoprime a q) (N : ℕ) (β : ℝ)
    {E : ℝ} (hE : ∀ b ∈ (range q).filter (fun b ↦ Nat.Coprime b q), ∀ m ≤ N,
      |psiMod m q b - m / q.totient| ≤ E) :
    ‖S N (a / q + β) - (((μ q : ℤ) : ℂ) / q.totient) * T N β‖ ≤
      q.totient * (E * (1 + 2 * Real.pi * |β| * N)) + q * Real.log N := by
  set C := (range q).filter (fun b ↦ Nat.Coprime b q) with hC
  set I : ℕ → ℂ := fun b ↦ ∑ n ∈ (Ioc 0 N).filter (fun n ↦ n % q = b),
    (Λ n : ℂ) * e (n * β) with hI
  -- sort by residues
  have hres : ∀ n : ℕ, e (n * ((a : ℝ) / q)) = e ((a : ℝ) * (n % q : ℕ) / q) := by
    intro n
    have hn : (n : ℝ) = q * (n / q : ℕ) + (n % q : ℕ) := by
      have := Nat.div_add_mod n q
      exact_mod_cast this.symm
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    generalize n / q = k at hn ⊢
    have : (n : ℝ) * ((a : ℝ) / q) = ((a * (k : ℤ) : ℤ) : ℝ) + (a : ℝ) * (n % q : ℕ) / q := by
      rw [hn]; push_cast; field_simp
    rw [this, e_add]
    have hint : e ((a * (k : ℤ) : ℤ) : ℝ) = 1 := by
      rw [e_eq_eC]; exact eC_intCast _
    rw [hint, one_mul]
  have hS : S N (a / q + β) = ∑ b ∈ range q, e ((a : ℝ) * b / q) * I b := by
    rw [S]
    have hIcc : Icc 1 N = Ioc 0 N := by ext n; simp; omega
    rw [hIcc]
    have hmaps : ∀ n ∈ Ioc 0 N, n % q ∈ range q := fun n _ ↦ mem_range.2 (Nat.mod_lt n hq)
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [hI, mul_sum]
    refine sum_congr rfl fun n hn ↦ ?_
    have hnb : n % q = b := (mem_filter.1 hn).2
    rw [mul_add, e_add, hres, hnb]
    ring
  -- split the residues
  have hsplit : ∑ b ∈ range q, e ((a : ℝ) * b / q) * I b =
      ∑ b ∈ C, e ((a : ℝ) * b / q) * I b +
        ∑ b ∈ (range q).filter (fun b ↦ ¬ Nat.Coprime b q), e ((a : ℝ) * b / q) * I b :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hram : ∑ b ∈ C, e ((a : ℝ) * b / q) = ((μ q : ℤ) : ℂ) := by
    rw [← ram_of_isCoprime hq ha, ram]
  have hmain : ∑ b ∈ C, e ((a : ℝ) * b / q) * I b - (((μ q : ℤ) : ℂ) / q.totient) * T N β =
      ∑ b ∈ C, e ((a : ℝ) * b / q) * (I b - (1 / q.totient : ℂ) * T N β) := by
    rw [← hram, div_eq_mul_one_div, sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hS, hsplit]
  have hrearr : ∑ b ∈ C, e ((a : ℝ) * b / q) * I b +
      ∑ b ∈ (range q).filter (fun b ↦ ¬ Nat.Coprime b q), e ((a : ℝ) * b / q) * I b -
        (((μ q : ℤ) : ℂ) / q.totient) * T N β =
      (∑ b ∈ C, e ((a : ℝ) * b / q) * I b - (((μ q : ℤ) : ℂ) / q.totient) * T N β) +
        ∑ b ∈ (range q).filter (fun b ↦ ¬ Nat.Coprime b q), e ((a : ℝ) * b / q) * I b := by
    ring
  rw [hrearr, hmain]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- coprime residues
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b ∈ C, ‖e ((a : ℝ) * b / q) * (I b - (1 / q.totient : ℂ) * T N β)‖
        ≤ ∑ _b ∈ C, E * (1 + 2 * Real.pi * |β| * N) := by
          refine sum_le_sum fun b hb ↦ ?_
          rw [norm_mul, norm_e, one_mul]
          have hb' : b < q := mem_range.1 (mem_filter.1 hb).1
          have := norm_sum_res_sub_le q b N β (hE b hb)
          rwa [Nat.mod_eq_of_lt hb'] at this
      _ = q.totient * (E * (1 + 2 * Real.pi * |β| * N)) := by
          rw [sum_const, nsmul_eq_mul]
          congr 1
          rw [Nat.totient_eq_card_coprime, hC]
          congr 2
          ext b
          simp [Nat.coprime_comm]
  · -- the other residues
    have hcop : ∀ n, Nat.Coprime (n % q) q ↔ Nat.Coprime n q := by
      intro n
      rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b ∈ (range q).filter (fun b ↦ ¬ Nat.Coprime b q), ‖e ((a : ℝ) * b / q) * I b‖
        ≤ ∑ b ∈ (range q).filter (fun b ↦ ¬ Nat.Coprime b q),
            ∑ n ∈ ((Ioc 0 N).filter (fun n ↦ ¬ Nat.Coprime n q)).filter (fun n ↦ n % q = b),
              Λ n := by
          refine sum_le_sum fun b hb ↦ ?_
          have hb' := (mem_filter.1 hb).2
          rw [norm_mul, norm_e, one_mul, hI]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          rw [filter_filter]
          apply sum_congr
          · ext n
            simp only [mem_filter]
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨h1, ?_, h2⟩
              rw [← hcop, h2]; exact hb'
            · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
          · intro n _
            rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg vonMangoldt_nonneg]
      _ = ∑ n ∈ (Ioc 0 N).filter (fun n ↦ ¬ Nat.Coprime n q), Λ n := by
          apply sum_fiberwise_of_maps_to
          intro n hn
          simp only [mem_filter, mem_range] at hn ⊢
          exact ⟨Nat.mod_lt n hq, by rw [hcop]; exact hn.2⟩
      _ ≤ q * Real.log N := sum_vonMangoldt_not_coprime_le hq N
