-- Prove2me | solution 1 for FactorialHypergraph.sum_vonMangoldt_nonprime_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:57:44.041119+00:00
-- url     : https://prove2.me/submissions/7f3c3610-c8b6-4778-8c14-13de0ee7ea76

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Theorems.hex_c5.hex_17.Thm_FactorialHypergraph_sum_inv_pow_Icc_le
import Theorems.hex_67.hex_77.Thm_FactorialHypergraph_mem_primesLE
import Theorems.hex_6d.hex_63.Thm_FactorialHypergraph_sum_log_div_mul_pred_bounded


set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
          ArithmeticFunction.vonMangoldt n / n ≤ C := by
  classical
  obtain ⟨C₂, hC₂0, hC₂⟩ := sum_log_div_mul_pred_bounded
  refine ⟨C₂, hC₂0, fun N => ?_⟩
  -- restrict to the prime powers
  set T := (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n) with hT
  have hzero : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
      ArithmeticFunction.vonMangoldt n / n
      = ∑ n ∈ T, ArithmeticFunction.vonMangoldt n / n := by
    rw [hT, show (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n)
        = ((Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n)).filter (fun n => IsPrimePow n) by
      rw [Finset.filter_filter]]
    refine (Finset.sum_filter_of_ne ?_).symm
    intro n _ hne
    by_contra hpp
    rw [ArithmeticFunction.vonMangoldt_apply, if_neg hpp] at hne
    simp at hne
  rw [hzero]
  -- the injection `n ↦ (minFac n, v_{minFac n}(n))`
  set g : ℕ → ℕ × ℕ := fun n => (n.minFac, n.factorization n.minFac) with hg
  have hpow : ∀ n ∈ T, n.minFac ^ (n.factorization n.minFac) = n := by
    intro n hn
    simp only [hT, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨-, -, hpp⟩ := hn
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hp' : Nat.Prime p := hp.nat_prime
    rw [Nat.pow_minFac (by omega : k ≠ 0), Nat.Prime.minFac_eq hp',
      Nat.Prime.factorization_pow hp']
    simp
  have hinj : Set.InjOn g ↑T := by
    intro x hx y hy hxy
    have hx' := hpow x (by simpa using hx)
    have hy' := hpow y (by simpa using hy)
    simp only [hg, Prod.mk.injEq] at hxy
    calc x = x.minFac ^ (x.factorization x.minFac) := hx'.symm
      _ = y.minFac ^ (y.factorization y.minFac) := by rw [hxy.2, hxy.1]
      _ = y := hy'
  have hmapsto : T.image g ⊆ (primesLE N) ×ˢ (Finset.Icc 2 N) := by
    intro q hq
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
    have hn' := hn
    simp only [hT, Finset.mem_filter, Finset.mem_Icc] at hn'
    obtain ⟨⟨hn1, hnN⟩, hnp, hpp⟩ := hn'
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hp' : Nat.Prime p := hp.nat_prime
    have hmf : (p ^ k).minFac = p := by
      rw [Nat.pow_minFac (by omega : k ≠ 0), Nat.Prime.minFac_eq hp']
    have hfac : (p ^ k).factorization p = k := by
      rw [Nat.Prime.factorization_pow hp']; simp
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · have hk1 : k = 1 := by omega
        subst hk1
        rw [pow_one] at hnp
        exact absurd hp' hnp
      · exact h
    have hpn : p ≤ p ^ k :=
      le_trans (le_of_eq (pow_one p).symm) (Nat.pow_le_pow_right hp'.pos (by omega))
    have hkn : k ≤ p ^ k :=
      le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp'.two_le k)
    simp only [hg, Finset.mem_product, Finset.mem_Icc, hmf, hfac]
    exact ⟨mem_primesLE.mpr ⟨le_trans hpn hnN, hp'⟩, ⟨hk2, le_trans hkn hnN⟩⟩
  -- rewrite the sum as a sum over pairs `(p, k)`
  have hterm : ∀ n ∈ T, ArithmeticFunction.vonMangoldt n / n
      = Real.log ((g n).1) / (((g n).1 : ℝ) ^ ((g n).2)) := by
    intro n hn
    have hn' := hn
    simp only [hT, Finset.mem_filter] at hn'
    have hpp := hn'.2.2
    have hrec := hpow n hn
    rw [ArithmeticFunction.vonMangoldt_apply, if_pos hpp]
    simp only [hg]
    rw [show ((n.minFac : ℝ) ^ (n.factorization n.minFac))
        = ((n.minFac ^ (n.factorization n.minFac) : ℕ) : ℝ) by push_cast; ring, hrec]
  have hstep1 : ∑ n ∈ T, ArithmeticFunction.vonMangoldt n / n
      = ∑ q ∈ T.image g, Real.log (q.1) / ((q.1 : ℝ) ^ q.2) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl hterm
  have hnonneg : ∀ q ∈ (primesLE N) ×ˢ (Finset.Icc 2 N),
      0 ≤ Real.log (q.1) / ((q.1 : ℝ) ^ q.2) := by
    intro q hq
    simp only [Finset.mem_product] at hq
    have hp := (mem_primesLE.mp hq.1).2
    have h1 : (1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hp.one_lt.le
    have h2 : (0 : ℝ) ≤ Real.log q.1 := Real.log_nonneg h1
    positivity
  have hstep2 : ∑ q ∈ T.image g, Real.log (q.1) / ((q.1 : ℝ) ^ q.2)
      ≤ ∑ q ∈ (primesLE N) ×ˢ (Finset.Icc 2 N), Real.log (q.1) / ((q.1 : ℝ) ^ q.2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hmapsto (fun q hq _ => hnonneg q hq)
  have hstep3 : ∑ q ∈ (primesLE N) ×ˢ (Finset.Icc 2 N), Real.log (q.1) / ((q.1 : ℝ) ^ q.2)
      ≤ ∑ p ∈ primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [Finset.sum_product]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp := (mem_primesLE.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hlogp : (0 : ℝ) ≤ Real.log p := Real.log_nonneg (by linarith)
    have hgeo := sum_inv_pow_Icc_le hp2 N
    calc ∑ k ∈ Finset.Icc 2 N, Real.log (p) / ((p : ℝ) ^ k)
        = Real.log p * ∑ k ∈ Finset.Icc 2 N, ((p : ℝ) ^ k)⁻¹ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by rw [div_eq_mul_inv])
      _ ≤ Real.log p * ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := mul_le_mul_of_nonneg_left hgeo hlogp
      _ = Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by rw [div_eq_mul_inv]
  calc ∑ n ∈ T, ArithmeticFunction.vonMangoldt n / n
      = ∑ q ∈ T.image g, Real.log (q.1) / ((q.1 : ℝ) ^ q.2) := hstep1
    _ ≤ ∑ q ∈ (primesLE N) ×ˢ (Finset.Icc 2 N), Real.log (q.1) / ((q.1 : ℝ) ^ q.2) := hstep2
    _ ≤ ∑ p ∈ primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := hstep3
    _ ≤ C₂ := hC₂ N
end FactorialHypergraph
