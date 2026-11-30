-- Prove2me | solution 1 for FactorialHypergraph.sum_sdiff_vonMangoldt_div_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:18:04.263782+00:00
-- url     : https://prove2.me/submissions/ae505a49-80ca-4ee4-a2b4-8c71090fc9c2

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Theorems.hex_cf.hex_1e.Thm_FactorialHypergraph_geom_tail_le
import Theorems.hex_67.hex_77.Thm_FactorialHypergraph_mem_primesLE


set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N) \ primesLE N, vonMangoldt n / n
      ≤ ∑ p ∈ primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
  classical
  set s : Finset ℕ := (Finset.Icc 1 N) \ primesLE N with hs
  set s' : Finset ℕ := s.filter (fun n => vonMangoldt n ≠ 0) with hs'
  have hrestrict : ∑ n ∈ s, vonMangoldt n / n = ∑ n ∈ s', vonMangoldt n / n := by
    rw [hs']
    refine (Finset.sum_filter_of_ne ?_).symm
    intro n _ hne h0
    exact hne (by rw [h0]; simp)
  rw [hrestrict]
  have hmaps : ∀ n ∈ s', n.minFac ∈ primesLE N := by
    intro n hn
    simp only [hs', hs, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc] at hn
    obtain ⟨⟨⟨_, hN⟩, _⟩, hΛ⟩ := hn
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hΛ)
    have hn2 : 2 ≤ n := by
      subst hpk
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    exact mem_primesLE.mpr
      ⟨le_trans (Nat.minFac_le (by omega)) hN, Nat.minFac_prime (by omega : n ≠ 1)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hpN, hpp⟩ := mem_primesLE.mp hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hfib : (s'.filter (fun n => n.minFac = p)) ⊆ (Finset.Icc 2 N).image (fun k => p ^ k) := by
    intro n hn
    simp only [hs', hs, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc] at hn
    obtain ⟨⟨⟨⟨_, hN⟩, hnp⟩, hΛ⟩, hmin⟩ := hn
    obtain ⟨q, k, hq, hk, hqk⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hΛ)
    have hqp : q = p := by rw [← hmin, ← hqk, hq.pow_minFac (by omega)]
    subst hqp
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · exfalso
        have hk1 : k = 1 := by omega
        subst hk1
        rw [pow_one] at hqk
        exact hnp (mem_primesLE.mpr ⟨by omega, hqk ▸ hq⟩)
      · exact h
    have hkN : k ≤ N := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : (2 : ℕ) ^ k ≤ q ^ k := Nat.pow_le_pow_left hq.two_le k
      omega
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, hkN⟩, hqk⟩
  have hnonneg : ∀ n : ℕ, 0 ≤ vonMangoldt n / (n : ℝ) := by
    intro n
    have := vonMangoldt_nonneg (n := n)
    positivity
  have hstep : ∑ n ∈ s'.filter (fun n => n.minFac = p), vonMangoldt n / n
      ≤ ∑ n ∈ (Finset.Icc 2 N).image (fun k => p ^ k), vonMangoldt n / n :=
    Finset.sum_le_sum_of_subset_of_nonneg hfib fun n _ _ => hnonneg n
  have himg : ∑ n ∈ (Finset.Icc 2 N).image (fun k => p ^ k), vonMangoldt n / (n : ℝ)
      = ∑ k ∈ Finset.Icc 2 N, Real.log p * (1 / (p : ℝ)) ^ k := by
    rw [Finset.sum_image (by
      intro a _ b _ hab
      exact Nat.pow_right_injective hpp.two_le hab)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
    rw [vonMangoldt_apply_pow hk0, vonMangoldt_apply_prime hpp, div_pow, one_pow]
    push_cast
    field_simp
  refine le_trans (hstep.trans_eq himg) ?_
  rw [← Finset.mul_sum]
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hgeom := geom_tail_le (r := 1 / (p : ℝ)) (by positivity) (by rw [div_lt_one hp0]; linarith) N
  calc Real.log p * ∑ k ∈ Finset.Icc 2 N, (1 / (p : ℝ)) ^ k
      ≤ Real.log p * ((1 / (p : ℝ)) ^ 2 / (1 - 1 / (p : ℝ))) :=
        mul_le_mul_of_nonneg_left hgeom hlogp
    _ = Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by field_simp
end FactorialHypergraph
