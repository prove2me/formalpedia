-- Prove2me | solution 1 for PauliMixedness.Randomized.Aux.krawtchouk_chi
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:53:35.203988+00:00
-- url     : https://prove2.me/submissions/f0bac0f4-e1f1-4369-847a-5db796ff4ef8

import Definitions.hex_59.hex_ab.Def_PauliMixedness_Randomized_KrawtCheck

namespace PMAux.KC2
open PauliMixedness.Randomized Polynomial

lemma sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  unfold sign
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

lemma sign_mul_sign (a b : ZMod 2) : sign a * sign b = if a = b then 1 else -1 := by
  have v0 : (0 : ZMod 2).val = 0 := rfl
  have v1 : (1 : ZMod 2).val = 1 := rfl
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hc : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl <;> simp [sign, v0, v1, h01, h01.symm]

lemma coeff_one_sub (d a : ℕ) : ((C (-1 : ℝ) * X + 1) ^ d).coeff a = (-1) ^ a * (d.choose a : ℝ) := by
  have h : (C (-1 : ℝ) * X + 1) = -(X + C (-1)) := by simp; ring
  rw [h, neg_pow, show ((-1 : ℝ[X]) ^ d) = C ((-1 : ℝ) ^ d) by simp, coeff_C_mul,
    coeff_X_add_C_pow]
  rcases le_or_gt a d with had | had
  · have : (-1 : ℝ) ^ d = (-1) ^ (d - a) * (-1) ^ a := by
      rw [← pow_add, Nat.sub_add_cancel had]
    rw [this]
    have h2 : ((-1 : ℝ) ^ (d - a)) * (-1) ^ (d - a) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℝ) ^ (d - a) * (-1) ^ a * ((-1) ^ (d - a) * (d.choose a))
        = ((-1 : ℝ) ^ (d - a) * (-1) ^ (d - a)) * ((-1) ^ a * d.choose a) := by ring
      _ = _ := by rw [h2, one_mul]
  · simp [Nat.choose_eq_zero_of_lt had]

lemma coeff_one_add (n b : ℕ) : ((C (1 : ℝ) * X + 1) ^ n).coeff b = (n.choose b : ℝ) := by
  rw [show (C (1 : ℝ) * X + 1) = 1 + X by simp; ring, coeff_one_add_X_pow]

lemma sum_powersetCard_eq_coeff {N : ℕ} (s : Fin N → ℝ) (k : ℕ) :
    ∑ S ∈ Finset.univ.powersetCard k, ∏ j ∈ S, s j =
      (∏ j : Fin N, (C (s j) * X + 1)).coeff k := by
  rw [Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one]
  rw [finsetSum_coeff]
  have : ∀ t : Finset (Fin N), ∏ i ∈ t, (C (s i) * X) = C (∏ i ∈ t, s i) * X ^ t.card := by
    intro t; rw [Finset.prod_mul_distrib, Finset.prod_const, map_prod]
  simp_rw [this, coeff_C_mul_X_pow]
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro t _
  by_cases h : t.card = k
  · simp [h]
  · rw [if_neg h, if_neg (Ne.symm h)]

end PMAux.KC2

open PauliMixedness.Randomized Polynomial PMAux.KC2 in
theorem solution (N k : ℕ) (x y : Cube N) :
    (MatousekLP.Codes.K N k (hammingDist x y) : ℝ) =
      ∑ S ∈ Finset.univ.powersetCard k, chi S x * chi S y := by
  set s : Fin N → ℝ := fun j => if x j = y j then 1 else -1 with hs
  have h1 : ∀ S : Finset (Fin N), chi S x * chi S y = ∏ j ∈ S, s j := by
    intro S; unfold chi; rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro j _; rw [sign_mul_sign]
  simp_rw [h1]
  rw [sum_powersetCard_eq_coeff]
  set d := hammingDist x y with hd
  have hprod : (∏ j : Fin N, (C (s j) * X + 1)) =
      (C (-1 : ℝ) * X + 1) ^ d * (C (1 : ℝ) * X + 1) ^ (N - d) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => x j ≠ y j)]
    have hc1 : (Finset.univ.filter (fun j => x j ≠ y j)).card = d := rfl
    have hc2 : (Finset.univ.filter (fun j => ¬ x j ≠ y j)).card = N - d := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j : Fin N => x j ≠ y j)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    rw [Finset.prod_congr rfl (g := fun _ => C (-1 : ℝ) * X + 1), Finset.prod_const, hc1,
      Finset.prod_congr rfl (g := fun _ => C (1 : ℝ) * X + 1), Finset.prod_const, hc2]
    · intro j hj; simp only [Finset.mem_filter, not_not] at hj; simp [hs, hj.2]
    · intro j hj; simp only [Finset.mem_filter] at hj; simp [hs, hj.2]
  rw [hprod, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_one_sub, coeff_one_add]
  unfold MatousekLP.Codes.K
  push_cast
  apply Finset.sum_subset
  · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
  · intro j hj hj'
    simp only [Finset.mem_range] at hj hj'
    have : d < j := by omega
    simp [Nat.choose_eq_zero_of_lt this]
