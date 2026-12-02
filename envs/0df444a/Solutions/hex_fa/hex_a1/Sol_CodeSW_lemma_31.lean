-- Prove2me | solution 1 for CodeSW.lemma_31
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:46:40.50839+00:00
-- url     : https://prove2.me/submissions/d1735916-2e10-4a2c-9801-cf4dd61d786a

import Definitions.hex_d9.hex_d3.Def_CodeSW_kerA

section
open Matrix

namespace CodeSW.Dev.L31

def chi (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

lemma chi_add (x y : ZMod 2) : chi (x + y) = chi x * chi y := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hx : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hx x with rfl | rfl <;> rcases hx y with rfl | rfl <;> simp [chi, h11, h10]

def psi {c : ℕ} (T : Finset (Fin c)) (S : Fin c → ZMod 2) : ℝ := ∏ i ∈ T, chi (S i)

lemma psi_add {c : ℕ} (T : Finset (Fin c)) (S U : Fin c → ZMod 2) :
    psi T (S + U) = psi T S * psi T U := by
  unfold psi
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => chi_add _ _)

lemma psi_zero {c : ℕ} (T : Finset (Fin c)) : psi T 0 = 1 := by
  simp [psi, chi]

lemma psi_sq {c : ℕ} (T : Finset (Fin c)) (S : Fin c → ZMod 2) : psi T S * psi T S = 1 := by
  rw [← psi_add]
  have : S + S = 0 := by
    ext i; simp only [Pi.add_apply, Pi.zero_apply]; exact CharTwo.add_self_eq_zero _
  rw [this, psi_zero]

lemma psi_le {c : ℕ} (T : Finset (Fin c)) (S : Fin c → ZMod 2) : psi T S ≤ 1 := by
  have := psi_sq T S
  nlinarith [sq_nonneg (psi T S - 1)]

open Classical in
lemma sum_psi_nonneg {c : ℕ} (L : Submodule (ZMod 2) (Fin c → ZMod 2)) (T : Finset (Fin c)) :
    0 ≤ ∑ S ∈ Finset.univ.filter (fun S : Fin c → ZMod 2 => S ∈ L), psi T S := by
  by_cases hneg : ∃ l ∈ L, psi T l = -1
  · obtain ⟨l0, hl0, hp⟩ := hneg
    have : ∑ S ∈ Finset.univ.filter (fun S : Fin c → ZMod 2 => S ∈ L), psi T S =
        -∑ S ∈ Finset.univ.filter (fun S : Fin c → ZMod 2 => S ∈ L), psi T S := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_equiv (Equiv.addRight l0) ?_ ?_
      · intro S; simp [L.add_mem_iff_left hl0]
      · intro S _
        simp only [Equiv.coe_addRight]
        rw [psi_add, hp]; ring
    linarith
  · have : ∀ S ∈ Finset.univ.filter (fun S : Fin c → ZMod 2 => S ∈ L), 0 ≤ psi T S := by
      intro S hS
      have hS' : S ∈ L := by simpa using hS
      have h1 := psi_sq T S
      have : psi T S = 1 ∨ psi T S = -1 := by
        have : (psi T S - 1) * (psi T S + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      rcases this with h | h
      · rw [h]; norm_num
      · exact absurd ⟨S, hS', h⟩ hneg
    exact Finset.sum_nonneg this

lemma coord (r : ℝ) (s : ZMod 2) :
    (if s = 0 then (1:ℝ) else r) = (1 - r) / 2 * chi s + (1 + r) / 2 := by
  unfold chi; split_ifs <;> ring

open Classical in
lemma pow_weight {c : ℕ} (r : ℝ) (S : Fin c → ZMod 2) :
    r ^ hammingWeight S = ∏ i, (if S i = 0 then (1:ℝ) else r) := by
  classical
  unfold hammingWeight
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => S i ≠ 0)]
  rw [Finset.prod_congr rfl (g := fun _ => r) (s₁ := Finset.univ.filter fun i => S i ≠ 0)
    (fun i hi => by simp at hi; simp [hi])]
  rw [Finset.prod_congr rfl (g := fun _ => (1:ℝ)) (s₁ := Finset.univ.filter fun i => ¬ S i ≠ 0)
    (fun i hi => by simp at hi; simp [hi])]
  simp

open Classical in
lemma expand {c : ℕ} (r : ℝ) (S : Fin c → ZMod 2) :
    r ^ hammingWeight S = ∑ T : Finset (Fin c),
      ((1 + r) / 2) ^ (c - T.card) * ((1 - r) / 2) ^ T.card * psi T S := by
  rw [pow_weight]
  simp_rw [coord]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro T _
  simp only [psi, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ_sdiff, Fintype.card_fin]
  ring

end CodeSW.Dev.L31

namespace CodeSW
open CodeSW.Dev.L31 in
open Classical in
theorem chk_lemma_31 {c : ℕ} (L : Submodule (ZMod 2) (Fin c → ZMod 2)) (r : ℝ) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (a : Fin c → ZMod 2) :
    ∑ S ∈ Finset.univ.filter (fun S : Fin c → ZMod 2 => S - a ∈ L), r ^ hammingWeight S ≤
      ∑ S ∈ Finset.univ.filter (fun S : Fin c → ZMod 2 => S ∈ L), r ^ hammingWeight S := by
  have key : ∀ b : Fin c → ZMod 2,
      ∑ S ∈ Finset.univ.filter (fun S : Fin c → ZMod 2 => S - b ∈ L), r ^ hammingWeight S =
      ∑ T : Finset (Fin c), ((1 + r) / 2) ^ (c - T.card) * ((1 - r) / 2) ^ T.card *
        (psi T b * ∑ S ∈ Finset.univ.filter (fun S : Fin c → ZMod 2 => S ∈ L), psi T S) := by
    intro b
    have e1 : ∑ S ∈ Finset.univ.filter (fun S : Fin c → ZMod 2 => S - b ∈ L), r ^ hammingWeight S
        = ∑ S ∈ Finset.univ.filter (fun S : Fin c → ZMod 2 => S ∈ L),
            r ^ hammingWeight (S + b) := by
      refine Finset.sum_equiv (Equiv.subRight b) ?_ ?_
      · intro S; simp
      · intro S _; simp
    rw [e1]
    simp_rw [expand, psi_add]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    ring
  rw [key a]
  have k0 := key 0
  simp only [sub_zero] at k0
  rw [k0]
  apply Finset.sum_le_sum
  intro T _
  have hw : 0 ≤ ((1 + r) / 2) ^ (c - T.card) * ((1 - r) / 2) ^ T.card := by positivity
  have hG := sum_psi_nonneg L T
  apply mul_le_mul_of_nonneg_left _ hw
  rw [psi_zero]
  nlinarith [psi_le T a]
end CodeSW
end

theorem solution : type_of% @CodeSW.chk_lemma_31 := @CodeSW.chk_lemma_31
