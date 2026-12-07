-- Prove2me | solution 1 for DynHaussler.eq_112
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:39:57.221499+00:00
-- url     : https://prove2.me/submissions/b94e7cb3-020e-4cbf-b158-2ecb78ea780b

import Mathlib
import Definitions.hex_e1.hex_40.Def_DynHaussler_hypClass
import Definitions.hex_75.hex_51.Def_DynHaussler_rho


namespace DynHausslerEq112Aux

open Finset

lemma dot_add_smul {F : Type*} [Field F] {d : ℕ} (a x y : Fin d → F) (c : F) :
    ∑ j, a j * (x + c • y) j = ∑ j, a j * x j + c * ∑ j, a j * y j := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

lemma fiber_card {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    (a : Fin d → F) (ha : a ≠ 0) (b : F) :
    Fintype.card F * (univ.filter (fun x : Fin d → F => ∑ j, a j * x j = b)).card
      = Fintype.card F ^ d := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra hc; push Not at hc; exact ha (funext hc)
  set u : Fin d → F := Pi.single i (a i)⁻¹
  have hu : ∑ j, a j * u j = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [u, hi]
    · intro j _ hj; simp [u, hj]
    · simp
  have heq : ∀ c : F, (univ.filter (fun x : Fin d → F => ∑ j, a j * x j = c)).card
      = (univ.filter (fun x : Fin d → F => ∑ j, a j * x j = b)).card := by
    intro c
    refine Finset.card_nbij' (fun x => x + (b - c) • u) (fun x => x + (c - b) • u)
      ?_ ?_ ?_ ?_
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [dot_add_smul, hu, hx]; ring
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [dot_add_smul, hu, hx]; ring
    · intro x _; simp [add_assoc, ← add_smul]
    · intro x _; simp [add_assoc, ← add_smul]
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin d → F)))
    (t := (univ : Finset F)) (f := fun x => ∑ j, a j * x j) (by simp)
  simp only [heq, Finset.sum_const, card_univ, smul_eq_mul, Fintype.card_fun,
    Fintype.card_fin] at hsum
  exact hsum.symm

end DynHausslerEq112Aux

open Finset DynHausslerEq112Aux in
theorem solution (F : Type*) [Field F] [Fintype F] (d : ℕ) (hd : 1 ≤ d) (p : ℝ) (hp : 1 ≤ p)
    (L : ℕ) (e : Fin L ≃ (Fin d → F)) (h h' : (Fin d → F) → ℝ) (hh : h ∈ DynHaussler.hypClass F d)
    (hh' : h' ∈ DynHaussler.hypClass F d) (hne : h ≠ h') :
    2 * ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) ^ 2 ≤
      DynHaussler.rho p (fun t => h (e t)) (fun t => h' (e t)) ^ p := by
  classical
  obtain ⟨a, ha, b, rfl⟩ := hh
  obtain ⟨a', ha', b', rfl⟩ := hh'
  set q := Fintype.card F with hqdef
  set A := univ.filter (fun x : Fin d → F => ∑ j, a j * x j = b)
  set B := univ.filter (fun x : Fin d → F => ∑ j, a' j * x j = b')
  have hA := fiber_card a ha b
  have hB := fiber_card a' ha' b'
  have hq1 : 1 < q := Fintype.one_lt_card
  -- key: q * |A ∩ B| ≤ |A|
  have hkey : q * (A ∩ B).card ≤ A.card := by
    rcases (A ∩ B).eq_empty_or_nonempty with hE | ⟨x0, hx0⟩
    · simp [hE]
    have hx0A : ∑ j, a j * x0 j = b := by simp [A] at hx0; exact hx0.1
    have hx0B : ∑ j, a' j * x0 j = b' := by simp [B] at hx0; exact hx0.2
    by_cases hv : ∃ v : Fin d → F, ∑ j, a j * v j = 0 ∧ ∑ j, a' j * v j ≠ 0
    · obtain ⟨v, hva, hvb⟩ := hv
      have := Finset.card_le_card_of_injOn (s := (A ∩ B) ×ˢ (univ : Finset F)) (t := A)
        (fun xc => xc.1 + xc.2 • v) ?_ ?_
      · simpa [Finset.card_product, mul_comm] using this
      · intro xc hxc
        simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, and_true,
          Finset.mem_coe, Finset.mem_inter, A, B, Finset.mem_filter, mem_univ, true_and] at hxc ⊢
        rw [dot_add_smul, hva, hxc.1]; ring
      · intro xc hxc yc hyc hxy
        simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, and_true,
          Finset.mem_coe, Finset.mem_inter, A, B, Finset.mem_filter, mem_univ, true_and]
          at hxc hyc
        have h1 := congrArg (fun z => ∑ j, a' j * z j) hxy
        simp only [dot_add_smul, hxc.2, hyc.2, add_right_inj] at h1
        have hc : xc.2 = yc.2 := mul_right_cancel₀ hvb h1
        have hx : xc.1 = yc.1 := by
          have := hxy; simp only [hc] at this; exact add_right_cancel this
        exact Prod.ext hx hc
    · push Not at hv
      exfalso
      have hsub : A ⊆ B := by
        intro x hx
        simp only [A, B, Finset.mem_filter, mem_univ, true_and] at hx ⊢
        have := hv (x + (-1 : F) • x0)
        rw [dot_add_smul, dot_add_smul, hx, hx0A, hx0B] at this
        have := this (by ring)
        linear_combination this
      have hAB : A = B := Finset.eq_of_subset_of_card_le hsub (by
        have hqpos : 0 < q := by omega
        exact (Nat.eq_of_mul_eq_mul_left hqpos (hA.trans hB.symm)).ge)
      apply hne
      funext x
      have : x ∈ A ↔ x ∈ B := by rw [hAB]
      simp only [A, B, Finset.mem_filter, mem_univ, true_and] at this
      by_cases hx : ∑ j, a j * x j = b
      · simp [hx, this.mp hx]
      · have : ¬ ∑ j, a' j * x j = b' := fun h => hx (this.mpr h)
        simp [hx, this]
  have hL : L = q ^ d := by
    have := Fintype.card_congr e
    simpa [hqdef] using this
  have hp0 : p ≠ 0 := by linarith
  have hpt : ∀ x : Fin d → F,
      |(if ∑ j, a j * x j = b then (1 : ℝ) else 0) - (if ∑ j, a' j * x j = b' then 1 else 0)| ^ p
        = (if ∑ j, a j * x j = b then (1 : ℝ) else 0) + (if ∑ j, a' j * x j = b' then 1 else 0)
          - 2 * (if ∑ j, a j * x j = b ∧ ∑ j, a' j * x j = b' then 1 else 0) := by
    intro x
    by_cases h1 : ∑ j, a j * x j = b <;> by_cases h2 : ∑ j, a' j * x j = b' <;>
      simp [h1, h2, Real.zero_rpow hp0] <;> norm_num
  have hS : ∑ t : Fin L, |(fun t => (fun x : Fin d → F => if ∑ j, a j * x j = b then (1 : ℝ) else 0) (e t)) t
        - (fun t => (fun x : Fin d → F => if ∑ j, a' j * x j = b' then (1 : ℝ) else 0) (e t)) t| ^ p
      = (A.card : ℝ) + B.card - 2 * (A ∩ B).card := by
    rw [Equiv.sum_comp e (fun x => |(if ∑ j, a j * x j = b then (1 : ℝ) else 0)
      - (if ∑ j, a' j * x j = b' then 1 else 0)| ^ p)]
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_boole, A, B, Finset.filter_and]
  unfold DynHaussler.rho
  rw [hS, one_div p, Real.rpow_inv_rpow _ hp0]
  · have hqR : (1 : ℝ) < q := by exact_mod_cast hq1
    have hAR : (q : ℝ) * A.card = (q : ℝ) ^ d := by exact_mod_cast hA
    have hBR : (q : ℝ) * B.card = (q : ℝ) ^ d := by exact_mod_cast hB
    have hkR : (q : ℝ) * (A ∩ B).card ≤ A.card := by exact_mod_cast hkey
    have hN : (0 : ℝ) < (q : ℝ) ^ d := by positivity
    rw [hL, Nat.cast_pow, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) hN]
    nlinarith [mul_le_mul_of_nonneg_left hkR (by linarith : (0 : ℝ) ≤ q)]
  · have : ((A ∩ B).card : ℝ) ≤ A.card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    have : (0 : ℝ) ≤ (B.card : ℝ) := by positivity
    have : (0 : ℝ) ≤ (A ∩ B).card := by positivity
    have hcomm : ((A ∩ B).card : ℝ) ≤ B.card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    exact mul_nonneg (by positivity) (by linarith)
