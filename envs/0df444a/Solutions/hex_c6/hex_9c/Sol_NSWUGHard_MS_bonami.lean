-- Prove2me | solution 1 for NSWUGHard.MS.bonami
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:58:24.247981+00:00
-- url     : https://prove2.me/submissions/cc00c7ee-0bc3-4c36-932b-89fcc85bf620

import Mathlib
import Definitions.hex_b9.hex_e8.Def_NSWUGHard_MS

noncomputable section
open Classical

namespace NSWUGHard.MS.Bonami_pf
open NSWUGHard NSWUGHard.MS

variable {R : ℕ}

lemma card_cube : (Fintype.card (Cube 2 R) : ℝ) = 3 ^ R := by simp [Cube]

lemma cubeExp_eq (f : Cube 2 R → ℝ) : cubeExp f = (∑ x, f x) / 3 ^ R := by
  unfold cubeExp; rw [card_cube]

def shiftE (k : Fin R) (t : Fin 3) : Cube 2 R ≃ Cube 2 R where
  toFun y := Function.update y k (y k + t)
  invFun y := Function.update y k (y k - t)
  left_inv y := by
    funext i; by_cases h : i = k
    · subst h; simp
    · simp [Function.update, h]
  right_inv y := by
    funext i; by_cases h : i = k
    · subst h; simp
    · simp [Function.update, h]


lemma sum_update (k : Fin R) (F : Cube 2 R → ℝ) :
    ∑ y, ∑ t : Fin 3, F (Function.update y k t) = 3 * ∑ y, F y := by
  have h1 : ∀ y : Cube 2 R, ∑ t : Fin 3, F (Function.update y k t) =
      ∑ t : Fin 3, F (Function.update y k (y k + t)) := fun y =>
    (Equiv.sum_comp (Equiv.addLeft (y k)) (fun t => F (Function.update y k t))).symm
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ t : Fin 3, ∑ y : Cube 2 R, F (Function.update y k (y k + t)) = ∑ y, F y :=
    fun t => Equiv.sum_comp (shiftE k t) F
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

lemma avgAt_eq (k : Fin R) (f : Cube 2 R → ℝ) (y : Cube 2 R) :
    avgAt k f y = (∑ t : Fin 3, f (Function.update y k t)) / 3 := by
  unfold avgAt; norm_num

lemma exp_avgAt (k : Fin R) (f : Cube 2 R → ℝ) : cubeExp (avgAt k f) = cubeExp f := by
  rw [cubeExp_eq, cubeExp_eq]; simp_rw [avgAt_eq]
  rw [← Finset.sum_div, sum_update]; ring

lemma exp_add (f g : Cube 2 R → ℝ) : cubeExp (fun y => f y + g y) = cubeExp f + cubeExp g := by
  simp only [cubeExp_eq, Finset.sum_add_distrib]; ring

lemma exp_mul (c : ℝ) (f : Cube 2 R → ℝ) : cubeExp (fun y => c * f y) = c * cubeExp f := by
  simp only [cubeExp_eq, ← Finset.mul_sum]; ring

lemma exp_sum {ι : Type} (s : Finset ι) (f : ι → Cube 2 R → ℝ) :
    cubeExp (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, cubeExp (f i) := by
  simp only [cubeExp_eq]; rw [Finset.sum_comm, Finset.sum_div]

lemma exp_mono {f g : Cube 2 R → ℝ} (h : ∀ y, f y ≤ g y) : cubeExp f ≤ cubeExp g := by
  simp only [cubeExp_eq]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => h y) (by positivity)

lemma exp_nonneg {f : Cube 2 R → ℝ} (h : ∀ y, 0 ≤ f y) : 0 ≤ cubeExp f := by
  simp only [cubeExp_eq]; exact div_nonneg (Finset.sum_nonneg fun y _ => h y) (by positivity)

lemma exp_const (c : ℝ) : cubeExp (fun _ : Cube 2 R => c) = c := by
  simp only [cubeExp_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube]
  field_simp

lemma exp_cs (f g : Cube 2 R → ℝ) :
    cubeExp (fun y => f y * g y) ^ 2 ≤ cubeExp (fun y => f y ^ 2) * cubeExp (fun y => g y ^ 2) := by
  simp only [cubeExp_eq]
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  rw [div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right this (by positivity)

lemma const_case (D : ℕ) (h : Cube 2 R → ℝ) (hc : ∀ y z, h y = h z) :
    cubeExp (fun y => h y ^ 4) ≤ 16 ^ D * cubeExp (fun y => h y ^ 2) ^ 2 := by
  have e : h = fun _ => h (fun _ => 0) := funext fun y => hc y _
  rw [e, exp_const, exp_const]
  have : (1 : ℝ) ≤ 16 ^ D := one_le_pow₀ (by norm_num)
  have h0 : 0 ≤ (h fun _ => 0) ^ 4 := by positivity
  nlinarith

lemma pointwise4 (A b0 b1 b2 : ℝ) (hs : b0 + b1 + b2 = 0) :
    ((A + b0) ^ 4 + (A + b1) ^ 4 + (A + b2) ^ 4) / 3 ≤
      A ^ 4 + 8 * A ^ 2 * ((b0 ^ 2 + b1 ^ 2 + b2 ^ 2) / 3) +
        9 / 2 * ((b0 ^ 2 + b1 ^ 2 + b2 ^ 2) / 3) ^ 2 := by
  have e : b2 = -b0 - b1 := by linarith
  subst e
  nlinarith [mul_nonneg (sq_nonneg b0) (sq_nonneg (A - b0)),
    mul_nonneg (sq_nonneg b1) (sq_nonneg (A - b1)),
    mul_nonneg (sq_nonneg (-b0 - b1)) (sq_nonneg (A - (-b0 - b1)))]

theorem main (ι : Type) [Fintype ι] (U : Finset (Fin R)) :
    ∀ (D : ℕ) (S : ι → Finset (Fin R)) (g : ι → Cube 2 R → ℝ),
      (∀ j, IsJunta (S j) (g j)) → (∀ j, (S j).card ≤ D) → (∀ j, S j ⊆ U) →
      cubeExp (fun y => (∑ j, g j y) ^ 4) ≤ 16 ^ D * cubeExp (fun y => (∑ j, g j y) ^ 2) ^ 2 := by
  induction U using Finset.induction_on with
  | empty =>
    intro D S g hg _ hU
    apply const_case
    intro y z
    refine Finset.sum_congr rfl fun j _ => hg j y z ?_
    intro i hi; exact absurd (hU j hi) (Finset.notMem_empty i)
  | @insert k U' hk ih =>
    intro D S g hg hS hU
    rcases Nat.eq_zero_or_pos D with hD | hD
    · apply const_case
      intro y z
      refine Finset.sum_congr rfl fun j _ => hg j y z ?_
      intro i hi
      have := hS j; rw [hD] at this
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp this)] at hi
      exact absurd hi (Finset.notMem_empty i)
    obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
    set h : Cube 2 R → ℝ := fun y => ∑ j, g j y with hh
    set A : Cube 2 R → ℝ := avgAt k h with hA
    set b : Fin 3 → Cube 2 R → ℝ := fun t y => h (Function.update y k t) - A y with hb
    set m2 : Cube 2 R → ℝ := fun y => (∑ t : Fin 3, b t y ^ 2) / 3 with hm2
    have hbsum : ∀ y, ∑ t : Fin 3, b t y = 0 := by
      intro y
      simp only [hb, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hA, avgAt_eq]
      ring
    have hupd : ∀ y t, h (Function.update y k t) = A y + b t y := by
      intro y t; simp only [hb]; ring
    have F1 : ∀ y, avgAt k (fun y => h y ^ 4) y ≤
        A y ^ 4 + 8 * A y ^ 2 * m2 y + 9 / 2 * m2 y ^ 2 := by
      intro y
      rw [avgAt_eq]
      simp only [hupd, hm2, Fin.sum_univ_three]
      have := hbsum y; rw [Fin.sum_univ_three] at this
      exact pointwise4 _ _ _ _ this
    have F2 : ∀ y, avgAt k (fun y => h y ^ 2) y = A y ^ 2 + m2 y := by
      intro y
      rw [avgAt_eq]
      simp only [hupd, hm2, Fin.sum_univ_three]
      have := hbsum y; rw [Fin.sum_univ_three] at this
      have e : b 2 y = -b 0 y - b 1 y := by linarith
      rw [e]; ring
    have E4 : cubeExp (fun y => h y ^ 4) ≤ cubeExp (fun y => A y ^ 4) +
        8 * cubeExp (fun y => A y ^ 2 * m2 y) + 9 / 2 * cubeExp (fun y => m2 y ^ 2) := by
      rw [← exp_avgAt k]
      refine le_trans (exp_mono F1) (le_of_eq ?_)
      rw [← exp_mul, ← exp_mul, ← exp_add, ← exp_add]
      congr 1; funext y; ring
    have E2 : cubeExp (fun y => h y ^ 2) = cubeExp (fun y => A y ^ 2) + cubeExp m2 := by
      rw [← exp_avgAt k, show avgAt k (fun y => h y ^ 2) = fun y => A y ^ 2 + m2 y from funext F2,
        exp_add]
    have hAsum : A = fun y => ∑ j, avgAt k (g j) y := by
      funext y; simp only [hA, hh, avgAt_eq]
      rw [Finset.sum_comm, Finset.sum_div]
    have IA : cubeExp (fun y => A y ^ 4) ≤ 16 ^ (d + 1) * cubeExp (fun y => A y ^ 2) ^ 2 := by
      rw [hAsum]
      refine ih (d + 1) (fun j => (S j).erase k) (fun j => avgAt k (g j)) ?_ ?_ ?_
      · intro j y z hyz
        simp only [avgAt_eq]
        congr 1
        refine Finset.sum_congr rfl fun t _ => hg j _ _ ?_
        intro i hi
        by_cases hik : i = k
        · subst hik; simp
        · simp [Function.update, hik, hyz i (Finset.mem_erase.mpr ⟨hik, hi⟩)]
      · intro j; exact le_trans (Finset.card_erase_le) (hS j)
      · intro j i hi
        have hi' := Finset.mem_erase.mp hi
        rcases Finset.mem_insert.mp (hU j hi'.2) with h1 | h1
        · exact absurd h1 hi'.1
        · exact h1
    have Ib : ∀ t, cubeExp (fun y => b t y ^ 4) ≤ 16 ^ d * cubeExp (fun y => b t y ^ 2) ^ 2 := by
      intro t
      have hbs : b t = fun y => ∑ j, (if k ∈ S j then g j (Function.update y k t) - avgAt k (g j) y
          else 0) := by
        funext y
        simp only [hb, hh]
        rw [hAsum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hkS
        · rfl
        · have e1 : g j (Function.update y k t) = g j y := hg j _ _ (by
            intro i hi; have : i ≠ k := fun h => hkS (h ▸ hi); simp [Function.update, this])
          have e2 : avgAt k (g j) y = g j y := by
            rw [avgAt_eq]
            have : ∀ s : Fin 3, g j (Function.update y k s) = g j y := fun s => hg j _ _ (by
              intro i hi; have : i ≠ k := fun h => hkS (h ▸ hi); simp [Function.update, this])
            simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          rw [e1, e2]; ring
      rw [hbs]
      refine ih d (fun j => if k ∈ S j then (S j).erase k else ∅) _ ?_ ?_ ?_
      · intro j y z hyz
        by_cases hkS : k ∈ S j
        · simp only [hkS, if_true] at hyz ⊢
          have hu : ∀ s : Fin 3, ∀ i ∈ S j, Function.update y k s i = Function.update z k s i := by
            intro s i hi
            by_cases hik : i = k
            · subst hik; simp
            · simp [Function.update, hik, hyz i (Finset.mem_erase.mpr ⟨hik, hi⟩)]
          rw [hg j _ _ (hu t), avgAt_eq, avgAt_eq]
          congr 2
          exact Finset.sum_congr rfl fun s _ => hg j _ _ (hu s)
        · simp [hkS]
      · intro j
        by_cases hkS : k ∈ S j
        · simp only [hkS, if_true]
          have := Finset.card_erase_of_mem hkS
          have := hS j; omega
        · simp [hkS]
      · intro j i hi
        by_cases hkS : k ∈ S j
        · simp only [hkS, if_true] at hi
          have hi' := Finset.mem_erase.mp hi
          rcases Finset.mem_insert.mp (hU j hi'.2) with h1 | h1
          · exact absurd h1 hi'.1
          · exact h1
        · simp [hkS] at hi
    set c : ℝ := 16 ^ d with hc
    have hc0 : 0 < c := by positivity
    set a := cubeExp (fun y => A y ^ 2) with ha
    set bb := cubeExp m2 with hbbdef
    have ha0 : 0 ≤ a := exp_nonneg fun y => sq_nonneg _
    have hbb0 : 0 ≤ bb := exp_nonneg fun y => by simp only [hm2]; positivity
    set X := cubeExp (fun y => A y ^ 4) with hXdef
    set Y := cubeExp (fun y => m2 y ^ 2) with hYdef
    set P := cubeExp (fun y => A y ^ 2 * m2 y) with hPdef
    have hX0 : 0 ≤ X := exp_nonneg fun y => by positivity
    have hY0 : 0 ≤ Y := exp_nonneg fun y => by positivity
    have hX : X ≤ 16 * c * a ^ 2 := by
      have := IA; rw [pow_succ] at this; linarith
    have hbt : ∀ t, 0 ≤ cubeExp (fun y => b t y ^ 2) := fun t => exp_nonneg fun y => sq_nonneg _
    have hpair : ∀ t t', cubeExp (fun y => b t y ^ 2 * b t' y ^ 2) ≤
        c * cubeExp (fun y => b t y ^ 2) * cubeExp (fun y => b t' y ^ 2) := by
      intro t t'
      have h1 := exp_cs (fun y => b t y ^ 2) (fun y => b t' y ^ 2)
      have h2 := Ib t
      have h3 := Ib t'
      simp only [← pow_mul] at h1
      norm_num at h1
      have h40 : 0 ≤ cubeExp (fun y => b t y ^ 4) := exp_nonneg fun y => by positivity
      have h41 : 0 ≤ cubeExp (fun y => b t' y ^ 4) := exp_nonneg fun y => by positivity
      have hprod : cubeExp (fun y => b t y ^ 4) * cubeExp (fun y => b t' y ^ 4) ≤
          (c * cubeExp (fun y => b t y ^ 2) * cubeExp (fun y => b t' y ^ 2)) ^ 2 := by
        have := mul_le_mul h2 h3 h41 (by positivity)
        nlinarith [this]
      have hnn : 0 ≤ c * cubeExp (fun y => b t y ^ 2) * cubeExp (fun y => b t' y ^ 2) :=
        mul_nonneg (mul_nonneg hc0.le (hbt t)) (hbt t')
      nlinarith [h1, hprod, hnn]
    have hY : Y ≤ c * bb ^ 2 := by
      have em2 : (fun y => m2 y ^ 2) =
          fun y => ∑ t : Fin 3, ∑ t' : Fin 3, (1 / 9) * (b t y ^ 2 * b t' y ^ 2) := by
        funext y; simp only [hm2, Fin.sum_univ_three]; ring
      have ebb : bb = ∑ t : Fin 3, (1 / 3) * cubeExp (fun y => b t y ^ 2) := by
        rw [hbbdef, hm2]
        rw [show (fun y => (∑ t : Fin 3, b t y ^ 2) / 3) =
          fun y => ∑ t : Fin 3, (1 / 3) * b t y ^ 2 by
            funext y; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun t _ => by ring]
        rw [exp_sum]; simp only [exp_mul]
      rw [hYdef, em2, exp_sum]
      simp only [exp_sum, exp_mul]
      rw [ebb]
      simp only [Fin.sum_univ_three]
      nlinarith [hpair 0 0, hpair 0 1, hpair 0 2, hpair 1 0, hpair 1 1, hpair 1 2, hpair 2 0,
        hpair 2 1, hpair 2 2]
    have hP : P ≤ 4 * c * a * bb := by
      have h1 : P ^ 2 ≤ X * Y := by
        have := exp_cs (fun y => A y ^ 2) m2
        simp only [← pow_mul] at this; norm_num at this; exact this
      have h2 : X * Y ≤ (4 * c * a * bb) ^ 2 := by
        have := mul_le_mul hX hY hY0 (by positivity); nlinarith [this]
      have hnn : 0 ≤ 4 * c * a * bb := by positivity
      nlinarith
    have hfin : cubeExp (fun y => h y ^ 4) ≤ 16 ^ (d + 1) * cubeExp (fun y => h y ^ 2) ^ 2 := by
      rw [E2, pow_succ, ← hc]
      have k1 : 0 ≤ c * bb ^ 2 := by positivity
      have k2 : c * 16 * (a + bb) ^ 2 = 16 * c * a ^ 2 + 32 * (c * a * bb) + 16 * (c * bb ^ 2) := by
        ring
      have k3 : 4 * c * a * bb = 4 * (c * a * bb) := by ring
      rw [k2]
      linarith [E4, hX, hY, hP]
    exact hfin

end NSWUGHard.MS.Bonami_pf

open NSWUGHard NSWUGHard.MS in
theorem solution {R : ℕ} (D : ℕ) {ι : Type} [Fintype ι] (S : ι → Finset (Fin R))
    (g : ι → Cube 2 R → ℝ) (hg : ∀ j, IsJunta (S j) (g j)) (hS : ∀ j, (S j).card ≤ D) :
    cubeExp (q := 2) (fun y => (∑ j, g j y) ^ 4) ≤
      16 ^ D * cubeExp (q := 2) (fun y => (∑ j, g j y) ^ 2) ^ 2 :=
  NSWUGHard.MS.Bonami_pf.main ι Finset.univ D S g hg hS (fun _ => Finset.subset_univ _)
