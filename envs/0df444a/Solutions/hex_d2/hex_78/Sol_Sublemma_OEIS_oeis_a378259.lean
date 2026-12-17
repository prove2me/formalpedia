-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a378259
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:58:20.847559+00:00
-- url     : https://prove2.me/submissions/f5855c8b-6c14-43a7-8c34-9a66cbd69520

import Mathlib
import Definitions.hex_c6.hex_27.Def_Sublemma_Rem_oeis_a378259

set_option autoImplicit false

open Problem
open PowerSeries

-- Credit: @Aryan-Poonacha. The mod-8 strategy was suggested by @wtho704.
open PowerSeries Problem
noncomputable section
private abbrev red (q : ℕ) := PowerSeries.map (Int.castRingHom (ZMod q))
private lemma red_coeff (q n : ℕ) (B : PowerSeries ℤ) :
    coeff n (red q B) = (↑(coeff n B) : ZMod q) := rfl

variable (B : PowerSeries ℤ) (b0 : constantCoeff B = 0) (b1 : coeff 1 B = 1)

include b0 b1 in
private lemma ratio8 :
    red 8 (scaledRatio B) = red 8 B - C (4 : ZMod 8)*X^2 := by
  ext n
  rw [map_sub, coeff_C_mul, coeff_X_pow, red_coeff, red_coeff]
  simp only [scaledRatio, coeff_mk, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rcases n with _|_|_|n
  · simp [coeff_zero_eq_constantCoeff, b0]
  · simp
  · simp [show Nat.divisors 2 = {1,2} by decide, b1,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    ring
  · simp only [if_neg (by omega : n+3 ≠ 2), mul_zero, sub_zero]
    rw [Finset.sum_eq_single (n+3)]
    · simp
    · intro d hd hne
      obtain ⟨j,hj⟩ := Nat.dvd_of_mem_divisors hd
      have dj : 2 ≤ j := by by_contra! h; interval_cases j <;> simp_all
      have := Nat.mul_le_mul_left d dj
      rw [show n+3-d = 2+(n+3-d-2) by omega, pow_add]
      simp [show (4 : ZMod 8)^2 = 0 by decide]
    · simp

include b1 in
private lemma square8 :
    red 8 (scaledSquareSubstitution B) = X^2 + C (4*(↑(coeff 2 B) : ZMod 8))*X^4 := by
  ext n
  rw [map_add, coeff_C_mul, coeff_X_pow, coeff_X_pow, red_coeff]
  simp only [scaledSquareSubstitution, coeff_mk]
  by_cases h : 0 < n ∧ 2∣n
  · rw [if_pos h]
    obtain ⟨hp,k,rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rcases k with _|_|_|k
    · omega
    · simp [b1]
    · norm_num
    · rw [show k+1+1+1-1=2+k by omega, pow_add]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      simp [show (4:ZMod 8)^2=0 by decide,
        if_neg (by omega : 2*(k+3) ≠ 4)]
  · rw [if_neg h]
    have h2 : n≠2 := by rintro rfl; exact h (by decide)
    have h4 : n≠4 := by rintro rfl; exact h (by decide)
    simp [h2,h4]

open scoped Classical in
private lemma powers (D : PowerSeries (ZMod 2)) (eqn : D+D^2=X) (n : ℕ) (hn : 0<n) :
    coeff n D = if (∃ k : ℕ, n=2^k) then 1 else 0 := by
  classical
  have hfr : PowerSeries.map (frobenius (ZMod 2) 2) (PowerSeries.expand 2 (by decide) D) = D^2 :=
    MvPowerSeries.map_frobenius_expand 2 (by decide)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := congrArg (coeff n) eqn
    rw [map_add, ← hfr, coeff_map, frobenius_def, ZMod.pow_card, PowerSeries.coeff_expand, coeff_X] at e
    rcases eq_or_ne n 1 with rfl | h1
    · simpa [show ∃ k : ℕ, 1=2^k from ⟨0,rfl⟩] using e
    by_cases he : 2∣n
    · obtain ⟨j,rfl⟩ := he
      simp [h1, CharTwo.add_eq_zero] at e
      rw [e, ih j (by omega) (by omega)]
      have ex : (∃ k : ℕ, 2*j=2^k) ↔ ∃ k : ℕ, j=2^k := by
        constructor
        · rintro ⟨_ | k,hk⟩
          · simp at hk
          · exact ⟨k, by simpa [pow_succ', Nat.mul_left_cancel_iff] using hk⟩
        · rintro ⟨k,rfl⟩; exact ⟨k+1, (pow_succ' ..).symm⟩
      simp_rw [ex]
    · have no : ¬∃ k : ℕ,n=2^k := by
        rintro ⟨_ | k,rfl⟩ <;> simp_all [pow_succ]
      simpa [h1, he, no] using e

theorem solution : ∀ B : PowerSeries ℤ, constantCoeff B = 0 → coeff 1 B = 1 →
    B * scaledRatio B = scaledSquareSubstitution B → ∀ n : ℕ, 1 < n →
      ((coeff n B ≡ 2 [ZMOD 4]) ↔ specialIndex n) ∧
        (¬ specialIndex n → (4 : ℤ) ∣ coeff n B) := by
  intro B b0 b1 h n hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h8 := congrArg (red 8) h
  rw [map_mul, ratio8 B b0 b1, square8 B b1] at h8
  -- Reduce the equation modulo 2. Squaring is injective in this power series ring.
  let f := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
  have hf : PowerSeries.map f (red 8 B) = red 2 B := by
    ext j; exact map_intCast f _
  have : CharP (PowerSeries (ZMod 2)) 2 := charP_of_injective_ringHom C_injective 2
  have h2 : red 2 B = X := by
    apply CharTwo.sq_injective
    simpa [hf, show f 4=0 by decide, pow_two] using congrArg (PowerSeries.map f) h8
  -- Write B = X + 2XD coefficientwise over the integers.
  let D := PowerSeries.mk fun j => (coeff (j+1) B - coeff (j+1) X)/2
  have hd : B = X + C (2:ℤ)*(X*D) := by
    ext j
    cases j with
    | zero => simp [coeff_zero_eq_constantCoeff,b0]
    | succ j =>
      rw [map_add,coeff_C_mul,coeff_succ_X_mul,coeff_mk]
      have eq := congrArg (coeff (j+1)) h2
      rw [← PowerSeries.map_X (Int.castRingHom (ZMod 2)),red_coeff,red_coeff] at eq
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp eq
      omega
  have even := congrArg (coeff 2) h2
  rw [red_coeff, coeff_X] at even
  norm_num at even
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp even
  have m8 : 4*(↑(coeff 2 B):ZMod 8)=0 := by rw [hk]; push_cast; ring_nf; rfl
  rw [m8,map_zero,zero_mul,add_zero,hd] at h8
  let R := red 8 D
  have e : (X+2*(X*R))*((X+2*(X*R))-4*X^2)=X^2 := by
    simpa [red, R, map_ofNat] using h8
  have z8 : (8:PowerSeries (ZMod 8))=0 :=
    (map_ofNat C 8).symm.trans (by rw [show (8:ZMod 8)=0 by decide,map_zero])
  -- After substitution, the mod-8 equation gives 4X²(D + D² - X) = 0.
  have he : X^2*(4*(R+R^2-X))=0 := by
    linear_combination (norm := ring_nf) e + (X^3*R)*z8
  have hz : red 2 (D+D^2-X)=0 := by
    ext j
    have hr : red 8 (D+D^2-X)= R+R^2-X := by simp [red,R]
    rw [←hr, ← map_ofNat C 4] at he
    have hj := congrArg (coeff (j+2)) he
    simp only [coeff_X_pow_mul, coeff_C_mul, red_coeff, map_zero] at hj
    have v : ((↑(4*coeff j (D+D^2-X):ℤ)):ZMod 8)=0 := by push_cast; exact hj
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp v
    rw [red_coeff,map_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]
    omega
  have p := powers (red 2 D) (by simpa [red,sub_eq_zero] using hz) i (by omega)
  rw [red_coeff] at p
  have c : coeff (i+1) B=2*coeff i D := by
    rw [hd,map_add,coeff_X,if_neg (by omega),coeff_C_mul,coeff_succ_X_mul,zero_add]
  have eqv : specialIndex (i+1) ↔ ∃ k : ℕ, i=2^k := by simp [specialIndex]
  rw [eqv,c]
  unfold Int.ModEq
  by_cases special : ∃ k : ℕ, i=2^k
  · rw [if_pos special] at p
    have q := (ZMod.intCast_eq_intCast_iff (coeff i D) 1 2).mp (by simpa using p)
    unfold Int.ModEq at q
    simp [special]
    omega
  · rw [if_neg special] at p
    have q := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp p
    simp [special]
    omega
