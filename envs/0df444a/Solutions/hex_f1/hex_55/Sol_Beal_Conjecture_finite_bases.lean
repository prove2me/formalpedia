-- Prove2me | solution 1 for Beal_Conjecture_finite_bases
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-10T17:41:54.748346+00:00
-- url     : https://prove2.me/submissions/21f24cea-4809-4146-a14e-caec69bf2f50
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_49.hex_b9.Thm_ABC_Conjecture__49b98b
import Theorems.hex_41.hex_e6.Thm_FamousTheorems_fermat_last_theorem_three

open scoped BigOperators

noncomputable section

namespace BealFinite

private lemma rad_le_self (n : ℕ) (hn : 0 < n) : radicalDM n ≤ n := by
  exact Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
private lemma rad_three_le (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    radicalDM (a*b*c) ≤ a*b*c := rad_le_self (a*b*c) (mul_pos (mul_pos ha hb) hc)
private lemma rad_pow_eq (a b c p q r : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    radicalDM (a^p * b^q * c^r) = radicalDM (a*b*c) := by
  unfold radicalDM
  rw [Nat.primeFactors_mul (mul_ne_zero (pow_ne_zero p (ne_of_gt ha)) (pow_ne_zero q (ne_of_gt hb))) (pow_ne_zero r (ne_of_gt hc))]
  rw [Nat.primeFactors_mul (pow_ne_zero p (ne_of_gt ha)) (pow_ne_zero q (ne_of_gt hb))]
  rw [Nat.primeFactors_pow a hp, Nat.primeFactors_pow b hq, Nat.primeFactors_pow c hr]
  have hab := Nat.primeFactors_mul (ne_of_gt ha) (ne_of_gt hb)
  have habc := Nat.primeFactors_mul (mul_ne_zero (ne_of_gt ha) (ne_of_gt hb)) (ne_of_gt hc)
  rw [habc, hab]

private lemma gcd3_pow {a b c : ℕ} {p_ q_ r_ : ℕ}
    (h : Nat.gcd a (Nat.gcd b c) = 1) :
    Nat.gcd (a^p_) (Nat.gcd (b^q_) (c^r_)) = 1 := by
  apply Nat.coprime_iff_gcd_eq_one.mp
  by_contra hne
  obtain ⟨ℓ, hℓprime, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
  have hℓap : ℓ ∣ a^p_ := hℓdvd.trans (Nat.gcd_dvd_left (a^p_) (Nat.gcd (b^q_) (c^r_)))
  have hℓgcd : ℓ ∣ Nat.gcd (b^q_) (c^r_) := hℓdvd.trans (Nat.gcd_dvd_right (a^p_) (Nat.gcd (b^q_) (c^r_)))
  have hℓbq : ℓ ∣ b^q_ := hℓgcd.trans (Nat.gcd_dvd_left (b^q_) (c^r_))
  have hℓcr : ℓ ∣ c^r_ := hℓgcd.trans (Nat.gcd_dvd_right (b^q_) (c^r_))
  have hℓa : ℓ ∣ a := hℓprime.dvd_of_dvd_pow hℓap
  have hℓb : ℓ ∣ b := hℓprime.dvd_of_dvd_pow hℓbq
  have hℓc : ℓ ∣ c := hℓprime.dvd_of_dvd_pow hℓcr
  have hℓg3 : ℓ ∣ Nat.gcd a (Nat.gcd b c) := Nat.dvd_gcd hℓa (Nat.dvd_gcd hℓb hℓc)
  rw [h] at hℓg3
  exact hℓprime.not_dvd_one hℓg3

private lemma pairwise_from_gcd3_pow_nat {a b c : ℕ} {p q r : ℕ}
    (heq : a^p + b^q = c^r)
    (hgcd : Nat.gcd (a^p) (Nat.gcd (b^q) (c^r)) = 1) :
    Nat.Coprime (a^p) (b^q) ∧ Nat.Coprime (b^q) (c^r) ∧ Nat.Coprime (a^p) (c^r) := by
  let A := a^p
  let B := b^q
  let C := c^r
  have hABC : Nat.gcd A (Nat.gcd B C) = 1 := hgcd
  have hAB : Nat.Coprime A B := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨ℓ, hℓprime, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
    have hℓA : ℓ ∣ A := hℓdvd.trans (Nat.gcd_dvd_left A B)
    have hℓB : ℓ ∣ B := hℓdvd.trans (Nat.gcd_dvd_right A B)
    have hℓC : ℓ ∣ C := by
      change ℓ ∣ c^r
      rw [← heq]
      exact dvd_add (by simpa [A] using hℓA) (by simpa [B] using hℓB)
    have hℓg3 : ℓ ∣ Nat.gcd A (Nat.gcd B C) := Nat.dvd_gcd hℓA (Nat.dvd_gcd hℓB hℓC)
    rw [hABC] at hℓg3
    exact hℓprime.not_dvd_one hℓg3
  have hBC : Nat.Coprime B C := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨ℓ, hℓprime, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
    have hℓB : ℓ ∣ B := hℓdvd.trans (Nat.gcd_dvd_left B C)
    have hℓC : ℓ ∣ C := hℓdvd.trans (Nat.gcd_dvd_right B C)
    have hℓA : ℓ ∣ A := by
      have hsum : ℓ ∣ a^p + b^q := by rw [heq]; simpa [C] using hℓC
      have hB' : ℓ ∣ b^q := by simpa [B] using hℓB
      have hA' : ℓ ∣ a^p := (Nat.dvd_add_iff_left hB').mpr hsum
      simpa [A] using hA'
    have hℓg3 : ℓ ∣ Nat.gcd A (Nat.gcd B C) := Nat.dvd_gcd hℓA (Nat.dvd_gcd hℓB hℓC)
    rw [hABC] at hℓg3
    exact hℓprime.not_dvd_one hℓg3
  have hAC : Nat.Coprime A C := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨ℓ, hℓprime, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
    have hℓA : ℓ ∣ A := hℓdvd.trans (Nat.gcd_dvd_left A C)
    have hℓC : ℓ ∣ C := hℓdvd.trans (Nat.gcd_dvd_right A C)
    have hℓB : ℓ ∣ B := by
      have hsum : ℓ ∣ a^p + b^q := by rw [heq]; simpa [C] using hℓC
      have hA' : ℓ ∣ a^p := by simpa [A] using hℓA
      have hB' : ℓ ∣ b^q := (Nat.dvd_add_iff_right hA').mpr hsum
      simpa [B] using hB'
    have hℓg3 : ℓ ∣ Nat.gcd A (Nat.gcd B C) := Nat.dvd_gcd hℓA (Nat.dvd_gcd hℓB hℓC)
    rw [hABC] at hℓg3
    exact hℓprime.not_dvd_one hℓg3
  exact ⟨hAB, hBC, hAC⟩

private lemma rad_le_Msigma (a b c p q r M : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hMpos : 0 < M)
    (haM : a^p ≤ M) (hbM : b^q ≤ M) (hcM : c^r ≤ M) :
    (radicalDM (a^p * b^q * c^r) : ℝ) ≤ (M:ℝ) ^ ((1:ℝ)/p + 1/q + 1/r) := by
  have hradeq := rad_pow_eq a b c p q r ha hb hc (ne_of_gt hp) (ne_of_gt hq) (ne_of_gt hr)
  rw [hradeq]
  have hMposR : 0 < (M:ℝ) := by exact_mod_cast hMpos
  have hrnat : (radicalDM (a*b*c) : ℝ) ≤ (a*b*c : ℕ) := by exact_mod_cast rad_three_le a b c ha hb hc
  have ha_le : (a:ℝ) ≤ (M:ℝ)^((1:ℝ)/p) := by
    have hpa : (a:ℝ)^(p:ℝ) ≤ (M:ℝ) := by rw [Real.rpow_natCast, ← Nat.cast_pow]; exact_mod_cast haM
    have hz : 0 < (p:ℝ) := by exact_mod_cast hp
    have hiff := Real.le_rpow_inv_iff_of_pos (by positivity : 0 ≤ (a:ℝ)) (by positivity : 0 ≤ (M:ℝ)) hz
    have hinv : (1:ℝ)/p = (p:ℝ)⁻¹ := by field_simp
    rw [hinv]; exact hiff.mpr hpa
  have hb_le : (b:ℝ) ≤ (M:ℝ)^((1:ℝ)/q) := by
    have hqb : (b:ℝ)^(q:ℝ) ≤ (M:ℝ) := by rw [Real.rpow_natCast, ← Nat.cast_pow]; exact_mod_cast hbM
    have hz : 0 < (q:ℝ) := by exact_mod_cast hq
    have hiff := Real.le_rpow_inv_iff_of_pos (by positivity : 0 ≤ (b:ℝ)) (by positivity : 0 ≤ (M:ℝ)) hz
    have hinv : (1:ℝ)/q = (q:ℝ)⁻¹ := by field_simp
    rw [hinv]; exact hiff.mpr hqb
  have hc_le : (c:ℝ) ≤ (M:ℝ)^((1:ℝ)/r) := by
    have hrc : (c:ℝ)^(r:ℝ) ≤ (M:ℝ) := by rw [Real.rpow_natCast, ← Nat.cast_pow]; exact_mod_cast hcM
    have hz : 0 < (r:ℝ) := by exact_mod_cast hr
    have hiff := Real.le_rpow_inv_iff_of_pos (by positivity : 0 ≤ (c:ℝ)) (by positivity : 0 ≤ (M:ℝ)) hz
    have hinv : (1:ℝ)/r = (r:ℝ)⁻¹ := by field_simp
    rw [hinv]; exact hiff.mpr hrc
  have habc_le : (a*b*c : ℕ) ≤ (M:ℝ)^((1:ℝ)/p+1/q+1/r) := by
    rw [Nat.cast_mul, Nat.cast_mul]
    calc
      (a:ℝ)*(b:ℝ)*(c:ℝ) ≤ (M:ℝ)^((1:ℝ)/p)*(M:ℝ)^((1:ℝ)/q)*(M:ℝ)^((1:ℝ)/r) := by gcongr
      _ = (M:ℝ)^((1:ℝ)/p+1/q+1/r) := by rw [← Real.rpow_add hMposR, ← Real.rpow_add hMposR]
  exact hrnat.trans habc_le

private lemma clamp (rad M σ ε : ℝ) (hM : 1 < M) (hrad0 : 0 ≤ rad)
    (hrad : rad ≤ M ^ σ) (hσeps : σ * (1+ε) < 1) (hε : 0 < ε) : rad ^ (1+ε) < M := by
  have h1pe : 0 < 1 + ε := by linarith
  calc
    rad ^ (1+ε) ≤ (M ^ σ) ^ (1+ε) := Real.rpow_le_rpow hrad0 hrad (le_of_lt h1pe)
    _ = M ^ (σ * (1+ε)) := by rw [← Real.rpow_mul (by positivity : 0 ≤ M)]
    _ < M ^ 1 := Real.rpow_lt_rpow_of_exponent_lt hM hσeps
    _ = M := Real.rpow_one M

private lemma proj_finite {S : Set (ℕ × ℕ × ℕ)} (hS : S.Finite) :
    {n : ℕ | ∃ t ∈ S, n = t.1 ∨ n = t.2.1 ∨ n = t.2.2}.Finite := by
  let f1 : (ℕ × ℕ × ℕ) → ℕ := fun t => t.1
  let f2 : (ℕ × ℕ × ℕ) → ℕ := fun t => t.2.1
  let f3 : (ℕ × ℕ × ℕ) → ℕ := fun t => t.2.2
  have hU : (f1 '' S ∪ f2 '' S ∪ f3 '' S : Set ℕ).Finite := ((hS.image f1).union (hS.image f2)).union (hS.image f3)
  convert hU using 1
  ext n
  simp only [f1, f2, f3, Set.mem_setOf_eq, Set.mem_union, Set.mem_image]
  constructor
  · intro hn
    rcases hn with ⟨⟨x, y, z⟩, ht, hn⟩
    rcases hn with hn1 | hn2 | hn3
    · exact Or.inl (Or.inl ⟨(x, y, z), ht, hn1.symm⟩)
    · exact Or.inl (Or.inr ⟨(x, y, z), ht, hn2.symm⟩)
    · exact Or.inr ⟨(x, y, z), ht, hn3.symm⟩
  · intro hn
    rcases hn with hn | hn
    · rcases hn with hn | hn
      · rcases hn with ⟨⟨x, y, z⟩, ht, heq⟩; exact ⟨(x,y,z), ht, Or.inl heq.symm⟩
      · rcases hn with ⟨⟨x, y, z⟩, ht, heq⟩; exact ⟨(x,y,z), ht, Or.inr (Or.inl heq.symm)⟩
    · rcases hn with ⟨⟨x, y, z⟩, ht, heq⟩; exact ⟨(x,y,z), ht, Or.inr (Or.inr heq.symm)⟩

private lemma triples_of_finite {S : Set ℕ} (hS : S.Finite) :
    {t : ℕ × ℕ × ℕ | t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S}.Finite := by
  have h1 : (S ×ˢ (S ×ˢ S) : Set (ℕ × (ℕ × ℕ))).Finite := hS.prod (hS.prod hS)
  convert h1 using 1
  ext t; simp

private lemma sigma_le_11_12 (x y z : ℕ) (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z)
    (hnot : ¬(x = 3 ∧ y = 3 ∧ z = 3)) : (1 : ℚ)/x + 1/y + 1/z ≤ 11/12 := by
  have hx0 : (0 : ℚ) < x := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) hx)
  have hy0 : (0 : ℚ) < y := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) hy)
  have hz0 : (0 : ℚ) < z := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) hz)
  have hge4 : 4 ≤ x ∨ 4 ≤ y ∨ 4 ≤ z := by omega
  have hxinv : (1 : ℚ)/x ≤ 1/3 := by
    exact one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 3) (by exact_mod_cast hx)
  have hyinv : (1 : ℚ)/y ≤ 1/3 := by
    exact one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 3) (by exact_mod_cast hy)
  have hzinv : (1 : ℚ)/z ≤ 1/3 := by
    exact one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 3) (by exact_mod_cast hz)
  rcases hge4 with hx4 | hy4 | hz4
  · have hxinv4 : (1 : ℚ)/x ≤ 1/4 := by
      exact one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 4) (by exact_mod_cast hx4)
    linarith
  · have hyinv4 : (1 : ℚ)/y ≤ 1/4 := by
      exact one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 4) (by exact_mod_cast hy4)
    linarith
  · have hzinv4 : (1 : ℚ)/z ≤ 1/4 := by
      exact one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 4) (by exact_mod_cast hz4)
    linarith

theorem beal_finite_gcd3 :
    {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
       (∃ x y z : ℕ, 3 ≤ x ∧ 3 ≤ y ∧ 3 ≤ z ∧ t.1 ^ x + t.2.1 ^ y = t.2.2 ^ z) ∧
       Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2 = 1}.Finite := by
  classical
  let ε : ℝ := (1 : ℝ) / 12
  have hε : 0 < ε := by norm_num [ε]
  let S := {abc : ℕ × ℕ × ℕ |
        0 < abc.1 ∧ 0 < abc.2.1 ∧ 0 < abc.2.2 ∧
        ({abc.1, abc.2.1, abc.2.2} : Set ℕ).Pairwise Nat.Coprime ∧
        abc.1 + abc.2.1 = abc.2.2 ∧
        (radicalDM (abc.1 * abc.2.1 * abc.2.2) : ℝ) ^ (1 + ε) < abc.2.2}
  have hSfinite : S.Finite := ABC_Conjecture ε hε
  let P := {n : ℕ | ∃ t ∈ S, n = t.1 ∨ n = t.2.1 ∨ n = t.2.2}
  have hPfinite : P.Finite := proj_finite hSfinite
  obtain ⟨N, hN⟩ := hPfinite.bddAbove.exists_ge 0
  let Box := {t : ℕ × ℕ × ℕ | t.1 ≤ N ∧ t.2.1 ≤ N ∧ t.2.2 ≤ N}
  have hBox : Box.Finite := by
    have hIic : (Set.Iic N : Set ℕ).Finite := Set.finite_Iic N
    simpa [Box] using triples_of_finite hIic
  apply hBox.subset
  intro t ht
  rcases ht with ⟨ha, hb, hc, ⟨x, y, z, hx, hy, hz, heq⟩, hgcd3⟩
  by_cases h333 : x = 3 ∧ y = 3 ∧ z = 3
  · rcases h333 with ⟨rfl, rfl, rfl⟩
    exfalso
    exact FamousTheorems.fermat_last_theorem_three t.1 t.2.1 t.2.2
      (ne_of_gt ha) (ne_of_gt hb) (ne_of_gt hc) heq
  · have hσq : (1 : ℚ)/x + 1/y + 1/z ≤ 11/12 := sigma_le_11_12 x y z hx hy hz h333
    let σ : ℝ := (1 : ℝ)/x + 1/y + 1/z
    have hcast : (((1 : ℚ)/x + 1/y + 1/z : ℚ) : ℝ) = (1 : ℝ)/x + 1/y + 1/z := by
      norm_num
    have hσqR : (((1 : ℚ)/x + 1/y + 1/z : ℚ) : ℝ) ≤ (11 : ℝ)/12 := by
      have h : (((1 : ℚ)/x + 1/y + 1/z : ℚ) : ℝ) ≤ (((11 : ℚ)/12 : ℚ) : ℝ) := by
        exact_mod_cast hσq
      convert h using 1 <;> norm_num
    have hσle : σ ≤ (11 : ℝ)/12 := by
      dsimp [σ]
      rw [← hcast]
      exact hσqR
    have hσnonneg : 0 ≤ σ := by dsimp [σ]; positivity
    have hσeps : σ * (1 + ε) < 1 := by
      have hmul : σ * (1 + ε) ≤ ((11 : ℝ)/12) * (13/12) := by
        have h1e : 1 + ε = (13 : ℝ)/12 := by norm_num [ε]
        rw [h1e]
        exact mul_le_mul hσle (le_refl _) (by norm_num : 0 ≤ (13 : ℝ)/12) (by norm_num : 0 ≤ (11 : ℝ)/12)
      norm_num at hmul ⊢
      linarith
    have hx0 : 0 < x := by omega
    have hy0 : 0 < y := by omega
    have hz0 : 0 < z := by omega
    have hgcd3' : Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1 := by
      rw [← Nat.gcd_assoc]
      exact hgcd3
    have hgcdpow : Nat.gcd (t.1^x) (Nat.gcd (t.2.1^y) (t.2.2^z)) = 1 := by
      exact gcd3_pow hgcd3'
    have hpw := pairwise_from_gcd3_pow_nat heq hgcdpow
    let A := t.1^x
    let B := t.2.1^y
    let C := t.2.2^z
    have hApos : 0 < A := by dsimp [A]; positivity
    have hBpos : 0 < B := by dsimp [B]; positivity
    have hCpos : 0 < C := by dsimp [C]; positivity
    have hsum : A + B = C := by simpa [A, B, C] using heq
    have hC1 : 1 < C := by omega
    have hrad_le : (radicalDM (A * B * C) : ℝ) ≤ (C : ℝ) ^ σ := by
      have hperm : A * B * C = t.1^x * t.2.1^y * t.2.2^z := by rfl
      rw [hperm]
      simpa [σ] using rad_le_Msigma t.1 t.2.1 t.2.2 x y z C ha hb hc hx0 hy0 hz0 hCpos
        (by dsimp [A, C]; omega) (by dsimp [B, C]; omega) (by rfl)
    have hradlt : (radicalDM (A * B * C) : ℝ) ^ (1 + ε) < (C : ℝ) := by
      exact clamp (radicalDM (A * B * C) : ℝ) (C : ℝ) σ ε
        (by exact_mod_cast hC1) (by positivity) hrad_le hσeps hε
    have hmemS : (A, B, C) ∈ S := by
      refine ⟨hApos, hBpos, hCpos, ?_, hsum, hradlt⟩
      intro u hu v hv hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals try contradiction
      · exact hpw.1
      · exact hpw.2.2
      · exact hpw.1.symm
      · exact hpw.2.1
      · exact hpw.2.2.symm
      · exact hpw.2.1.symm
    have hAinP : A ∈ P := ⟨(A, B, C), hmemS, Or.inl rfl⟩
    have hBinP : B ∈ P := ⟨(A, B, C), hmemS, Or.inr (Or.inl rfl)⟩
    have hCinP : C ∈ P := ⟨(A, B, C), hmemS, Or.inr (Or.inr rfl)⟩
    have hAleN : t.1 ≤ N := by
      have hle : t.1 ≤ A := by
        dsimp [A]
        calc
          t.1 = t.1 ^ 1 := by simp
          _ ≤ t.1 ^ x := pow_le_pow_right₀ (by omega : 1 ≤ t.1) (by omega : 1 ≤ x)
      exact hle.trans (hN.2 A hAinP)
    have hBleN : t.2.1 ≤ N := by
      have hle : t.2.1 ≤ B := by
        dsimp [B]
        calc
          t.2.1 = t.2.1 ^ 1 := by simp
          _ ≤ t.2.1 ^ y := pow_le_pow_right₀ (by omega : 1 ≤ t.2.1) (by omega : 1 ≤ y)
      exact hle.trans (hN.2 B hBinP)
    have hCleN : t.2.2 ≤ N := by
      have hle : t.2.2 ≤ C := by
        dsimp [C]
        calc
          t.2.2 = t.2.2 ^ 1 := by simp
          _ ≤ t.2.2 ^ z := pow_le_pow_right₀ (by omega : 1 ≤ t.2.2) (by omega : 1 ≤ z)
      exact hle.trans (hN.2 C hCinP)
    exact ⟨hAleN, hBleN, hCleN⟩

end BealFinite

open BealFinite

theorem solution :
  {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
     (∃ x y z : ℕ, 2 < x ∧ 2 < y ∧ 2 < z ∧ t.1 ^ x + t.2.1 ^ y = t.2.2 ^ z) ∧
     Finset.gcd ({t.1, t.2.1, t.2.2} : Finset ℕ) id = 1}.Finite := by
  simpa only [show ∀ a b c : ℕ, Finset.gcd ({a,b,c} : Finset ℕ) id = Nat.gcd (Nat.gcd a b) c by
    intro a b c
    rw [Finset.gcd_insert, Finset.gcd_insert, Finset.gcd_singleton]
    simp only [id_eq]
    rw [show normalize (c : ℕ) = c by simp [normalize]]
    exact (Nat.gcd_assoc a b c).symm, Nat.lt_iff_add_one_le] using BealFinite.beal_finite_gcd3

