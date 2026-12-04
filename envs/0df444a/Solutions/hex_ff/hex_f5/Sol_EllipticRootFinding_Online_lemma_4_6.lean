-- Prove2me | solution 1 for EllipticRootFinding.Online.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T16:18:28.008188+00:00
-- url     : https://prove2.me/submissions/47837b2b-bf11-472f-b7a2-be53458620cc

import Mathlib

theorem solution (F : Type) [Field F] [Fintype F] (hchar : 3 < ringChar F)
    (β z : Fˣ) (hβ : ¬ IsSquare (β : F)) (γ : ℤ)
    (hγ : 2 * γ ≡ 1 [ZMOD (((Fintype.card F - 1) / 2 ^ padicValNat 2 (Fintype.card F - 1) : ℕ) : ℤ)])
    (j : ℤ) (hj : Odd (orderOf (z * β ^ (-j)))) :
    (IsSquare (z : F) →
      Even j ∧ (((z * β ^ (-j)) ^ γ * β ^ ⌊(j : ℚ) / 2⌋ : Fˣ) : F) ^ 2 = (z : F)) ∧
    (¬ IsSquare (z : F) →
      Odd j ∧ (((z * β ^ (-j)) ^ γ * β ^ ⌊(j : ℚ) / 2⌋ : Fˣ) : F) ^ 2 = (z : F) * (β : F)⁻¹) := by
  classical
  set w := z * β ^ (-j) with hwdef
  set n := Fintype.card F - 1
  set t := n / 2 ^ padicValNat 2 n
  -- the order of `w` divides the odd part `t` of `q - 1`
  have hn : 2 ^ padicValNat 2 n * t = n := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hcard : Fintype.card Fˣ = n := by rw [Fintype.card_units]
  have hord : orderOf w ∣ t := by
    have h1 : orderOf w ∣ 2 ^ padicValNat 2 n * t := by
      rw [hn, ← hcard]; exact orderOf_dvd_card
    exact (Nat.Coprime.pow_right _ (Odd.coprime_two_right hj)).dvd_of_dvd_mul_left h1
  have hw : w ^ (2 * γ) = w := by
    have hdvd : (orderOf w : ℤ) ∣ 2 * γ - 1 :=
      (Int.natCast_dvd_natCast.mpr hord).trans (Int.ModEq.dvd hγ.symm)
    have := (orderOf_dvd_iff_zpow_eq_one).mp hdvd
    rw [zpow_sub, zpow_one, mul_inv_eq_one] at this
    exact this
  have hz : z = w * β ^ j := by simp [hwdef]
  obtain ⟨k, hk⟩ := Int.even_or_odd' j
  have hfl : ⌊(j : ℚ) / 2⌋ = k := by
    have := Rat.floor_intCast_div_natCast j 2
    push_cast at this; rw [this]; omega
  rw [hfl]
  have hsq : (w ^ γ * β ^ k) ^ 2 = w * β ^ (2 * k) := by
    rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]; push_cast
    rw [mul_comm γ, hw, mul_comm k]
  rcases hk with hk | hk
  · have hval : (((w ^ γ * β ^ k : Fˣ) : F)) ^ 2 = (z : F) := by
      rw [← Units.val_pow_eq_pow_val, hsq, hz, hk]
    have hzsq : IsSquare (z : F) := ⟨_, by rw [← hval, sq]⟩
    exact ⟨fun _ => ⟨⟨k, by omega⟩, hval⟩, fun h => (h hzsq).elim⟩
  · have hval : (((w ^ γ * β ^ k : Fˣ) : F)) ^ 2 = (z : F) * (β : F)⁻¹ := by
      rw [← Units.val_pow_eq_pow_val, hsq, hz, hk, ← Units.val_inv_eq_inv_val, ← Units.val_mul]
      congr 1; rw [zpow_add_one]; group
    refine ⟨fun ⟨r, hr⟩ => (hβ ?_).elim, fun _ => ⟨⟨k, hk⟩, hval⟩⟩
    set u := (((w ^ γ * β ^ k : Fˣ) : F))
    have hu : u ≠ 0 := Units.ne_zero _
    refine ⟨r / u, ?_⟩
    have hb : (β : F) ≠ 0 := Units.ne_zero _
    field_simp
    have : u ^ 2 * β = z := by rw [hval]; field_simp
    rw [← this] at hr; linear_combination hr
