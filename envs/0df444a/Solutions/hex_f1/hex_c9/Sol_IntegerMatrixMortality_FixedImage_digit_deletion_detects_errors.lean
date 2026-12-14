-- Prove2me | solution 1 for IntegerMatrixMortality.FixedImage.digit_deletion_detects_errors
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:06.421169+00:00
-- url     : https://prove2.me/submissions/586e2c90-3c80-4f16-b653-91c2f6464e0f

import Definitions.hex_fb.hex_9e.Def_IntegerMatrixMortality_FixedImage_ScanInterfaces

set_option autoImplicit false

open IntegerMatrixMortality.FixedImage

theorem solution
    (p : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (e : ℤ) :
      (∀ z, Error p z → Error p (deleteDigit p e z)) ∧
      (∀ z, Valid p z → (Valid p (deleteDigit p e z) ↔ HasResidue p z e)) := by
  have hpZ := Nat.prime_iff_prime_int.mp hp
  have hp0 : p ≠ 0 := by omega
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
  have criterion (z : ProjectivePoint) :
      Valid p (deleteDigit p e z) ↔ HasResidue p z e := by
    cases z with
    | none =>
      simp [deleteDigit, projectiveAction, rationalMatrix, deletionMatrix, Valid, HasResidue]
    | some x =>
      let y := (x - (e : ℚ)) / (p : ℚ)
      have act : deleteDigit p e (some x) = some y := by
        simp [deleteDigit, projectiveAction, rationalMatrix, deletionMatrix, hp0, y,
          sub_eq_add_neg]
      have frac : y = Rat.divInt (x.num - e * x.den) ((p : ℤ) * x.den) := by
        have hd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
        unfold y
        conv_lhs => rw [← Rat.num_div_den x]
        rw [Rat.divInt_eq_div]
        push_cast
        field_simp
      rw [act]
      constructor
      · intro hy
        change ¬ (p : ℤ) ∣ (y.den : ℤ) at hy
        have hd : x.den ∣ y.den := by
          simpa [y, div_mul_cancel₀ _ hpQ] using Rat.mul_den_dvd y (p : ℚ)
        refine ⟨x, rfl, fun h => hy (h.trans (Int.natCast_dvd_natCast.mpr hd)), ?_⟩
        obtain ⟨c, hn, hc⟩ := Rat.num_den_mk
          (mul_ne_zero hpZ.ne_zero (Int.natCast_ne_zero.mpr x.den_ne_zero)) frac
        have hpc : (p : ℤ) ∣ c * (y.den : ℤ) := hc ▸ dvd_mul_right (p : ℤ) (x.den : ℤ)
        rw [hn]
        exact dvd_mul_of_dvd_left ((hpZ.dvd_or_dvd hpc).resolve_right hy) _
      · rintro ⟨u, hu, hx, k, hk⟩
        obtain rfl := Option.some.inj hu
        change ¬ (p : ℤ) ∣ (y.den : ℤ)
        rw [frac, hk, Rat.divInt_mul_left hpZ.ne_zero]
        exact fun h => hx (h.trans (Rat.den_dvd _ _))
  constructor
  · intro z hz hy
    obtain ⟨_, _, hv, _⟩ := (criterion z).mp hy
    exact hz hv
  · exact fun z _ => criterion z
