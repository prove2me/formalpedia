-- Prove2me | solution 1 for SymBoolFunc.monotone_weight
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:50:58.023779+00:00
-- url     : https://prove2.me/submissions/f4704ebe-e666-4422-a7c5-abb5bd2437a4

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Theorems.hex_aa.hex_60.Thm_SymBoolFunc_bernstein_walsh
import Theorems.hex_85.hex_a4.Thm_SymBoolFunc_monoWeight_antitone_large

section

namespace SymBoolFunc

open Polynomial Finset

theorem sq_norm_eq_re_im (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- The parallelogram identity `eq:parallelogram-identity` at any `z ≠ 1`. -/
theorem parallelogram_identity {n : ℕ} (hn : 0 < n) {z : ℂ} (hz1 : z ≠ 1) :
    ‖1 - z‖ ^ 2 * (1 + ‖xCoord n z‖ ^ 2 / (n : ℝ) ^ 2) = 2 * (1 + ‖z‖ ^ 2) := by
  have hz1' : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have hd : 0 < ‖1 - z‖ := norm_pos_iff.mpr hz1'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : ‖xCoord n z‖ = n * ‖1 + z‖ / ‖1 - z‖ := by
    rw [xCoord, norm_div, norm_mul, Complex.norm_natCast]
  rw [hx]
  field_simp
  rw [sq_norm_eq_re_im, sq_norm_eq_re_im, sq_norm_eq_re_im]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.add_re,
    Complex.add_im]
  ring

theorem norm_xCoord_neg_real {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖xCoord n (-(ρ : ℂ))‖ = n * |1 - ρ| / (1 + ρ) := by
  have h1 : (1 : ℂ) - -(ρ : ℂ) = ((1 + ρ : ℝ) : ℂ) := by push_cast; ring
  have h2 : (1 : ℂ) + -(ρ : ℂ) = ((1 - ρ : ℝ) : ℂ) := by push_cast; ring
  rw [xCoord, h1, h2, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by linarith : (0 : ℝ) < 1 + ρ)]

/-- Bernstein–Walsh in the form `|G(x)| ≤ Γ max(1, |x|/x₀)^D`. -/
theorem norm_eval_le_max {D : ℕ} (G : ℂ[X]) (hG : G.natDegree ≤ D) {Γ x₀ : ℝ} (hx₀ : 0 < x₀)
    (hbound : ∀ x : ℂ, ‖x‖ ≤ x₀ → ‖G.eval x‖ ≤ Γ) (x : ℂ) :
    ‖G.eval x‖ ≤ Γ * max 1 (‖x‖ / x₀) ^ D := by
  have hΓ : 0 ≤ Γ := (norm_nonneg _).trans (hbound 0 (by simpa using hx₀.le))
  rcases le_or_gt ‖x‖ x₀ with h | h
  · have : max 1 (‖x‖ / x₀) = 1 := max_eq_left ((div_le_one hx₀).mpr h)
    rw [this, one_pow, mul_one]; exact hbound x h
  · have hbw := bernstein_walsh G hG 0 hx₀ (Γ := Γ)
      (fun w hw ↦ hbound w (by simpa using hw.le)) (z := x) (by simpa using h.le)
    simp only [sub_zero] at hbw
    refine hbw.trans (mul_le_mul_of_nonneg_left ?_ hΓ)
    exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) _

theorem monoWeight_antitone_small {n D : ℕ} {x₀ : ℝ} (hx₀ : 0 < x₀) {X Y : ℝ} (hX : 0 ≤ X)
    (hXY : X ≤ Y) (hY : Y ≤ x₀) : monoWeight n D x₀ Y ≤ monoWeight n D x₀ X := by
  have hmX : max 1 (X / x₀) = 1 := max_eq_left ((div_le_one hx₀).mpr (hXY.trans hY))
  have hmY : max 1 (Y / x₀) = 1 := max_eq_left ((div_le_one hx₀).mpr hY)
  rw [monoWeight, monoWeight, hmX, hmY, one_pow, mul_one, mul_one]
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ n)
  refine Real.sqrt_le_sqrt ?_
  have : X ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hX hXY 2
  gcongr

theorem monoWeight_antitone {n D : ℕ} (hn : 0 < n) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hx₀n : x₀ ≤ n) (hD : (D : ℝ) ≤ x₀ ^ 2 / (2 * n)) :
    AntitoneOn (monoWeight n D x₀) (Set.Ici 0) := by
  intro X hX Y _ hXY
  rcases le_or_gt Y x₀ with hY | hY
  · exact monoWeight_antitone_small hx₀ hX hXY hY
  rcases le_or_gt x₀ X with hX' | hX'
  · exact monoWeight_antitone_large hn hx₀ hx₀n hD hX' hXY
  exact (monoWeight_antitone_large hn hx₀ hx₀n hD le_rfl hY.le).trans
    (monoWeight_antitone_small hx₀ hX hX'.le le_rfl)

/-- Lemma `lem:monotone-weight`. -/
theorem monotone_weight__sol {n D : ℕ} (hn : 0 < n) (G : ℂ[X]) (hG : G.natDegree ≤ D) {Γ x₀ : ℝ}
    (hx₀ : 0 < x₀) (hx₀n : x₀ ≤ n) (hD : (D : ℝ) ≤ x₀ ^ 2 / (2 * n))
    (hbound : ∀ x : ℂ, ‖x‖ ≤ x₀ → ‖G.eval x‖ ≤ Γ) :
    (∀ z : ℂ, z ≠ 1 → ‖(1 - z) ^ n * G.eval (xCoord n z)‖ ≤
      Γ * Real.sqrt (2 * (1 + ‖z‖ ^ 2)) ^ n * monoWeight n D x₀ ‖xCoord n z‖) ∧
    AntitoneOn (monoWeight n D x₀) (Set.Ici 0) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ ≠ 1 → ∀ z : ℂ, ‖z‖ = ρ →
      ‖(1 - z) ^ n * G.eval (xCoord n z)‖ ≤
        Γ * (1 + ρ) ^ n * max 1 (‖xCoord n (-ρ)‖ / x₀) ^ D) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hΓ : 0 ≤ Γ := (norm_nonneg _).trans (hbound 0 (by simpa using hx₀.le))
  have hmono := monoWeight_antitone hn hx₀ hx₀n hD
  -- `|1 - z|^n = √(2(1+|z|²))^n (√(1+|x|²/n²)^n)⁻¹`
  have hpow : ∀ z : ℂ, z ≠ 1 → ‖1 - z‖ ^ n =
      Real.sqrt (2 * (1 + ‖z‖ ^ 2)) ^ n *
        (Real.sqrt (1 + ‖xCoord n z‖ ^ 2 / (n : ℝ) ^ 2) ^ n)⁻¹ := by
    intro z hz1
    have hp := parallelogram_identity hn hz1
    have hpos : 0 < 1 + ‖xCoord n z‖ ^ 2 / (n : ℝ) ^ 2 := by positivity
    have : ‖1 - z‖ = Real.sqrt (2 * (1 + ‖z‖ ^ 2)) /
        Real.sqrt (1 + ‖xCoord n z‖ ^ 2 / (n : ℝ) ^ 2) := by
      rw [← hp, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _),
        mul_div_assoc, div_self (Real.sqrt_pos.mpr hpos).ne', mul_one]
    rw [this, div_pow, div_eq_mul_inv]
  have part1 : ∀ z : ℂ, z ≠ 1 → ‖(1 - z) ^ n * G.eval (xCoord n z)‖ ≤
      Γ * Real.sqrt (2 * (1 + ‖z‖ ^ 2)) ^ n * monoWeight n D x₀ ‖xCoord n z‖ := by
    intro z hz1
    rw [norm_mul, norm_pow, hpow z hz1, monoWeight]
    have hbw := norm_eval_le_max G hG hx₀ hbound (xCoord n z)
    calc Real.sqrt (2 * (1 + ‖z‖ ^ 2)) ^ n *
          (Real.sqrt (1 + ‖xCoord n z‖ ^ 2 / (n : ℝ) ^ 2) ^ n)⁻¹ * ‖G.eval (xCoord n z)‖
        ≤ Real.sqrt (2 * (1 + ‖z‖ ^ 2)) ^ n *
          (Real.sqrt (1 + ‖xCoord n z‖ ^ 2 / (n : ℝ) ^ 2) ^ n)⁻¹ *
            (Γ * max 1 (‖xCoord n z‖ / x₀) ^ D) :=
          mul_le_mul_of_nonneg_left hbw (by positivity)
      _ = _ := by ring
  refine ⟨part1, hmono, ?_⟩
  intro ρ hρ hρ1 z hz
  have hz1 : z ≠ 1 := by rintro rfl; simp at hz; exact hρ1 hz.symm
  refine (part1 z hz1).trans ?_
  -- `|x(z)| ≥ |x_{-ρ}|`
  have h1z : ‖1 - z‖ ≤ 1 + ρ := (norm_sub_le _ _).trans (by rw [norm_one, hz])
  have hp := parallelogram_identity hn hz1
  rw [hz] at hp
  have hxr := norm_xCoord_neg_real (n := n) hρ.le
  have hxr2 : 1 + ‖xCoord n (-(ρ : ℂ))‖ ^ 2 / (n : ℝ) ^ 2 = 2 * (1 + ρ ^ 2) / (1 + ρ) ^ 2 := by
    rw [hxr, div_pow, mul_pow, sq_abs]; field_simp; ring
  have h1zpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz1))
  have hge : ‖xCoord n (-(ρ : ℂ))‖ ≤ ‖xCoord n z‖ := by
    have e1 : 1 + ‖xCoord n z‖ ^ 2 / (n : ℝ) ^ 2 = 2 * (1 + ρ ^ 2) / ‖1 - z‖ ^ 2 := by
      rw [← hp]; field_simp
    have : 1 + ‖xCoord n (-(ρ : ℂ))‖ ^ 2 / (n : ℝ) ^ 2 ≤ 1 + ‖xCoord n z‖ ^ 2 / (n : ℝ) ^ 2 := by
      rw [e1, hxr2]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ h1zpos.le h1z 2)
    have h2 : ‖xCoord n (-(ρ : ℂ))‖ ^ 2 ≤ ‖xCoord n z‖ ^ 2 := by
      have := sub_le_sub_right this 1
      simp only [add_sub_cancel_left] at this
      exact (div_le_div_iff_of_pos_right (by positivity)).mp this
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  have hW := hmono (Set.mem_Ici.mpr (norm_nonneg _)) (Set.mem_Ici.mpr (norm_nonneg _)) hge
  calc Γ * Real.sqrt (2 * (1 + ‖z‖ ^ 2)) ^ n * monoWeight n D x₀ ‖xCoord n z‖
      ≤ Γ * Real.sqrt (2 * (1 + ‖z‖ ^ 2)) ^ n *
          monoWeight n D x₀ ‖xCoord n (-(ρ : ℂ))‖ :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ = Γ * (1 + ρ) ^ n * max 1 (‖xCoord n (-(ρ : ℂ))‖ / x₀) ^ D := by
        rw [monoWeight, hxr2, hz, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by linarith),
          div_pow, inv_div]
        have : Real.sqrt (2 * (1 + ρ ^ 2)) ^ n > 0 := by positivity
        field_simp

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.monotone_weight__sol := @SymBoolFunc.monotone_weight__sol
