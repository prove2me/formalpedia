-- Prove2me | solution 1 for WindTurbineReversalV2.knot_aligned_bin_zero_error
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:13:14.439715+00:00
-- url     : https://prove2.me/submissions/ebd54904-6401-4117-a602-7d3bc2d17abc

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY
import Mathlib.Tactic

open WindTurbineReversalV2

theorem ipos_add_le (x y : Int) : ipos (x + y) ≤ ipos x + ipos y := by
  unfold ipos; split_ifs <;> omega

theorem ipos_mul (w x : Int) (hw : 0 ≤ w) : ipos (w * x) = w * ipos x := by
  unfold ipos
  by_cases hx : 0 ≤ x
  · have : 0 ≤ w * x := mul_nonneg hw hx
    simp [hx, this]
  · have : w * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw (by omega)
    by_cases h0 : 0 ≤ w * x
    · have : w * x = 0 := le_antisymm (by omega) h0
      simp [hx, h0, this]
    · simp [hx, h0]

theorem wSum_congr (w f g : Nat → Int) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    wSum w f n = wSum w g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wSum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem wSum_mono (w f g : Nat → Int) (n : Nat) (hw : ∀ i, i < n → 0 ≤ w i)
    (h : ∀ i, i < n → f i ≤ g i) : wSum w f n ≤ wSum w g n := by
  induction n with
  | zero => simp [wSum]
  | succ n ih =>
    simp only [wSum]
    have := ih (fun i hi => hw i (by omega)) (fun i hi => h i (by omega))
    have := mul_le_mul_of_nonneg_left (h n (by omega)) (hw n (by omega))
    linarith

theorem wSum_zero (w : Nat → Int) (n : Nat) : wSum w (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wSum, ih]

theorem wSum_sub_const (w f : Nat → Int) (c : Int) (n : Nat) :
    wSum w (fun i => f i - c) n = wSum w f n - totW w n * c := by
  induction n with
  | zero => simp [wSum, totW]
  | succ n ih => simp only [wSum, totW, ih]; ring

theorem wSum_const_mul (w f : Nat → Int) (c : Int) (n : Nat) :
    wSum w (fun i => c * f i) n = c * wSum w f n := by
  induction n with
  | zero => simp [wSum]
  | succ n ih => simp only [wSum, ih]; ring

theorem wSum_nonneg (w f : Nat → Int) (n : Nat) (hw : ∀ i, i < n → 0 ≤ w i)
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ wSum w f n := by
  have := wSum_mono w (fun _ => 0) f n hw h
  rwa [wSum_zero] at this

theorem wSum_nonpos (w f : Nat → Int) (n : Nat) (hw : ∀ i, i < n → 0 ≤ w i)
    (h : ∀ i, i < n → f i ≤ 0) : wSum w f n ≤ 0 := by
  have := wSum_mono w f (fun _ => 0) n hw h
  rwa [wSum_zero] at this

theorem solution (w v : Nat → Int) (n : Nat) (l h k : Int)
    (hw : ∀ i, i < n → 0 ≤ w i)
    (hsupp : ∀ i, i < n → l ≤ v i ∧ v i ≤ h)
    (hno_split : k ≤ l ∨ h ≤ k) :
    wSum w (fun i => ipos (v i - k)) n = ipos (wSum w v n - totW w n * k) := by
  rcases hno_split with hk | hk
  · have e : wSum w (fun i => ipos (v i - k)) n = wSum w (fun i => v i - k) n :=
      wSum_congr _ _ _ _ (fun i hi => by have := hsupp i hi; unfold ipos; split_ifs <;> omega)
    rw [e, wSum_sub_const]
    have : 0 ≤ wSum w (fun i => v i - k) n := wSum_nonneg _ _ _ hw (fun i hi => by have := hsupp i hi; omega)
    rw [wSum_sub_const] at this
    unfold ipos; split_ifs <;> omega
  · have e : wSum w (fun i => ipos (v i - k)) n = wSum w (fun _ => 0) n :=
      wSum_congr _ _ _ _ (fun i hi => by have := hsupp i hi; unfold ipos; simp; omega)
    rw [e, wSum_zero]
    have : wSum w (fun i => v i - k) n ≤ 0 := wSum_nonpos _ _ _ hw (fun i hi => by have := hsupp i hi; omega)
    rw [wSum_sub_const] at this
    unfold ipos
    split_ifs with hc
    · omega
    · rfl
