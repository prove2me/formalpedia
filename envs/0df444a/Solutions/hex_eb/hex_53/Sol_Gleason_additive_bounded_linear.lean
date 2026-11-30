-- Prove2me | solution 1 for Gleason.additive_bounded_linear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:03:21.301251+00:00
-- url     : https://prove2.me/submissions/acbd50a5-7ede-4c65-88c4-e64cd1c1711c

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution (g : ℝ → ℝ) (hadd : ∀ s t : ℝ, g (s + t) = g s + g t)
    {M : ℝ} (hM : ∀ t : ℝ, |t| ≤ 1 → |g t| ≤ M) (x : ℝ) : g x = x * g 1 := by
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, ∀ y, h y = g y - y * g 1 := ⟨_, fun _ => rfl⟩
  have hadd' : ∀ s t : ℝ, h (s + t) = h s + h t := by
    intro s t; rw [hh, hh, hh, hadd s t]; ring
  have hzero : h 0 = 0 := by
    have h0 := hadd' 0 0; rw [add_zero] at h0; linarith
  have hone : h 1 = 0 := by rw [hh]; ring
  have hnat : ∀ (n : ℕ) (y : ℝ), h ((n : ℝ) * y) = (n : ℝ) * h y := by
    intro n
    induction n with
    | zero => intro y; simp [hzero]
    | succ k ih =>
      intro y
      have hstep : ((k + 1 : ℕ) : ℝ) * y = (k : ℝ) * y + y := by push_cast; ring
      rw [hstep, hadd', ih]; push_cast; ring
  have hneg : ∀ y : ℝ, h (-y) = - h y := by
    intro y
    have hy := hadd' y (-y)
    rw [add_neg_cancel, hzero] at hy
    linarith
  have hnatz : ∀ n : ℕ, h ((n : ℝ)) = 0 := by
    intro n
    have hn := hnat n 1
    rw [mul_one, hone, mul_zero] at hn
    exact hn
  have hint : ∀ m : ℤ, h ((m : ℝ)) = 0 := by
    intro m
    obtain ⟨n, hn⟩ : ∃ n : ℕ, m = n ∨ m = -(n : ℤ) := ⟨m.natAbs, by omega⟩
    rcases hn with hn | hn
    · subst hn; exact_mod_cast hnatz n
    · subst hn
      have hcast : (((-(n : ℤ)) : ℤ) : ℝ) = -((n : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, hneg, hnatz n, neg_zero]
  have hM' : ∀ y : ℝ, |y| ≤ 1 → |h y| ≤ M + |g 1| := by
    intro y hy
    have h1 : |h y| ≤ |g y| + |y * g 1| := by
      rw [hh]
      have hg1 := le_abs_self (g y)
      have hg2 := neg_abs_le (g y)
      have hy1 := le_abs_self (y * g 1)
      have hy2 := neg_abs_le (y * g 1)
      rw [abs_le]
      constructor <;> linarith
    have h2 : |y * g 1| ≤ |g 1| := by
      rw [abs_mul]
      nlinarith [abs_nonneg (g 1), abs_nonneg y]
    linarith [hM y hy]
  have hsq : ∀ n : ℕ, 0 < n → |h x| ≤ (M + |g 1|) / n := by
    intro n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hr0 : 0 ≤ (n : ℝ) * x - ((⌊(n : ℝ) * x⌋ : ℤ) : ℝ) := sub_nonneg.mpr (Int.floor_le _)
    have hr1 : (n : ℝ) * x - ((⌊(n : ℝ) * x⌋ : ℤ) : ℝ) < 1 := by
      have hlt := Int.lt_floor_add_one ((n : ℝ) * x)
      linarith
    have hsplit : h ((n : ℝ) * x - ((⌊(n : ℝ) * x⌋ : ℤ) : ℝ)) = (n : ℝ) * h x := by
      have hs := hadd' ((n : ℝ) * x - ((⌊(n : ℝ) * x⌋ : ℤ) : ℝ)) (((⌊(n : ℝ) * x⌋ : ℤ) : ℝ))
      have heq : (n : ℝ) * x - ((⌊(n : ℝ) * x⌋ : ℤ) : ℝ) + ((⌊(n : ℝ) * x⌋ : ℤ) : ℝ)
          = (n : ℝ) * x := by ring
      rw [heq, hint, add_zero] at hs
      rw [← hs, hnat n x]
    have habs : |h ((n : ℝ) * x - ((⌊(n : ℝ) * x⌋ : ℤ) : ℝ))| ≤ M + |g 1| :=
      hM' _ (by rw [abs_of_nonneg hr0]; linarith)
    rw [hsplit, abs_mul, abs_of_pos hn0] at habs
    rw [le_div_iff₀ hn0]
    linarith
  have hMnn : (0:ℝ) ≤ M := le_trans (abs_nonneg (g 0)) (hM 0 (by norm_num))
  have hx0 : h x = 0 := by
    by_contra hne
    have hpos : 0 < |h x| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt ((M + |g 1|) / |h x|)
    have hq : (0:ℝ) ≤ (M + |g 1|) / |h x| := by positivity
    have hnpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · exfalso; rw [Nat.cast_zero] at hn; linarith
      · exact hp
    have hn0 : (0:ℝ) < n := by exact_mod_cast hnpos
    have hb := hsq n hnpos
    rw [div_lt_iff₀ hpos] at hn
    rw [le_div_iff₀ hn0] at hb
    nlinarith
  rw [hh] at hx0
  linarith
end Gleason
