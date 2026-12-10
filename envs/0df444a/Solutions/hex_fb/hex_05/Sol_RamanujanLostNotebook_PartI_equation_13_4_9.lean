-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_13_4_9
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:33:49.926067+00:00
-- url     : https://prove2.me/submissions/8adb76c6-39ef-4296-8efa-b4d31e90d159

import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_e1.hex_2b.Def_RamanujanLostNotebook_PartI_ch13_ch13Theta
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_13_4_9`

Title: Theta shift identity (13.4.9).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.4, p. 290, eq. (13.4.9).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    ch13Theta (2*m+1) 2 q = 2 * (-1 : ℂ)^(m+1) * ((m+1 : ℤ) : ℂ) * q^(-m*m-m) * ch13Theta 1 1 q := by
  classical
  have hs (n : ℤ) : (-1 : ℂ)^(-n) = (-1 : ℂ)^n := by
    calc
      (-1 : ℂ)^(-n) = ((-1 : ℂ)⁻¹)^n := by rw [inv_zpow, zpow_neg]
      _ = _ := by norm_num
  let f : ℤ → ℂ := fun n => (-1 : ℂ)^n * q^(n*n+n)
  let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ))
  have he (n : ℤ) : e n = -n + -1 := rfl
  have href (n : ℤ) : f (e n) = -f n := by
    rw [he]
    dsimp [f]
    rw [show (-n + -1)*(-n + -1)+(-n + -1) = n*n+n by ring,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hs]
    norm_num <;> ring
  let p : ℤ → ℂ := fun n => ((n : ℂ)-(m : ℂ))*((n : ℂ)-(m : ℂ)-1)
  let g : ℤ → ℂ := fun n => p n * f n
  let b : ℤ → ℂ := fun n => (n : ℂ)*f n
  have hnat (k : ℕ) : Summable (fun n : ℕ => (n : ℝ)^k * ‖q‖^n) := by
    simpa using (summable_norm_pow_mul_geometric_of_norm_lt_one k hq)
  have hbound (n : ℕ) : ‖f (n : ℤ)‖ ≤ ‖q‖^n := by
    have hcast : (n : ℤ)*(n : ℤ)+(n : ℤ) = ((n*n+n : ℕ) : ℤ) := by
      push_cast <;> rfl
    change ‖(-1 : ℂ)^(n : ℤ) * q^((n : ℤ)*(n : ℤ)+(n : ℤ))‖ ≤ _
    rw [hcast]
    simp only [zpow_natCast, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc
      ‖q‖^(n*n+n) = ‖q‖^n * ‖q‖^(n*n) := by rw [pow_add]; ring
      _ ≤ ‖q‖^n := mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) n)
        (pow_le_one₀ (norm_nonneg q) hq.le)
  have hpoly (A B C : ℂ) :
      Summable (fun n : ℤ => (A*(n : ℂ)^2+B*(n : ℂ)+C)*f n) := by
    have hp (z : ℂ) : ‖A*z^2+B*z+C‖ ≤ ‖A‖*‖z‖^2+‖B‖*‖z‖+‖C‖ := by
      calc
        _ ≤ ‖A*z^2+B*z‖+‖C‖ := norm_add_le _ _
        _ ≤ _ := by
          have h := norm_add_le (A*z^2) (B*z)
          simp only [norm_mul, norm_pow] at h
          linarith
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor
    · apply Summable.of_norm_bounded
        (((hnat 2).mul_left ‖A‖).add (((hnat 1).mul_left ‖B‖).add ((hnat 0).mul_left ‖C‖)))
      intro n
      simp only [norm_mul, Int.cast_natCast, pow_zero, pow_one]
      have hp' := hp (n : ℂ)
      rw [Complex.norm_natCast] at hp'
      calc
        _ ≤ (‖A‖*(n : ℝ)^2+‖B‖*(n : ℝ)+‖C‖)*‖q‖^n :=
          mul_le_mul hp' (hbound n) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [← summable_nat_add_iff 1]
      apply Summable.of_norm_bounded
        (((hnat 2).mul_left (‖A‖*4)).add (((hnat 1).mul_left (‖B‖*2)).add
          ((hnat 0).mul_left (‖A‖+‖B‖+‖C‖))))
      intro n
      have hh : f (-(↑(n+1) : ℤ)) = -f (n : ℤ) := by
        have hi : -(↑(n+1) : ℤ) = e (n : ℤ) := by
          rw [he]
          push_cast <;> ring
        rw [hi, href]
      change ‖(A*((-(↑(n+1) : ℤ) : ℤ) : ℂ)^2+
        B*((-(↑(n+1) : ℤ) : ℤ) : ℂ)+C)*f (-(↑(n+1) : ℤ))‖ ≤ _
      rw [hh]
      simp only [norm_mul, norm_neg, Int.cast_neg, Int.cast_natCast, Int.cast_add,
        Int.cast_one, Nat.cast_add, Nat.cast_one, pow_zero, pow_one]
      have ht : ‖-((n : ℂ)+1)‖ = (n : ℝ)+1 := by
        simpa only [norm_neg, Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n+1)
      have hp' := hp (-((n : ℂ)+1))
      rw [ht] at hp'
      calc
        _ ≤ (‖A‖*((n : ℝ)+1)^2+‖B‖*((n : ℝ)+1)+‖C‖)*‖q‖^n :=
          mul_le_mul hp' (hbound n) (norm_nonneg _) (by positivity)
        _ ≤ (‖A‖*4)*((n : ℝ)^2*‖q‖^n) +
            ((‖B‖*2)*((n : ℝ)*‖q‖^n)+(‖A‖+‖B‖+‖C‖)*‖q‖^n) := by
          have hn : (n : ℝ) = 0 ∨ 1 ≤ (n : ℝ) := by
            cases n with
            | zero => left; simp
            | succ n => right; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
          rcases hn with hn | hn
          · rw [hn]; ring_nf <;> exact le_refl _
          · have h1 : 0 ≤ (n : ℝ)*(3*(n : ℝ)-2) :=
              mul_nonneg (by positivity) (by linarith)
            have h2 : 0 ≤ ‖A‖ * ‖q‖^n * ((n : ℝ)*(3*(n : ℝ)-2)) :=
              mul_nonneg (by positivity) h1
            have h3 : 0 ≤ ‖B‖ * ‖q‖^n * (n : ℝ) := by positivity
            nlinarith only [h2, h3]
        _ = _ := by ring
  have hg : Summable g := by
    convert hpoly 1 (-2*(m : ℂ)-1) ((m : ℂ)*((m : ℂ)+1)) using 1
    ext n
    dsimp [g, p]
    ring
  have hb : Summable b := by
    simpa [b] using hpoly 0 1 0
  have hf : Summable f := by simpa using hpoly 0 0 1
  have hge : Summable (fun n => g (e n)) := hg.comp_injective e.injective
  have hfe : (∑' n : ℤ, f n) = 0 := by
    have h : (∑' n : ℤ, f n) = -(∑' n : ℤ, f n) := by
      calc
        _ = ∑' n : ℤ, f (e n) := (e.tsum_eq f).symm
        _ = ∑' n : ℤ, (-f n) := tsum_congr href
        _ = _ := tsum_neg
    linear_combination h / 2
  have hpair : (∑' n : ℤ, g n) = -2*((m : ℂ)+1)*(∑' n : ℤ, b n) := by
    have hpoint (n : ℤ) : g n + g (e n) =
        -4*((m : ℂ)+1)*b n - 2*((m : ℂ)+1)*f n := by
      dsimp [g]
      rw [href]
      simp only [p, b, he, Int.cast_add, Int.cast_neg, Int.cast_one]
      ring
    have h : (∑' n : ℤ, (g n + g (e n))) =
        ∑' n : ℤ, (-4*((m : ℂ)+1)*b n - 2*((m : ℂ)+1)*f n) :=
      tsum_congr hpoint
    have hleft : (∑' n : ℤ, g (e n)) = ∑' n : ℤ, g n :=
      e.tsum_eq g
    have hB : Summable (fun n : ℤ => (-4*((m : ℂ)+1))*b n) :=
      hb.mul_left _
    have hF : Summable (fun n : ℤ => (2*((m : ℂ)+1))*f n) :=
      hf.mul_left _
    rw [hg.tsum_add hge, hleft, hB.tsum_sub hF,
      tsum_mul_left, tsum_mul_left, hfe] at h
    linear_combination h / 2
  unfold ch13Theta
  simp only [ch13Falling, show (2 : ℕ) = 1+1 by rfl, Finset.prod_range_succ,
    Finset.range_one, Finset.prod_singleton, Nat.cast_zero, Nat.cast_one, sub_zero]
  have hsign : (-1 : ℂ)^(m+1) = -((-1 : ℂ)^m) := by
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    norm_num <;> ring
  calc
    _ = ∑' n : ℤ, ((-1 : ℂ)^m*q^(-m*m-m)*g n) := by
      rw [← ((Equiv.addRight (-m)).tsum_eq
        (fun n : ℤ => (-1 : ℂ)^n * ((n : ℂ)*((n-1 : ℤ) : ℂ)) *
          q^(n*n+(2*m+1)*n)))]
      apply tsum_congr
      intro n
      change (-1 : ℂ)^(n + -m) * (((n + -m : ℤ) : ℂ) *
        ((n + -m - 1 : ℤ) : ℂ)) * q^((n + -m)*(n + -m)+(2*m+1)*(n + -m)) = _
      have he' : (n + -m)*(n + -m)+(2*m+1)*(n + -m) = -m*m-m+(n*n+n) := by ring
      rw [he', zpow_add₀ hq0, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hs]
      simp only [g, p, f, Int.cast_add, Int.cast_neg, Int.cast_sub, Int.cast_one]
      ring
    _ = _ := by
      rw [tsum_mul_left, hpair, hsign]
      have hbase : (∑' n : ℤ, (-1 : ℂ)^n*(n : ℂ)*q^(n*n+1*n)) =
          ∑' n : ℤ, b n := by
        apply tsum_congr
        intro n
        simp only [b, f, one_mul]
        ring
      rw [hbase, Int.cast_add, Int.cast_one]
      ring
