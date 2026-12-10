-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_1_10_2_p01
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:34:12.234217+00:00
-- url     : https://prove2.me/submissions/0d417e19-163c-4479-9351-1bb046189721

import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_1_10_2_p01`

Title: Conjugation of principal square roots.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Lemma 1.10.2, p. 46, unnumbered.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b c d : ℝ) (omega : ℂ) (hw : IsPrimitiveRoot omega 3) (hcut : b ≠ 0 ∨ 0 ≤ a) (h : ch1SquareRoot ((a : ℂ) + (b : ℂ) * omega) = (c : ℂ) + (d : ℂ) * Complex.I) :
    ch1SquareRoot ((a : ℂ) + (b : ℂ) * omega ^ 2) = (c : ℂ) - (d : ℂ) * Complex.I := by
  have hw1 : omega ≠ 1 := by
    intro he
    have hh := hw.pow_ne_one_of_pos_of_lt (l := 1) (by decide) (by decide)
    exact hh (by simp [he])
  have hp : omega ^ 2 + omega + 1 = 0 := by
    have hf : (omega - 1) * (omega ^ 2 + omega + 1) = 0 := by
      calc
        _ = omega ^ 3 - 1 := by ring
        _ = 0 := by rw [hw.pow_eq_one, sub_self]
    exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hw1)
  have hre := congrArg Complex.re hp
  have him := congrArg Complex.im hp
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hre him
  have hi : omega.im ≠ 0 := by
    intro hz
    rw [hz] at hre
    nlinarith [sq_nonneg (omega.re + 1 / 2)]
  have hr : 2 * omega.re + 1 = 0 := by
    have hh : omega.im * (2 * omega.re + 1) = 0 := by
      nlinarith only [him]
    exact (mul_eq_zero.mp hh).resolve_left hi
  have hc : (starRingEnd ℂ) omega = omega ^ 2 := by
    apply Complex.ext
    · simp [pow_two, Complex.mul_re]
      linarith only [hre, hr]
    · simp [pow_two, Complex.mul_im]
      nlinarith only [him]
  let z : ℂ := (a : ℂ) + (b : ℂ) * omega
  have hz : z.arg ≠ Real.pi := by
    intro he
    obtain ⟨hn, hm⟩ := Complex.arg_eq_pi_iff.mp he
    have hm' : b * omega.im = 0 := by
      simpa [z, Complex.mul_im] using hm
    have hb := (mul_eq_zero.mp hm').resolve_right hi
    rcases hcut with hb' | ha
    · exact hb' hb
    · have hn' : a < 0 := by simpa [z, hb] using hn
      linarith
  have hzconj : (starRingEnd ℂ) z = (a : ℂ) + (b : ℂ) * omega ^ 2 := by
    simp [z, map_add, map_mul, hc]
  have hh := Complex.conj_cpow z (1 / 2 : ℂ) hz
  have hh' : (starRingEnd ℂ) z ^ (1 / 2 : ℂ) =
      (starRingEnd ℂ) (z ^ (1 / 2 : ℂ)) := by
    have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := by
      first | exact map_ofNat _ _ | norm_num | simpa only [one_add_one_eq_two] using (map_add (starRingEnd ℂ) 1 1).trans (by simp)
    simpa [htwo] using hh
  change z ^ (1 / 2 : ℂ) = (c : ℂ) + (d : ℂ) * Complex.I at h
  unfold ch1SquareRoot
  rw [← hzconj, hh', h]
  simp [sub_eq_add_neg]
