-- Prove2me | solution 1 for UnitaryProducts.Prose.scalar_corrector_resonant_moment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:15:33.409351+00:00
-- url     : https://prove2.me/submissions/cb34a30d-4500-473f-a535-d8279012b835

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
public import Theorems.hex_8a.hex_ea.Thm_UnitaryProducts_Prose_scalar_corrector_centered_moment

set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {m : ℤ} (hm : m ≠ 0) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2),
      (t : ℂ) * Complex.exp (I * (2 * π * m : ℝ) * (t : ℂ))) =
      -I * (-1 : ℂ)^m / (2 * π * m : ℝ) := by
  have hx : (2 * π * m : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero)
    (Int.cast_ne_zero.mpr hm)
  have he : Complex.exp (I * (2 * π * m : ℝ) / 2) = (-1 : ℂ)^m := by
    rw [show I * (2 * π * m : ℝ) / 2 = ((m : ℂ) * π) * I by push_cast; ring,
      Complex.exp_mul_I]
    have hs : Complex.sin ((m : ℂ) * π) = 0 := by
      exact_mod_cast Real.sin_int_mul_pi m
    have hc : Complex.cos ((m : ℂ) * π) = (-1 : ℂ)^m := by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
        Real.cos_int_mul_pi, Complex.ofReal_zpow]
      norm_num
    rw [hs, hc, zero_mul, add_zero]
  have hen : Complex.exp (-(I * (2 * π * m : ℝ) / 2)) = (-1 : ℂ)^m := by
    rw [Complex.exp_neg, he, ← inv_zpow, inv_neg, inv_one]
  rw [scalar_corrector_centered_moment hx, he, hen]
  have hxC : ((2 * π * m : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  field_simp
  ring_nf
  simp only [I_sq]
  ring
end UnitaryProducts.Prose
