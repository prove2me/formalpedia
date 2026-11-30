-- Prove2me | solution 1 for Auto.aux_diagonalSquareRoot_scaledBracketBump_two_le_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:22:04.029231+00:00
-- url     : https://prove2.me/submissions/97eb71e1-c158-4eef-9a01-31734a38d63d

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (t x : ℝ) (ht : 0 < t) :
    scaledBracketBump 2 t x ≤ (t⁻¹ + t) * (1 + x ^ 2)⁻¹ := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hinvt : 0 < t⁻¹ := inv_pos.mpr ht
  have hA : 0 < 1 + |t⁻¹ * x| := by positivity
  have hAsq : 0 < (1 + |t⁻¹ * x|) ^ 2 := sq_pos_of_pos hA
  have hB : 0 < 1 + x ^ 2 := by positivity
  have hxsq : x ^ 2 = t ^ 2 * (t⁻¹ * x) ^ 2 := by field_simp [ht0]
  have hBbound : 1 + x ^ 2 ≤ (1 + t ^ 2) * (1 + |t⁻¹ * x|) ^ 2 := by
    have habsSq : |t⁻¹ * x| ^ 2 = (t⁻¹ * x) ^ 2 := sq_abs _
    rw [hxsq]
    nlinarith [sq_nonneg t, abs_nonneg (t⁻¹ * x), habsSq]
  rw [scaledBracketBump]
  rw [show (1 + |t⁻¹ * x|)⁻¹ ^ (2 : ℕ) = 1 / (1 + |t⁻¹ * x|) ^ 2 by field_simp]
  rw [show (1 + x ^ 2)⁻¹ = 1 / (1 + x ^ 2) by field_simp]
  calc
    t⁻¹ * (1 / (1 + |t⁻¹ * x|) ^ 2) = t⁻¹ / (1 + |t⁻¹ * x|) ^ 2 := by ring
    _ ≤ (t⁻¹ + t) / (1 + x ^ 2) := by
      apply (div_le_div_iff₀ hAsq hB).2
      calc
        t⁻¹ * (1 + x ^ 2) ≤ t⁻¹ * ((1 + t ^ 2) * (1 + |t⁻¹ * x|) ^ 2) :=
          mul_le_mul_of_nonneg_left hBbound hinvt.le
        _ = (t⁻¹ + t) * (1 + |t⁻¹ * x|) ^ 2 := by field_simp [ht0]
    _ = (t⁻¹ + t) * (1 / (1 + x ^ 2)) := by ring
end Auto
