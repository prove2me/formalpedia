-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_one_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:22:18.979152+00:00
-- url     : https://prove2.me/submissions/9e093a3c-dac0-44cd-87b0-a62666973a24

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6e.hex_ae.Thm_Auto_aux_standardBumpBaseDensity_nonneg
public import Theorems.hex_61.hex_14.Thm_Auto_aux_standardBumpBaseDensity_le_one
public import Theorems.hex_13.hex_b8.Thm_Auto_aux_standardBumpBaseDensity_integrable
public import Theorems.hex_cf.hex_eb.Thm_Auto_aux_standardBump_primitive_lipschitz
public import Theorems.hex_54.hex_43.Thm_Auto_aux_standardBumpFiniteDensity_one_eq_primitive

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x y : ℝ) :
    |aux_standardBumpFiniteDensity 1 x - aux_standardBumpFiniteDensity 1 y| ≤
      (8 : ℝ) * |x - y| := by
  have hp := aux_standardBump_primitive_lipschitz aux_standardBumpBaseDensity
    aux_standardBumpBaseDensity_integrable aux_standardBumpBaseDensity_nonneg
    aux_standardBumpBaseDensity_le_one
  rw [aux_standardBumpFiniteDensity_one_eq_primitive,
    aux_standardBumpFiniteDensity_one_eq_primitive]
  have hplus :
      |(∫ t : ℝ in 0..x + aux_standardBumpRadius 0, aux_standardBumpBaseDensity t) -
        ∫ t : ℝ in 0..y + aux_standardBumpRadius 0, aux_standardBumpBaseDensity t| ≤
        |x - y| := by
    convert hp (x + aux_standardBumpRadius 0) (y + aux_standardBumpRadius 0) using 1; ring_nf
  have hminus :
      |(∫ t : ℝ in 0..x - aux_standardBumpRadius 0, aux_standardBumpBaseDensity t) -
        ∫ t : ℝ in 0..y - aux_standardBumpRadius 0, aux_standardBumpBaseDensity t| ≤
        |x - y| := by
    convert hp (x - aux_standardBumpRadius 0) (y - aux_standardBumpRadius 0) using 1; ring_nf
  have hrad : aux_standardBumpRadius 0 = 1 / 8 := by
    norm_num [aux_standardBumpRadius]
  rw [hrad] at hplus hminus ⊢
  have habs : |((∫ t : ℝ in 0..x + 1 / 8, aux_standardBumpBaseDensity t) -
      ∫ t : ℝ in 0..x - 1 / 8, aux_standardBumpBaseDensity t) -
      ((∫ t : ℝ in 0..y + 1 / 8, aux_standardBumpBaseDensity t) -
        ∫ t : ℝ in 0..y - 1 / 8, aux_standardBumpBaseDensity t)| ≤
        |x - y| + |x - y| := by
    rw [show ((∫ t : ℝ in 0..x + 1 / 8, aux_standardBumpBaseDensity t) -
      ∫ t : ℝ in 0..x - 1 / 8, aux_standardBumpBaseDensity t) -
      ((∫ t : ℝ in 0..y + 1 / 8, aux_standardBumpBaseDensity t) -
        ∫ t : ℝ in 0..y - 1 / 8, aux_standardBumpBaseDensity t) =
      ((∫ t : ℝ in 0..x + 1 / 8, aux_standardBumpBaseDensity t) -
        ∫ t : ℝ in 0..y + 1 / 8, aux_standardBumpBaseDensity t) -
      ((∫ t : ℝ in 0..x - 1 / 8, aux_standardBumpBaseDensity t) -
        ∫ t : ℝ in 0..y - 1 / 8, aux_standardBumpBaseDensity t) by ring]
    let A : ℝ := (∫ t : ℝ in 0..x + 1 / 8, aux_standardBumpBaseDensity t) -
      ∫ t : ℝ in 0..y + 1 / 8, aux_standardBumpBaseDensity t
    let B : ℝ := (∫ t : ℝ in 0..x - 1 / 8, aux_standardBumpBaseDensity t) -
      ∫ t : ℝ in 0..y - 1 / 8, aux_standardBumpBaseDensity t
    change |A - B| ≤ |x - y| + |x - y|
    calc
      |A - B| ≤ |A - 0| + |0 - B| := abs_sub_le A 0 B
      _ = |A| + |B| := by simp
      _ ≤ |x - y| + |x - y| := by
        apply add_le_add
        · simpa [A] using hplus
        · simpa [B] using hminus
  calc
    |(2 * (1 / 8 : ℝ))⁻¹ *
        ((∫ t : ℝ in 0..x + 1 / 8, aux_standardBumpBaseDensity t) -
          ∫ t : ℝ in 0..x - 1 / 8, aux_standardBumpBaseDensity t) -
      (2 * (1 / 8 : ℝ))⁻¹ *
        ((∫ t : ℝ in 0..y + 1 / 8, aux_standardBumpBaseDensity t) -
          ∫ t : ℝ in 0..y - 1 / 8, aux_standardBumpBaseDensity t)| =
        (2 * (1 / 8 : ℝ))⁻¹ *
          |((∫ t : ℝ in 0..x + 1 / 8, aux_standardBumpBaseDensity t) -
            ∫ t : ℝ in 0..x - 1 / 8, aux_standardBumpBaseDensity t) -
          ((∫ t : ℝ in 0..y + 1 / 8, aux_standardBumpBaseDensity t) -
            ∫ t : ℝ in 0..y - 1 / 8, aux_standardBumpBaseDensity t)| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg]
          norm_num
    _ ≤ (2 * (1 / 8 : ℝ))⁻¹ * (|x - y| + |x - y|) := by gcongr
    _ = (8 : ℝ) * |x - y| := by ring
end Auto
