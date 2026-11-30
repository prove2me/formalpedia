-- Prove2me | solution 1 for Auto.aux_fourScaleGaussianRho_negative_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:47:46.826915+00:00
-- url     : https://prove2.me/submissions/51a37931-b32f-4042-9214-91d9f273b9eb

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_76.hex_44.Thm_Auto_aux_fourScaleGaussianRho_memW0

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution (a : ℤ → ℝ) (ha : SpacedSequence a)
    (r h : ℤ) (nu : ℝ) (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) :
    MemW0 (fourScaleGaussianRho
      (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
      ((2 : ℝ) ^ h * a r) ((2 : ℝ) ^ h * a (r + 1))
      ((2 : ℝ) ^ h * a r) ((2 : ℝ) ^ (h + 1) * a r) nu) := by
  have hpow : (2 : ℝ) ^ (h + 1) = (2 : ℝ) ^ h * 2 := by
    rw [zpow_add₀ (by norm_num), zpow_one]
  refine aux_fourScaleGaussianRho_memW0
    (mul_pos (zpow_pos (by norm_num) _) (ha r).1)
    (mul_pos (zpow_pos (by norm_num) _) (ha (r + 1)).1)
    (mul_pos (zpow_pos (by norm_num) _) (ha r).1)
    (mul_pos (zpow_pos (by norm_num) _) (ha r).1)
    ?_ hnu
  refine ⟨le_rfl, ?_, ?_⟩
  · rw [hpow]
    apply le_of_eq
    ring
  · calc
      (2 : ℝ) ^ (h + 1) * a r = (2 : ℝ) ^ h * (2 * a r) := by rw [hpow]; ring
      _ ≤ (2 : ℝ) ^ h * a (r + 1) :=
        mul_le_mul_of_nonneg_left (ha r).2 (by positivity)
end Auto
