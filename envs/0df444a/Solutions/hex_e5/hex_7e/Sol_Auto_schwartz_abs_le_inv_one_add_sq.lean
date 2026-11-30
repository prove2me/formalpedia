-- Prove2me | solution 1 for Auto.schwartz_abs_le_inv_one_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:19:16.566137+00:00
-- url     : https://prove2.me/submissions/0bb7337f-7a0c-4eb0-b2c2-b28498bec983

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (tau : SchwartzMap ℝ ℝ) :
    ∀ u : ℝ, |tau u| ≤
      (SchwartzMap.seminorm ℝ 0 0 tau + SchwartzMap.seminorm ℝ 2 0 tau) *
        (1 + u ^ 2)⁻¹ := by
  intro u
  have h0 : |tau u| ≤ SchwartzMap.seminorm ℝ 0 0 tau := by
    simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ tau u
  have h2 : |u| ^ 2 * |tau u| ≤ SchwartzMap.seminorm ℝ 2 0 tau := by
    simpa [Real.norm_eq_abs] using SchwartzMap.norm_pow_mul_le_seminorm ℝ tau 2 u
  have hden : 0 < 1 + u ^ 2 := by positivity
  apply (le_div_iff₀ hden).mpr
  have hsquare : |u| ^ 2 = u ^ 2 := sq_abs u
  rw [hsquare] at h2
  nlinarith
end Auto
