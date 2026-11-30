-- Prove2me | solution 1 for Auto.aux_normASum_eLpNorm_two_tendsto_zero_of_sq_integral_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:27.062868+00:00
-- url     : https://prove2.me/submissions/c847ce09-6e28-4d13-9d5e-ac9d03a3a269

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_38.hex_b3.Thm_Auto_aux_normASum_eLpNorm_two_toReal_eq_sqrt_integral_sq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    {ι : Type*} {l : Filter ι} {n : ℕ}
    (chi : ι → ℝ → ℝ) (A : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hchi : ∀ i, MemLp (chi i) 2 volume)
    (hA : ∀ i, MemLp (A i) 2 volume) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ i, (∫ x : EuclideanSpace ℝ (Fin n), A i x ^ 2) ≤
      C * ∫ x : ℝ, chi i x ^ 2)
    (htend : Tendsto (fun i => eLpNorm (chi i) 2 volume) l (nhds 0)) :
    Tendsto (fun i => eLpNorm (A i) 2 volume) l (nhds 0) := by
  apply (ENNReal.tendsto_toReal_zero_iff fun i => (hA i).eLpNorm_ne_top).mp
  have hchiReal : Tendsto (fun i => (eLpNorm (chi i) 2 volume).toReal) l (nhds 0) :=
    (ENNReal.tendsto_toReal_zero_iff fun i => (hchi i).eLpNorm_ne_top).mpr htend
  have hscale : Tendsto (fun i => Real.sqrt C *
      (eLpNorm (chi i) 2 volume).toReal) l (nhds 0) := by
    simpa using tendsto_const_nhds.mul hchiReal
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ)) l (nhds 0)) hscale
  · filter_upwards [] with i
    exact ENNReal.toReal_nonneg
  · filter_upwards [] with i
    rw [aux_normASum_eLpNorm_two_toReal_eq_sqrt_integral_sq _ _ (hA i),
      aux_normASum_eLpNorm_two_toReal_eq_sqrt_integral_sq _ _ (hchi i)]
    calc
      Real.sqrt (∫ x : EuclideanSpace ℝ (Fin n), A i x ^ 2) ≤
          Real.sqrt (C * ∫ x : ℝ, chi i x ^ 2) :=
        Real.sqrt_le_sqrt (hbound i)
      _ = Real.sqrt C * Real.sqrt (∫ x : ℝ, chi i x ^ 2) := by
        rw [Real.sqrt_mul hC]
end Auto
