-- Prove2me | solution 1 for Auto.aux_normASum_twistedAverage_sq_integral_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:40:35.76384+00:00
-- url     : https://prove2.me/submissions/ce58f16b-8c4e-431f-a53a-62c5dd7c68fb

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_13.hex_e4.Thm_Auto_aux_normASum_kernel_memW0
public import Theorems.hex_b8.hex_d8.Thm_Auto_aux_normASum_kernel_memLp_two
public import Theorems.hex_d3.hex_80.Thm_Auto_aux_normASum_kernel_operator_sq_integral_bound
public import Theorems.hex_95.hex_66.Thm_Auto_aux_normASum_twistedAverage_eq_E1Kernel

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (chi : ℝ → ℝ) (hchi : MemLp chi 2 volume) :
    (∫ x : EuclideanSpace ℝ (Fin n),
      twistedAverage chi (fun i x ↦ f i x) x ^ 2) ≤
      (∫ s : ℝ, chi s ^ 2) *
        (∫ uv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1),
          (∏ i, f i (uv.1 + (uv.2 0) • WithLp.toLp 2 (Pi.single i (1 : ℝ)))) ^ 2) := by
  let K : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) → ℝ := fun uv =>
    ∏ i, f i (uv.1 + (uv.2 0) • WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  have hK0 : MemW0 K := by
    simpa [K] using aux_normASum_kernel_memW0 hn f
  have hK2 : MemLp K 2 volume := by
    simpa [K] using aux_normASum_kernel_memLp_two hn f
  have h := aux_normASum_kernel_operator_sq_integral_bound K hK0 hK2 chi hchi
  convert h using 1
  · apply integral_congr_ae
    filter_upwards [] with x
    rw [aux_normASum_twistedAverage_eq_E1Kernel chi f x]
end Auto
