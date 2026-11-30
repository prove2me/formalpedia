-- Prove2me | solution 1 for Auto.aux_normASum_twistedAverage_tendsto_L2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:08.244409+00:00
-- url     : https://prove2.me/submissions/3db6dea5-d1be-4376-ba02-ea67d61cbfcf

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_13.hex_e4.Thm_Auto_aux_normASum_kernel_memW0
public import Theorems.hex_b8.hex_d8.Thm_Auto_aux_normASum_kernel_memLp_two
public import Theorems.hex_e8.hex_75.Thm_Auto_aux_normASum_kernel_operator_memLp
public import Theorems.hex_d3.hex_80.Thm_Auto_aux_normASum_kernel_operator_sq_integral_bound
public import Theorems.hex_d4.hex_b1.Thm_Auto_aux_normASum_eLpNorm_two_tendsto_zero_of_sq_integral_bound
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
    (chi : ℕ → ℝ → ℝ) (hchi : ∀ N, MemLp (chi N) 2 volume)
    (hconv : Tendsto (fun N ↦ eLpNorm (chi N) 2 volume) atTop (nhds 0)) :
    Tendsto (fun N ↦ eLpNorm (twistedAverage (chi N) (fun i x ↦ f i x)) 2 volume)
      atTop (nhds 0) := by
  let K : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) → ℝ := fun uv =>
    ∏ i, f i (uv.1 + (uv.2 0) • WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  let A : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun N x =>
    ∫ s : EuclideanSpace ℝ (Fin 1), chi N (s 0) * K (x, s)
  have hK0 : MemW0 K := by
    simpa [K] using aux_normASum_kernel_memW0 hn f
  have hK2 : MemLp K 2 volume := by
    simpa [K] using aux_normASum_kernel_memLp_two hn f
  have hA (N : ℕ) : MemLp (A N) 2 volume := by
    simpa [A] using aux_normASum_kernel_operator_memLp K hK0 hK2 (chi N) (hchi N)
  have hbound (N : ℕ) : (∫ x : EuclideanSpace ℝ (Fin n), A N x ^ 2) ≤
      (∫ uv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1), K uv ^ 2) *
        (∫ s : ℝ, chi N s ^ 2) := by
    have h := aux_normASum_kernel_operator_sq_integral_bound K hK0 hK2 (chi N) (hchi N)
    rw [mul_comm]
    exact h
  have hC : 0 ≤ ∫ uv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1), K uv ^ 2 := by
    apply integral_nonneg
    intro uv
    exact sq_nonneg _
  have hmain := aux_normASum_eLpNorm_two_tendsto_zero_of_sq_integral_bound chi A hchi hA
    (∫ uv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1), K uv ^ 2) hC hbound hconv
  apply Tendsto.congr' ?_ hmain
  filter_upwards [] with N
  apply eLpNorm_congr_ae
  filter_upwards [] with x
  simpa [A, K] using (aux_normASum_twistedAverage_eq_E1Kernel (chi N) f x).symm
end Auto
