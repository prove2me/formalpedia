-- Prove2me | solution 1 for Auto.aux_reductionNKernel_caseOne_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:42:36.194852+00:00
-- url     : https://prove2.me/submissions/243b7792-232a-4ba7-85e6-2913e795bfe2

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_d1.hex_7f.Thm_Auto_rhoKernelsReduction
public import Theorems.hex_c2.hex_00.Thm_Auto_affineDiagonalCancellationReduction
public import Theorems.hex_d9.hex_ff.Thm_Auto_aux_reduction_diagonal_convolution_cancellation

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (h : ℕ) (j : ℤ) (w₀ w₁ : ℝ) :
    reductionNKernel n D h j (w₀ - w₁, w₀ + w₁) =
      ∫ p : ℝ, (rhoKernel n D.a h j (w₀ + p) - rhoKernel n D.a h j w₀) *
        D.kernel j (-w₁ - p, w₁ - p) := by
  calc
    reductionNKernel n D h j (w₀ - w₁, w₀ + w₁) =
        ∫ q : ℝ, D.kernel j (-2 * w₁ + q, q) *
          (rhoKernel n D.a h j (w₀ + w₁ - q) - rhoKernel n D.a h j w₀) := by
      rw [reductionNKernel]
      convert aux_reduction_diagonal_convolution_cancellation
          (rho := rhoKernel n D.a h j) (rhoKernelsReduction hn D.a D.a_spaced h j |>.1)
          (D.kernel j) (D.kernel_memW0 j)
          (fun x => affineDiagonalCancellationReduction (D.kernel j) (D.kernel_memW0 j)
            (D.diagonal_cancellation j) x)
          (-2 * w₁) (w₀ + w₁) w₀ using 1
      apply integral_congr_ae
      filter_upwards [] with p
      congr 2; ring_nf
    _ = ∫ p : ℝ, (rhoKernel n D.a h j (w₀ + p) - rhoKernel n D.a h j w₀) *
        D.kernel j (-w₁ - p, w₁ - p) := by
      let A : ℝ → ℝ := fun q => D.kernel j (-2 * w₁ + q, q) *
        (rhoKernel n D.a h j (w₀ + w₁ - q) - rhoKernel n D.a h j w₀)
      calc
        (∫ q : ℝ, D.kernel j (-2 * w₁ + q, q) *
            (rhoKernel n D.a h j (w₀ + w₁ - q) - rhoKernel n D.a h j w₀)) =
            ∫ q : ℝ, A q := by rfl
        _ = ∫ p : ℝ, A (w₁ - p) := (integral_sub_left_eq_self A volume w₁).symm
        _ = ∫ p : ℝ, (rhoKernel n D.a h j (w₀ + p) - rhoKernel n D.a h j w₀) *
            D.kernel j (-w₁ - p, w₁ - p) := by
          apply integral_congr_ae
          filter_upwards [] with p
          dsimp [A]
          ring_nf
end Auto
