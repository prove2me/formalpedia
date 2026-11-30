-- Prove2me | solution 1 for Auto.reduction_rho_sigma_reconstruct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:05:30.827064+00:00
-- url     : https://prove2.me/submissions/c622efd7-8a52-41bf-b5e6-39e61b9f1739

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_06.hex_26.Thm_Auto_realConvolution_fourScaleRho_sigma_eq_band
public import Theorems.hex_19.hex_e9.Thm_Auto_reduction_scale_conditions
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 < n)
    (D : ReductionData) (h : ℕ) (j : ℤ) :
    realConvolution (rhoKernel n D.a h j) (reductionSigma D h j) =
      fun x => standardBumpRescale (rhoLowerScale D.a h j) x -
        standardBumpRescale (rhoUpperScale D.a h j) x := by
  let b : ℤ → ℝ := fun r => (2 : ℝ) ^ h * D.a r
  have hb : SpacedSequence b := by
    dsimp [b]
    exact smul_mem_A D.a_spaced (by positivity)
  rcases reduction_scale_conditions D h j with
    ⟨hlower, hupper, hfirst, hsecond, hthird⟩
  have hscales : 2 * b (j - 1) ≤ 2 * rhoLowerScale D.a h j ∧
      2 * rhoLowerScale D.a h j ≤ rhoUpperScale D.a h j ∧
      rhoUpperScale D.a h j ≤ b j := by
    refine ⟨?_, hsecond, ?_⟩
    · dsimp [b]
      nlinarith [hfirst]
    · dsimp [b]
      exact hthird
  have hcore := realConvolution_fourScaleRho_sigma_eq_band hb j
    (rhoLowerScale D.a h j) (rhoUpperScale D.a h j) hlower hupper hscales
  have hn2 : n ≠ 2 := by omega
  unfold rhoKernel reductionSigma
  rw [show aux_reductionNu n = -(1 / 2 : ℝ) by simp [aux_reductionNu, hn2]]
  simpa [rhoGaussianLowerScale, rhoGaussianUpperScale, b] using hcore
end Auto
