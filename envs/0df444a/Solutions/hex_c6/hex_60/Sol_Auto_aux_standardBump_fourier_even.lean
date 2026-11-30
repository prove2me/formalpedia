-- Prove2me | solution 1 for Auto.aux_standardBump_fourier_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:48:48.262513+00:00
-- url     : https://prove2.me/submissions/a4c3c6f7-377c-45ed-90d2-43a342d9c6fb

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_e9.hex_28.Thm_Auto_aux_standardBumpFiniteDensity_even
public import Theorems.hex_b2.hex_38.Thm_Auto_aux_standardBumpFiniteDensity_tendsto_fourier_standardBump


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) (-xi) =
      FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) xi := by
  have hneg := aux_standardBumpFiniteDensity_tendsto_fourier_standardBump (-xi)
  have hpos := aux_standardBumpFiniteDensity_tendsto_fourier_standardBump xi
  have hseq :
      (fun n : ℕ => (aux_standardBumpFiniteDensity (n + 1) (-xi) : ℂ)) =
        fun n : ℕ => (aux_standardBumpFiniteDensity (n + 1) xi : ℂ) := by
    funext n
    rw [aux_standardBumpFiniteDensity_even]
  rw [hseq] at hneg
  exact tendsto_nhds_unique hneg hpos
end Auto
