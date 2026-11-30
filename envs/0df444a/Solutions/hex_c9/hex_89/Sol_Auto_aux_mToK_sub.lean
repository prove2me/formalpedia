-- Prove2me | solution 1 for Auto.aux_mToK_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:47:04.211442+00:00
-- url     : https://prove2.me/submissions/594edb08-3d45-4c7e-a17d-57bf924536c4

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_68.hex_ea.Thm_Auto_mToK_integrand_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {k : ℕ} (hk : 1 ≤ k)
    (M₁ M₂ : Auto.MKernel k)
    (hM₁ : MemW0 M₁) (hM₂ : MemW0 M₂) :
    Auto.mToK k hk (fun y => M₁ y - M₂ y) =
      fun z => Auto.mToK k hk M₁ z -
        Auto.mToK k hk M₂ z := by
  funext z
  unfold Auto.mToK
  rw [integral_sub]
  · exact Auto.aux_memW0_integrable_of_addHaar
      (Auto.mToK_integrand_memW0 k k hk le_rfl M₁ hM₁ z)
  · exact Auto.aux_memW0_integrable_of_addHaar
      (Auto.mToK_integrand_memW0 k k hk le_rfl M₂ hM₂ z)
end Auto
