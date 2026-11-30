-- Prove2me | solution 1 for Auto.aux_integral_abs_twoDimensionalGaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:40:57.088639+00:00
-- url     : https://prove2.me/submissions/54cbaf94-6f46-48cf-a00c-340a5bb37905

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_77.hex_e9.Thm_Auto_aux_integral_twoDimensionalGaussian
public import Theorems.hex_82.hex_dc.Thm_Auto_aux_twoDimensionalGaussian_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (q : Fin 2 → ℝ) (u : Fin 2)
    (hq : ∀ r, 0 < q r) :
    (∫ v : RealPlane, |twoDimensionalGaussian q u v|) = 1 := by
  calc
    (∫ v : RealPlane, |twoDimensionalGaussian q u v|) =
        ∫ v : RealPlane, twoDimensionalGaussian q u v := by
          apply integral_congr_ae
          filter_upwards [] with v
          exact abs_of_nonneg (aux_twoDimensionalGaussian_nonneg q u hq v)
    _ = 1 := aux_integral_twoDimensionalGaussian q u hq
end Auto
