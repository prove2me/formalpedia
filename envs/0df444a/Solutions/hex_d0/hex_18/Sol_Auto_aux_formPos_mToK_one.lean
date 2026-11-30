-- Prove2me | solution 1 for Auto.aux_formPos_mToK_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:12.745739+00:00
-- url     : https://prove2.me/submissions/2dda5def-5ed7-43f3-994a-2fda99078046

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_78.hex_e0.Thm_Auto_aux_integral_realVector_zero


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (Psi : MKernel 1) (u : RealVector 1 × ℝ) :
    mToK 1 (by omega) Psi u =
      Psi ((fun _ : Fin 1 => u.1 0 + u.2), fun _ : Fin 1 => u.2) := by
  unfold mToK
  rw [aux_integral_realVector_zero]
  congr 1
  apply Prod.ext
  · funext i
    have hi : i = (0 : Fin 1) := Fin.eq_zero i
    subst i
    simp [mToKPoint, lastIndex, Auto.coordinateSum]
  · funext i
    have hi : i = (0 : Fin 1) := Fin.eq_zero i
    subst i
    simp [mToKPoint, lastIndex, Auto.coordinateSum]
end Auto
