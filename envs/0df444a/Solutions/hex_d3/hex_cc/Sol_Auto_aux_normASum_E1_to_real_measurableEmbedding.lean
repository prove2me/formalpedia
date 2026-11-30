-- Prove2me | solution 1 for Auto.aux_normASum_E1_to_real_measurableEmbedding
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:33.429887+00:00
-- url     : https://prove2.me/submissions/32e3e6ea-ac0f-4faf-856b-e41351e0e604

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_2c.hex_82.Thm_Auto_aux_normASum_E1ToReal_apply

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution :
    MeasurableEmbedding (fun s : EuclideanSpace ℝ (Fin 1) => s 0) := by
  apply Continuous.measurableEmbedding
  · fun_prop
  · intro a b hab
    apply aux_normASum_E1ToReal.injective
    simpa [aux_normASum_E1ToReal_apply] using hab
end Auto
