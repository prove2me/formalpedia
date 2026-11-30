-- Prove2me | solution 1 for Auto.aux_formPosShearEquiv_measurePreserving
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:37.448358+00:00
-- url     : https://prove2.me/submissions/89a8f11b-1f15-4cb3-8c77-ee16b463fca0

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_38.hex_25.Thm_Auto_aux_formPosShear_measurePreserving

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) :
    MeasurePreserving (aux_formPosShearEquiv d) volume volume := by
  change MeasurePreserving (aux_formPosShear d) volume volume
  exact aux_formPosShear_measurePreserving d
end Auto
