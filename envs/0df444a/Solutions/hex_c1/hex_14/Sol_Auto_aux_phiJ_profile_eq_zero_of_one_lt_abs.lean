-- Prove2me | solution 1 for Auto.aux_phiJ_profile_eq_zero_of_one_lt_abs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:46:43.469265+00:00
-- url     : https://prove2.me/submissions/d338bf7e-22dd-45b9-a22f-f9b0dc2960db

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (phi : SchwartzMap ℝ ℝ)
    (hwin : cnWindow C_uniPair N_uniPair phi) (x : ℝ) (hx : 1 < |x|) :
    aux_phiJ_profile phi x = 0 := by
  apply Function.notMem_support.mp
  intro hsupp
  have hmem := hwin.2.2.1 hsupp
  have habs : |x| ≤ 1 := abs_le.mpr hmem
  linarith
end Auto
