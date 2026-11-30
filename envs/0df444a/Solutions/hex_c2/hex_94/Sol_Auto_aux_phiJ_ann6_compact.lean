-- Prove2me | solution 1 for Auto.aux_phiJ_ann6_compact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:28:59.1883+00:00
-- url     : https://prove2.me/submissions/dada1aaf-9fe9-4b07-85d8-7fad576aecea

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
theorem _root_.solution :
    IsCompact (Auto.aux_annulusOne 1 ((2 : ℝ) ^ 6)) := by
  apply isCompact_Icc.of_isClosed_subset
  · change IsClosed {x : ℝ | 1 / ((2 : ℝ) ^ 6) ≤ |x| ∧ |x| ≤ ((2 : ℝ) ^ 6) * 1}
    exact (isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)
  · intro x hx
    change 1 / ((2 : ℝ) ^ 6) ≤ |x| ∧ |x| ≤ ((2 : ℝ) ^ 6) * 1 at hx
    constructor
    · exact neg_le_of_abs_le (by norm_num at hx ⊢; exact hx.2)
    · exact le_of_abs_le (by norm_num at hx ⊢; exact hx.2)
end Auto
