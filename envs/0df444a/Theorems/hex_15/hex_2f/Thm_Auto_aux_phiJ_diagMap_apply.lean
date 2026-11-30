-- Prove2me | Theorems.hex_15.hex_2f.Thm_Auto_aux_phiJ_diagMap_apply
-- name    : Auto.aux_phiJ_diagMap_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:49:33.952031+00:00
-- url     : https://prove2.me/theorems/152f134b-c0d3-5010-8e5d-cd65a96dd98f
-- title:
--   Auto: aux phi J diag Map apply
-- statement:
--   The Auto construction uses the aux phi J diag Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2204-L2207
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2204-L2207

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

theorem Auto.aux_phiJ_diagMap_apply (xi : ℝ) :
    aux_phiJ_diagMap xi = WithLp.toLp 2 ![xi, -xi] := by sorry
