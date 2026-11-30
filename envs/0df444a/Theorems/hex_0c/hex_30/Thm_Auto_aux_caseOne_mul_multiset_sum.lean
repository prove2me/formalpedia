-- Prove2me | Theorems.hex_0c.hex_30.Thm_Auto_aux_caseOne_mul_multiset_sum
-- name    : Auto.aux_caseOne_mul_multiset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:20:58.846304+00:00
-- url     : https://prove2.me/theorems/0c3019d7-5965-5a4b-b52b-df4bada5e861
-- title:
--   Auto: aux case One mul multiset sum
-- statement:
--   Pulling a scalar through a finite multiset sum.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7037-L7044
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7037-L7044

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_caseOne_mul_multiset_sum {α : Type*} (a : ℝ) (P : Multiset α)
    (g : α → ℝ) :
    a * (P.map g).sum = (P.map fun q => a * g q).sum := by sorry
