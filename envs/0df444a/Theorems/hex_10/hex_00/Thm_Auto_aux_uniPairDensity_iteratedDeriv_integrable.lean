-- Prove2me | Theorems.hex_10.hex_00.Thm_Auto_aux_uniPairDensity_iteratedDeriv_integrable
-- name    : Auto.aux_uniPairDensity_iteratedDeriv_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:47.504399+00:00
-- url     : https://prove2.me/theorems/1000c784-4017-459a-8fba-3eabb20f355d
-- title:
--   Auto: aux uni Pair Density iterated Deriv integrable
-- statement:
--   The Auto construction uses the aux uni Pair Density iterated Deriv integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L380-L394
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L380-L394

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section

theorem Auto.aux_uniPairDensity_iteratedDeriv_integrable (m : ℕ) (hm : m ≤ 3) :
    Integrable (iteratedDeriv m aux_uniPairDensity) := by sorry
