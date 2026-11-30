-- Prove2me | Theorems.hex_10.hex_24.Thm_Auto_aux_inductPositiveTerms_gaussianPartialTerm_summable
-- name    : Auto.aux_inductPositiveTerms.gaussianPartialTerm_summable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:41:07.032135+00:00
-- url     : https://prove2.me/theorems/1024352e-7e08-5e74-a3df-e4ec37141f73
-- title:
--   aux induct Positive Terms: gaussian Partial Term summable
-- statement:
--   The aux induct Positive Terms construction uses the gaussian Partial Term summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1390-L1410
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1390-L1410

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms

theorem Auto.aux_inductPositiveTerms.gaussianPartialTerm_summable {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (c : ℝ) (j : ℤ) (x : RealVector γ.k × RealVector γ.k) :
    Summable (fun N : ℕ => gaussianPartialTerm γ i ι w c N j x) := by sorry
