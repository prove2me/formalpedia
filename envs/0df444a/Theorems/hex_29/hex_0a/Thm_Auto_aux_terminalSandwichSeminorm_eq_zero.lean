-- Prove2me | Theorems.hex_29.hex_0a.Thm_Auto_aux_terminalSandwichSeminorm_eq_zero
-- name    : Auto.aux_terminalSandwichSeminorm_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:20:02.002493+00:00
-- url     : https://prove2.me/theorems/290a3ee2-5fb6-5ef8-a443-4c7664eda18f
-- title:
--   Auto: aux terminal Sandwich Seminorm eq zero
-- statement:
--   The Auto construction uses the aux terminal Sandwich Seminorm eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L762-L845
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L762-L845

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

theorem Auto.aux_terminalSandwichSeminorm_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (γ : GeometricParameters n) (hγ : γ.k = n) (i : Fin γ.k) :
    kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
      (sandwichKernel γ (hMultiplier γ) i) = 0 := by sorry
