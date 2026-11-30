-- Prove2me | Theorems.hex_2c.hex_aa.Thm_Auto_aux_inductPositiveTerms_mono
-- name    : Auto.aux_inductPositiveTerms_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:20:10.992357+00:00
-- url     : https://prove2.me/theorems/2caa2254-6a81-5d79-9476-19155d90604c
-- title:
--   Auto: aux induct Positive Terms mono
-- statement:
--   This auxiliary monotonicity lemma lets later induction steps enlarge the
--   constant in the conclusion of `InductPositiveTerms` without changing the
--   geometric data.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L880-L888
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L880-L888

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

theorem Auto.aux_inductPositiveTerms_mono {n k : ℕ} {C D : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hC : 1 ≤ C) (hD : 1 ≤ D) (hCD : C ≤ D) :
    InductPositiveTerms n k C hk hkn hC →
      InductPositiveTerms n k D hk hkn hD := by sorry
