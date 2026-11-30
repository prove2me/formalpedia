-- Prove2me | Theorems.hex_0d.hex_8e.Thm_Auto_inductPositiveTerms_implies_increaseData
-- name    : Auto.inductPositiveTerms_implies_increaseData
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:42:52.760041+00:00
-- url     : https://prove2.me/theorems/0d8e3868-020a-5ba9-b209-f49fe98fb779
-- title:
--   Auto: induct Positive Terms implies increase Data
-- statement:
--   **Proposition.**
--
--   Let $k\in\mathbb{N}$ with $1\le k\le n-1$ and $C\in [1,\infty)$.
--   Assume that $\mathrm{InductPositiveTerms}(k+1,C)$ holds. Then $\mathrm{IncreaseData}(k,C\cdot
--   C_{\text{induct positive terms imply increase data}})$ holds, where
--
--   $$
--   C_{\text{induct positive terms imply increase data}} = 2^{10} C_{\text{Gaussian domination,
--   combined},0} (1+C_{\text{Gaussian domination, combined},1})^2 C_{\text{Gaussian domination,
--   combined},2}.
--   $$
--
--   `Auto.gaussianDominationCombined` supplies the
--   Gaussian-domination constants.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L2379-L2467
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L2379-L2467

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

theorem Auto.inductPositiveTerms_implies_increaseData
    {n k : ℕ} {C : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (hC : 1 ≤ C) :
    InductPositiveTerms n (k + 1) C (by omega) (by omega) hC →
      IncreaseData n k (C * C_inductPositiveTermsImplyIncreaseData) hk hkn
        (one_le_mul_of_one_le_of_one_le hC
          aux_one_le_C_inductPositiveTermsImplyIncreaseData) := by sorry
