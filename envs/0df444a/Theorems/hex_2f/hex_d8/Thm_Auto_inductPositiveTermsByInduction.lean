-- Prove2me | Theorems.hex_2f.hex_d8.Thm_Auto_inductPositiveTermsByInduction
-- name    : Auto.inductPositiveTermsByInduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:29:55.04077+00:00
-- url     : https://prove2.me/theorems/2fd819ff-0c5f-54ad-936e-637adb283673
-- title:
--   Auto: induct Positive Terms By Induction
-- statement:
--   **Proposition.**
--
--   For every $k\in\mathbb{N}$ with $1\le k\le n$, $\mathrm{InductPositiveTerms}(k,C_k)$ holds, where
--
--   $$
--   C_n=2+n,
--   $$
--
--   $$
--   C_{n-1}=2+(n-1)2^{10}C_{\text{induct positive terms imply increase data}}C_n,
--   $$
--
--   and, for $1\le k\le n-2$,
--
--   $$
--   C_k=2+k2^{15}C_{\text{Gaussian domination, combined},2}^{1/2}
--   (C_{\text{induct positive terms imply increase data}}C_{k+1})^{1/2}.
--   $$
--
--   See also `Auto.vanishingDiagonal_implies_inductPositiveTerms`,
--   `Auto.vanishingKernelIntegral`,
--   `Auto.inductPositiveTerms_implies_increaseData`,
--   `Auto.increaseData_implies_diagonalBand`,
--   `Auto.diagonalBand_implies_vanishingDiagonal`, and
--   `Auto.gaussianDominationCombined`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L5256-L5262
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L5256-L5262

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

theorem Auto.inductPositiveTermsByInduction (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    InductPositiveTerms n k
      (C_inductPositiveTermsByInduction n (n - k)) hk hkn
      (aux_one_le_C_inductPositiveTermsByInduction n (n - k)) := by sorry
