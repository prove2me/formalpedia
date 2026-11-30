-- Prove2me | Theorems.hex_00.hex_63.Thm_Auto_aux_prismLpExponent_eq
-- name    : Auto.aux_prismLpExponent_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:11:16.996195+00:00
-- url     : https://prove2.me/theorems/0063c16b-7e9f-5622-8ac6-7c786d8bc858
-- title:
--   Auto: aux prism Lp Exponent eq
-- statement:
--   Explicit form of a prism exponent: all but the final simplex index receive the
--   ordinary `i+2` exponent, while the final one receives the exceptional exponent.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2027-L2042
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2027-L2042

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_prismLpExponent_eq (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (i : Fin (n - k + 1)) :
    aux_prismLpExponent n k hk hkn i =
      if i.1 < n - k then 2 ^ (k + i.1 + 1) else 2 ^ (k + (n - k)) := by sorry
