-- Prove2me | Theorems.hex_41.hex_f6.Thm_Auto_aux_prism_weight_sum
-- name    : Auto.aux_prism_weight_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:28.70152+00:00
-- url     : https://prove2.me/theorems/41f666cf-1d1b-46a8-98e5-bad6140141a3
-- title:
--   Auto: aux prism weight sum
-- statement:
--   The simplex-indexed form of the dyadic Holder identity.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2045-L2080
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2045-L2080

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

theorem Auto.aux_prism_weight_sum (m : ℕ) :
    (∑ i : Fin (m + 1),
      (if i.1 < m then ((2 : ℝ) ^ (i.1 + 1))⁻¹ else ((2 : ℝ) ^ m)⁻¹)) = 1 := by sorry
