-- Prove2me | Theorems.hex_40.hex_0e.Thm_Auto_aux_standardBumpFinite_succ_abs_le_majorant
-- name    : Auto.aux_standardBumpFinite_succ_abs_le_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:43:19.800776+00:00
-- url     : https://prove2.me/theorems/400e564d-f37f-4f52-9d7a-00cedfa462df
-- title:
--   Auto: aux standard Bump Finite succ abs le majorant
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   is the integrable two-sinc majorant for every nontrivial finite standard-bump product.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1792-L1826
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1792-L1826

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_standardBumpFinite_succ_abs_le_majorant (n : ℕ) (x : ℝ) :
    |standardBumpFinite (n + 1) x| ≤ 12 * (1 + x ^ 2)⁻¹ := by sorry
