-- Prove2me | Theorems.hex_2a.hex_2a.Thm_Auto_constantOffCenterBump
-- name    : Auto.constantOffCenterBump
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:55:37.593033+00:00
-- url     : https://prove2.me/theorems/2a2adef3-9148-532d-b74a-1db6cec4e247
-- title:
--   Auto: constant Off Center Bump
-- statement:
--   **Lemma (constant $C_{\text{lem:thetat\_offcenter}}$).**
--
--   $$
--   C_{\text{lem:thetat\_offcenter}}\le133.
--   $$
--
--   See also `Auto.thetaTOffcenter`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L855-L856
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L855-L856

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section

theorem Auto.constantOffCenterBump : C_thetaTOffcenter ≤ 133 := by sorry
