-- Prove2me | Theorems.hex_2f.hex_ca.Thm_Section4_RealForms_FiniteDetermination_isClosed_nonnegativeCoordinates
-- name    : Section4.RealForms.FiniteDetermination.isClosed_nonnegativeCoordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:54:39.443508+00:00
-- url     : https://prove2.me/theorems/2fca71f1-054d-4f3a-887d-d87c03d4f772
-- title:
--   Finite Determination: is Closed nonnegative Coordinates
-- statement:
--   The full nonnegative-coordinate set is closed.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L163-L168
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L163-L168

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination

theorem Section4.RealForms.FiniteDetermination.isClosed_nonnegativeCoordinates (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    IsClosed (nonnegativeCoordinates k hkpos hk4) := by sorry
