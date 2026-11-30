-- Prove2me | Theorems.hex_3e.hex_e4.Thm_Section4_RealForms_FiniteDetermination_cuspCoordinates_mem_nonnegativeCoordinates_iff
-- name    : Section4.RealForms.FiniteDetermination.cuspCoordinates_mem_nonnegativeCoordinates_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:53:35.958464+00:00
-- url     : https://prove2.me/theorems/3ee4ac87-dbd2-498f-9451-2921800d4470
-- title:
--   Finite Determination: cusp Coordinates mem nonnegative Coordinates iff
-- statement:
--   The full coordinate intersection corresponds exactly to coefficientwise nonnegativity.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L137-L143
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L137-L143

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination

theorem Section4.RealForms.FiniteDetermination.cuspCoordinates_mem_nonnegativeCoordinates_iff (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (f : NormalizedRealModularForm (k : ℤ)) :
    EisensteinDecomposition.cuspCoordinates k hkpos hk4 f ∈
        nonnegativeCoordinates k hkpos hk4 ↔
      ∀ n, 0 ≤ NormalizedRealModularForm.coeff f n := by sorry
