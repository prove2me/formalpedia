-- Prove2me | Theorems.hex_08.hex_93.Thm_Section4_RealForms_RealCuspForm_Coordinates_detects_nonzero_direction
-- name    : Section4.RealForms.RealCuspForm.Coordinates.detects_nonzero_direction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:47:11.489218+00:00
-- url     : https://prove2.me/theorems/0893bce4-0fe7-405f-82ea-a92511b621a0
-- title:
--   Coordinates: detects nonzero direction
-- statement:
--   The directional-detection hypothesis in exactly the form consumed by the generic
--   finite-half-space theorem.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealCuspSignChange.lean#L130-L135
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealCuspSignChange.lean#L130-L135

import Definitions.hex_f8.hex_1a.Def_Section4_LSeriesPositivity
import Definitions.hex_c1.hex_c8.Def_Section4_RealForms
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.LFunction
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
set_option autoImplicit false
open Filter Set
open scoped ComplexOrder MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms Section4.RealForms.RealCuspForm
variable {k : ℤ}
open Section4.RealForms.RealCuspForm.Coordinates

theorem Section4.RealForms.RealCuspForm.Coordinates.detects_nonzero_direction (hk : 0 < k) :
    ∀ v : Coordinates.Space k, v ≠ 0 →
      ∃ n : ℕ, Coordinates.coeffContinuous n v < 0 := by sorry
