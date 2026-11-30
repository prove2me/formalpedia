-- Prove2me | solution 1 for Section4.RealForms.FiniteDetermination.isBounded_nonnegativeCoordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:54:21.190374+00:00
-- url     : https://prove2.me/submissions/f02b29fd-91a8-4760-aad0-299edb29d52c

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Theorems.hex_ba.hex_d0.Thm_Section4_FiniteHalfspace_isBounded_fullIntersection_of_detects
import Theorems.hex_08.hex_93.Thm_Section4_RealForms_RealCuspForm_Coordinates_detects_nonzero_direction

section
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
namespace Section4.RealForms
namespace FiniteDetermination
private theorem detects (k : ℕ) (hkpos : 0 < k) :
    ∀ v : RealCuspForm.Coordinates.Space (k : ℤ), v ≠ 0 →
      ∃ n : ℕ, RealCuspForm.Coordinates.coeffContinuous n v < 0 := by
  have hkz : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hkpos
  exact RealCuspForm.Coordinates.detects_nonzero_direction hkz
end FiniteDetermination
end Section4.RealForms
end

set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination
namespace Section4.RealForms.FiniteDetermination
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    Bornology.IsBounded (nonnegativeCoordinates k hkpos hk4) := by
  exact FiniteHalfspace.isBounded_fullIntersection_of_detects
    (EisensteinDecomposition.eisensteinCoeff k hkpos hk4)
    (RealCuspForm.Coordinates.coeffContinuous (k := (k : ℤ)))
    (detects k hkpos)
end Section4.RealForms.FiniteDetermination
