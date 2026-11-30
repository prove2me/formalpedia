-- Prove2me | Theorems.hex_1c.hex_a5.Thm_SpherePackingLattice_lattice_density_at_least_of_basis
-- name    : SpherePackingLattice.lattice_density_at_least_of_basis
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:19:15.688246+00:00
-- url     : https://prove2.me/theorems/1ca5efa1-0b34-511d-a5ba-48f341951b14
-- title:
--   A basis lower bound for the lattice sphere-packing constant
-- statement:
--   Let a real basis in dimension d > 0 generate a lattice whose distinct points are at distance at least 2. Then the lattice-packing constant in dimension d is at least the unit-ball volume divided by the covolume of that lattice. This bound records that the candidate is a full-rank lattice, so it applies to the lattice supremum.
-- source:
--   Adapted from the lattice counting in the accepted proof by Secousses, https://prove2.me/theorems/0138b720-513d-46d2-a5c9-b5f1b218ccb8

import Mathlib
import Definitions.hex_e7.hex_0f.Def_TenChallenges_SpherePacking
open scoped BigOperators ENNReal
open Module MeasureTheory Metric

theorem SpherePackingLattice.lattice_density_at_least_of_basis (n : ℕ) (hn : 0 < n) (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hP : IsUnitPacking (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin n)))) :
    ENNReal.ofReal (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) /
      ZLattice.covolume (Submodule.span ℤ (Set.range b))) ≤ latticePackingConstant n := by sorry
