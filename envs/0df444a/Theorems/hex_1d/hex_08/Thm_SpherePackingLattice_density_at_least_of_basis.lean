-- Prove2me | Theorems.hex_1d.hex_08.Thm_SpherePackingLattice_density_at_least_of_basis
-- name    : SpherePackingLattice.density_at_least_of_basis
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T15:23:09.425552+00:00
-- url     : https://prove2.me/theorems/1d08c316-acfe-5fc4-9b23-68f1644be856
-- title:
--   Lattice basis lower bound for sphere-packing density
-- statement:
--   For a positive dimension $n$, let $L$ be the integer span of a real basis of $\mathbb R^n$. If distinct points of $L$ are at distance at least $2$, the sphere-packing density in dimension $n$ is at least the volume of the closed unit ball divided by the covolume of $L$. The theorem separates the asymptotic counting argument from the coordinates of an individual lattice, so one can reuse it for $D_5$, $E_6$, $E_7$, and other explicit lattices.
-- source:
--   Generalizes the lower asymptotic lattice-counting argument in Secousses, Prove2Me SpherePackingBeyond.D4_density, submission ef3cb91c-a210-49c6-aa62-04ce8e92e0ce. Uses Mathlib ZLattice.covolume.tendsto_card_le_div.

import Definitions.hex_e7.hex_0f.Def_TenChallenges_SpherePacking
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open scoped BigOperators ENNReal
open Module MeasureTheory Metric Filter Topology

set_option autoImplicit false

namespace SpherePackingLattice
theorem density_at_least_of_basis
    (n : ℕ) (hn : 0 < n) (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hP : IsUnitPacking (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin n)))) :
    ENNReal.ofReal (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) /
      ZLattice.covolume (Submodule.span ℤ (Set.range b))) ≤ spherePackingConstant n := by sorry
end SpherePackingLattice
