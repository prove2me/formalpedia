-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity.retain_localAffineCoordinateNormMargin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:08:35.497594+00:00
-- url     : https://prove2.me/submissions/5df77d78-2e65-4730-a2fc-735d7315e67c

import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
import Definitions.hex_08.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarGenericity
import Theorems.hex_24.hex_e0.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RelativeGenericity_affineValue_coordinate_sub_abs_le_of_assignmentClose
import Theorems.hex_98.hex_31.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_affineValue_coordinate_sub_abs_le_of_assignmentClose


set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open scoped BigOperators
open FoxNeuwirthOrderComplex
open MvPolynomial
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open Polynomials
open EquivariantPrismGenericPerturbation
variable {p : Nat}
variable {N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity
theorem _root_.solution
    (a' a : Assignment hp C) {m eps : Real}
    (hmargin : LocalAffineCoordinateNormMargin hp C a m)
    (hclose : AssignmentClose a' a eps) :
    LocalAffineCoordinateNormMargin hp C a' (m - eps) := by
  intro q w
  obtain ⟨j, hj⟩ := hmargin q w
  refine ⟨j, ?_⟩
  have hdiff := affineValue_coordinate_sub_abs_le_of_assignmentClose
    hp C a' a hclose q w j
  have htriangle :
      |affineValue (localVertexMap hp C a q) w j| ≤
        |affineValue (localVertexMap hp C a' q) w j -
          affineValue (localVertexMap hp C a q) w j| +
        |affineValue (localVertexMap hp C a' q) w j| := by
    calc
      |affineValue (localVertexMap hp C a q) w j| =
          |-(affineValue (localVertexMap hp C a' q) w j -
              affineValue (localVertexMap hp C a q) w j) +
            affineValue (localVertexMap hp C a' q) w j| := by
              congr 1
              ring
      _ ≤ |-(affineValue (localVertexMap hp C a' q) w j -
              affineValue (localVertexMap hp C a q) w j)| +
            |affineValue (localVertexMap hp C a' q) w j| :=
          abs_add_le _ _
      _ = |affineValue (localVertexMap hp C a' q) w j -
              affineValue (localVertexMap hp C a q) w j| +
            |affineValue (localVertexMap hp C a' q) w j| := by
          rw [abs_neg]
  linarith
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity
