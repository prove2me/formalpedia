-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.exists_badCase_iff_incidence_with_movableWitness
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:38:46.830148+00:00
-- url     : https://prove2.me/submissions/492de648-3bb6-45ac-80f1-7b0e86b23ea9

import Definitions.hex_ec.hex_36.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBMovableParameterSpace
import Definitions.hex_1d.hex_be.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBMixedFaceIncidence
import Theorems.hex_b5.hex_3d.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_mem_mixedFaceBadSet_of_incidence

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open Polynomials
open RelativeGenericity
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
theorem _root_.solution
    (base : Assignment hp C) (x : MovableParameterSpace hp C) :
    (∃ κ : MixedFaceCase hp C, x ∈ mixedFaceBadSet hp C base κ) ↔
      ∃ (q : C.Cell) (w : StandardSimplex p)
        (i j : Fin (p + 1)),
        i ≠ j ∧ w i = 0 ∧ w j = 0 ∧
        (∀ r : Fin (p - 1),
          deviation hp
            (affineValue
              (Polynomials.localVertexMap hp C
                (assignmentOfMovableParameters hp C base x) q) w) r = 0) ∧
        0 < mean hp
          (affineValue
            (Polynomials.localVertexMap hp C
              (assignmentOfMovableParameters hp C base x) q) w) ∧
        HasPositiveMovableWitness hp C base x q w i j := by
  constructor
  · rintro ⟨κ, hκ⟩
    rcases hκ with ⟨w, h0, h1, hkpos, hdev, hmean⟩
    refine ⟨κ.cell, w, κ.omitted₀, κ.omitted₁, κ.omitted_ne,
      h0, h1, hdev, hmean, ?_⟩
    exact ⟨κ.retained, κ.retained_ne₀, κ.retained_ne₁, hkpos,
      κ.coordinate, κ.movable⟩
  · rintro ⟨q, w, i, j, hij, hi, hj, hdev, hmean, hmovable⟩
    exact mem_mixedFaceBadSet_of_incidence hp C base x q w i j hij hi hj
      hdev hmean hmovable
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
