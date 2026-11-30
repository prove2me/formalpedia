-- Prove2me | Theorems.hex_09.hex_21.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableCollarRelativeSubdivisionExact_codimTwoMinor_eq_zero_of_constantVertex
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivisionExact.codimTwoMinor_eq_zero_of_constantVertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:28:59.008458+00:00
-- url     : https://prove2.me/theorems/09217ac1-a22d-54e8-befd-f1c629991da9
-- title:
--   Stable Collar Relative Subdivision Exact: codim Two Minor eq zero of constant Vertex
-- statement:
--   Consequently the full deviation minor required by the old mixed-face genericity family is
--   zero.  This is the formal algebraic obstruction to the manuscript's local-completion lemma.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarRelativeSubdivisionExact.lean#L197-L215
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarRelativeSubdivisionExact.lean#L197-L215

import Definitions.hex_c9.hex_fc.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivision
import Definitions.hex_22.hex_b2.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivisionExact
set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivisionExact
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivisionExact.codimTwoMinor_eq_zero_of_constantVertex
    {N₀ N₁ M L : Nat}
    (hp : Nat.Prime p)
    (C : RelativeAffineCellSystem hp N₀ N₁ M L)
    (a : Assignment hp C)
    (q : C.Cell)
    (f : CodimTwoFace p)
    (c : Fin (p - 1))
    (hconstant : ∀ r : Fin (p - 1),
      vectorValue hp C a
          (sampleVertex hp C (q, codimTwoVertex hp f c))
          (ReferenceAffineOrbitCount.coordinateLabel hp r) =
        vectorValue hp C a
          (sampleVertex hp C (q, codimTwoVertex hp f c))
          (ReferenceAffineOrbitCount.lastLabel hp)) :
    Matrix.det (codimTwoDeviationMatrix hp C a q f) = 0 := by sorry
