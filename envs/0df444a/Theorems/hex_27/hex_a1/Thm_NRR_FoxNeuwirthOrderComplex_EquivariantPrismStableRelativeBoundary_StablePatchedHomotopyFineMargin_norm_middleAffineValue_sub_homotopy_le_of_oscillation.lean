-- Prove2me | Theorems.hex_27.hex_a1.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StablePatchedHomotopyFineMargin_norm_middleAffineValue_sub_homotopy_le_of_oscillation
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyFineMargin.norm_middleAffineValue_sub_homotopy_le_of_oscillation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:35:28.253155+00:00
-- url     : https://prove2.me/theorems/27a11537-3cdc-5dde-bef1-a18f55c240a4
-- title:
--   Stable Patched Homotopy Fine Margin: norm middle Affine Value sub homotopy le of oscillation
-- statement:
--   On one middle-prism simplex, an oscillation bound controls the error between affine vertex
--   interpolation and the continuous homotopy.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StablePatchedHomotopyFineMargin.lean#L154-L203
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StablePatchedHomotopyFineMargin.lean#L154-L203

import Definitions.hex_e0.hex_fd.Def_NRR_PrimePolyhedron_FoxNeuwirth_StablePatchedHomotopyBoundary
import Definitions.hex_d9.hex_ce.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpoints
import Definitions.hex_08.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarGenericity
import Definitions.hex_9c.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_StablePatchedHomotopyFineMargin
set_option autoImplicit true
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
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyFineMargin
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open StablePatchedHomotopyBoundary
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open RelativeCollarMiddlePrism
open SubdivisionPrismCharts
open EquivariantPrismSubdivisionMargin
open EquivariantPrismGenericPerturbation
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyFineMargin.norm_middleAffineValue_sub_homotopy_le_of_oscillation
    (hp : Nat.Prime p) (N L : Nat)
    {G₀ G₁ : ZeroFreeMap hp} (K : ZeroFreeHomotopy hp G₀ G₁)
    (q : PrismCell hp N L) (eps : Real)
    (hosc : ∀ u v : StandardSimplex p,
      dist
        (K.map (SubdivisionPrismCharts.chart hp N L q (StandardSimplex.toDelta u)))
        (K.map (SubdivisionPrismCharts.chart hp N L q (StandardSimplex.toDelta v))) < eps)
    (w : StandardSimplex p) :
    ‖affineValue
        (localVertexMap hp (RelativeCollarMiddlePrism.cellSystem hp N L)
          (middleHomotopyAssignment hp N L K) q) w -
      K.map (SubdivisionPrismCharts.chart hp N L q (StandardSimplex.toDelta w))‖ ≤ eps := by sorry
