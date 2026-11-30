-- Prove2me | Theorems.hex_24.hex_f9.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StablePatchedHomotopyFineMargin_avoidsOrigin_of_assignmentClose_half_margin
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyFineMargin.avoidsOrigin_of_assignmentClose_half_margin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:34:54.895906+00:00
-- url     : https://prove2.me/theorems/24f99212-0f25-536f-92c6-2ca6cf9bd389
-- title:
--   Stable Patched Homotopy Fine Margin: avoids Origin of assignment Close half margin
-- statement:
--   Any assignment within half of a positive local coordinate margin remains origin-free on every
--   cell.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StablePatchedHomotopyFineMargin.lean#L252-L267
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StablePatchedHomotopyFineMargin.lean#L252-L267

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyFineMargin.avoidsOrigin_of_assignmentClose_half_margin
    {N₀ N₁ M L : Nat}
    (hp : Nat.Prime p)
    (C : RelativeAffineCellSystem hp N₀ N₁ M L)
    (base perturbed : Assignment hp C)
    {margin : Real} (hmargin : 0 < margin)
    (hbase : LocalAffineCoordinateNormMargin hp C base margin)
    (hclose : AssignmentClose perturbed base (margin / 2)) :
    ∀ q : C.Cell, AvoidsOrigin (localVertexMap hp C perturbed q) := by sorry
