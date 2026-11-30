-- Prove2me | Theorems.hex_27.hex_5d.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionOneStepCollar_relativeAffineCollarExists_succ
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepCollar.relativeAffineCollarExists_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:47.919381+00:00
-- url     : https://prove2.me/theorems/275d925a-5771-5e38-92fb-ab535f28cde8
-- title:
--   Relative Subdivision One Step Collar: relative Affine Collar Exists succ
-- statement:
--   Existence form of the one-step relative subdivision collar.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepCollar.lean#L166-L169
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepCollar.lean#L166-L169

import Definitions.hex_c7.hex_ae.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepBoundary
import Definitions.hex_9a.hex_cc.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepCollar
set_option autoImplicit true
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepCollar
open scoped BigOperators
open ExplicitAffineRelativeCollar
open RefinedAffineMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepCollar.relativeAffineCollarExists_succ
    (hp : Nat.Prime p) (N : Nat) :
    RelativeAffineCollarExists hp N (N + 1) (N + 1) 0 := by sorry
