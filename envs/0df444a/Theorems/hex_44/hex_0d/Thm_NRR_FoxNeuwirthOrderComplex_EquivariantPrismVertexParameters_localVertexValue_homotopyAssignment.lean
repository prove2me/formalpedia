-- Prove2me | Theorems.hex_44.hex_0d.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismVertexParameters_localVertexValue_homotopyAssignment
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters.localVertexValue_homotopyAssignment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:08.490418+00:00
-- url     : https://prove2.me/theorems/440d3d92-daa4-5bb6-85bd-0aa31c55b734
-- title:
--   Equivariant Prism Vertex Parameters: local Vertex Value homotopy Assignment
-- statement:
--   On each local refined-prism vertex, the distinguished assignment is exactly the original
--   homotopy sample.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismVertexParameters.lean#L343-L352
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismVertexParameters.lean#L343-L352

import Definitions.hex_31.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionPrismCharts
import Definitions.hex_4f.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantCoordinateHomotopy
import Mathlib.GroupTheory.GroupAction.Quotient
import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters
set_option autoImplicit true
open NRR
open Geometry
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters
open EquivariantCoordinateHomotopy
open SubdivisionPrismCharts
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters.localVertexValue_homotopyAssignment
    (hp : Nat.Prime p) (N L : Nat)
    {F₀ F₁ : ZeroFreeMap hp} (H : ZeroFreeHomotopy hp F₀ F₁)
    (q : PrismCell hp N L) (i : Fin (p + 1)) :
    localVertexValue hp N L (homotopyAssignment hp N L H) q i =
      H.map (SubdivisionPrismCharts.vertex hp N L q i) := by sorry
