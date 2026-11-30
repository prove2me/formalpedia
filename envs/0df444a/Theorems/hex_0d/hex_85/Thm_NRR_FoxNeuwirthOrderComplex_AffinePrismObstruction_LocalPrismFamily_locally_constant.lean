-- Prove2me | Theorems.hex_0d.hex_85.Thm_NRR_FoxNeuwirthOrderComplex_AffinePrismObstruction_LocalPrismFamily_locally_constant
-- name    : NRR.FoxNeuwirthOrderComplex.AffinePrismObstruction.LocalPrismFamily.locally_constant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:05:33.274382+00:00
-- url     : https://prove2.me/theorems/0d8560df-8e05-56d8-b16e-86ebef76f10e
-- title:
--   Local Prism Family: locally constant
-- statement:
--   Finite Stokes makes the scalar obstruction locally constant.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L292-L305
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L292-L305

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
set_option autoImplicit true
open NRR
open scoped BigOperators
open Geometry
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.AffinePrismObstruction
open CoordinateAffineVertexMap
open NRR.FoxNeuwirthOrderComplex.AffinePrismObstruction.LocalPrismFamily

theorem NRR.FoxNeuwirthOrderComplex.AffinePrismObstruction.LocalPrismFamily.locally_constant
    {X : Type*} [TopologicalSpace X]
    {hp : Nat.Prime p} {carrier : Set X}
    (D : LocalPrismFamily hp carrier)
    (z : X) (hz : z ∈ carrierᶜ) :
    ∃ (U : Set X) (hUout : U ⊆ carrierᶜ),
      IsOpen U ∧ z ∈ U ∧
        ∀ (w : X) (hw : w ∈ U),
          D.value w (hUout hw) = D.value z hz := by sorry
