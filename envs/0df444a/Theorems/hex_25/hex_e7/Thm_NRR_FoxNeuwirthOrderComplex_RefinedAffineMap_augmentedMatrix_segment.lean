-- Prove2me | Theorems.hex_25.hex_e7.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_augmentedMatrix_segment
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.augmentedMatrix_segment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:09:54.799139+00:00
-- url     : https://prove2.me/theorems/25e7a53d-c00e-5637-8ed5-e77c8877c16e
-- title:
--   Refined Affine Map: augmented Matrix segment
-- statement:
--   Refined augmented matrices depend affinely on straight-line combinations of global maps.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedAffineMap.lean#L156-L165
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedAffineMap.lean#L156-L165

import Definitions.hex_17.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionCharts
import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
set_option autoImplicit true
open NRR NRR.FoxNeuwirthOrderComplex NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.augmentedMatrix_segment
    (hp : Nat.Prime p) (N : Nat)
    (F G : ContinuousCoordinateMap p) (t : Real) (q : TopCell hp N) :
    augmentedMatrix hp N (segment F G t) q =
      (1 - t) • augmentedMatrix hp N F q + t • augmentedMatrix hp N G q := by sorry
