-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.hasPositiveInteriorZero_iff_of_vertex_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:08:18.810617+00:00
-- url     : https://prove2.me/submissions/b4c07797-d42b-4438-b43e-7e71254ddbb7

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Theorems.hex_4d.hex_b5.Thm_NRR_FoxNeuwirthOrderComplex_CoordinateAffineVertexMap_value_pos_of_vertex_pos

set_option autoImplicit true
open NRR
open scoped BigOperators
open Geometry
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap
namespace NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap
theorem _root_.solution
    (hp : Nat.Prime p)
    (F : CoordinateAffineVertexMap p)
    (hpos : ∀ c i, 0 < F.vertexValue c i)
    (s : Simplex p (p - 1)) :
    F.HasPositiveInteriorZero hp s ↔ (F.deviation hp).HasInteriorZero s := by
  constructor
  · rintro ⟨w, hw, hdev, hmean⟩
    exact ⟨w, hw, hdev⟩
  · rintro ⟨w, hw, hdev⟩
    refine ⟨w, hw, hdev, ?_⟩
    unfold mean coordinateMean
    have hi : ∀ i : Fin p, 0 < F.value s w i := F.value_pos_of_vertex_pos s w hpos
    haveI : Nonempty (Fin p) := ⟨⟨0, hp.pos⟩⟩
    have hsumpos : 0 < ∑ i : Fin p, F.value s w i :=
      Finset.sum_pos (fun i _ => hi i) Finset.univ_nonempty
    exact div_pos hsumpos (by exact_mod_cast hp.pos)
end NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap
