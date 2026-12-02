-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.hasSafeNullFold_of_hasGeometricallySimpleNullPath
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:32:30.039876+00:00
-- url     : https://prove2.me/submissions/636641d3-da00-4ee8-8a23-817da7ee1c77

import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
import Definitions.hex_28.hex_db.Def_MarshallHall_GrushkoReductionChain
import Theorems.hex_46.hex_89.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_exists_first_edge_comp
import Theorems.hex_71.hex_45.Thm_MarshallHall_GeneralGrushko_foldSymmPathAvoid_of_geometricallySimple


set_option autoImplicit true
set_option maxHeartbeats 1000000
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    (hsimple : HasGeometricallySimpleNullPath (G := G) (H := H)) :
    HasSafeNullFold (G := G) (H := H) := by
  intro n V hF qV hV hHom M hfree hgen hconn hEuler hcard
  obtain ⟨v, hv, p, hp, hsimple⟩ :=
    hsimple n V M hgen hconn hcard
  have hp_len : p.length ≠ 0 := by
    intro hzero
    apply hv
    exact (@Path.eq_of_length_zero (Symmetrify V)
      (@Quiver.symmetrifyQuiver V qV) M.base v p hzero).symm
  obtain ⟨c, e, q, hpq⟩ :=
    BinaryLabelling.exists_first_edge_comp (V := V) p hp_len
  have hq : foldSymmPathAvoid (symmOrientedArrow e) q := by
    apply foldSymmPathAvoid_of_geometricallySimple e q
    rw [← hpq]
    exact hsimple
  exact ⟨v, hv, p, hp, c, e, q, hpq, hq⟩
end MarshallHall.GeneralGrushko
