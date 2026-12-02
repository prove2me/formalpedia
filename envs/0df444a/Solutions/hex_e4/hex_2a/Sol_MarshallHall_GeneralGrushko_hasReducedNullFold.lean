-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.hasReducedNullFold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:34:59.004809+00:00
-- url     : https://prove2.me/submissions/3918ffb4-5ede-4a8a-aabf-6eb92a1211dd

import Definitions.hex_28.hex_db.Def_MarshallHall_GrushkoReductionChain
import Definitions.hex_5a.hex_13.Def_MarshallHall_GrushkoUnsafe
import Definitions.hex_b6.hex_6d.Def_MarshallHall_GrushkoFull
import Theorems.hex_55.hex_33.Thm_MarshallHall_GeneralGrushko_exists_reduced_graph_of_minimal_null_path
import Theorems.hex_6e.hex_dc.Thm_MarshallHall_GeneralGrushko_MarkedBinaryGraph_exists_minimal_null_nonloop_path


set_option autoImplicit true
set_option maxHeartbeats 1000000
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution :
    HasReducedNullFold (G := G) (H := H) := by
  intro n W hFW qW hW hHomW M hfree hgen hconn hEuler hcard
  obtain ⟨v, hv, p, hp, hminimal⟩ :=
    MarkedBinaryGraph.exists_minimal_null_nonloop_path
      (M := M) hgen hconn hcard
  exact exists_reduced_graph_of_minimal_null_path
    (M := M) hfree hgen hconn hEuler hv p hp hminimal
end MarshallHall.GeneralGrushko
