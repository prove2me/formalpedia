-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.rerootMarkedGraph_weaklyConnected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:30:02.462632+00:00
-- url     : https://prove2.me/submissions/8d1c2fba-9635-4a5c-a8fa-b0886bd3689e

import Definitions.hex_28.hex_db.Def_MarshallHall_GrushkoReductionChain
import Definitions.hex_5a.hex_13.Def_MarshallHall_GrushkoUnsafe
import Definitions.hex_b6.hex_6d.Def_MarshallHall_GrushkoFull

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
theorem _root_.solution {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {r : V} (t : @Quiver.Path V qV M.base r)
    (hconn : M.WeaklyConnected) :
    (rerootMarkedGraph M t).WeaklyConnected := by
  intro v
  obtain ⟨p⟩ := hconn v
  refine ⟨?_⟩
  exact ((@Quiver.Symmetrify.of V qV).mapPath t).reverse.comp p
end MarshallHall.GeneralGrushko
