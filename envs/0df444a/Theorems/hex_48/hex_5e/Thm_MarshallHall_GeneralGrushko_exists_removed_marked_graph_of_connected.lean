-- Prove2me | Theorems.hex_48.hex_5e.Thm_MarshallHall_GeneralGrushko_exists_removed_marked_graph_of_connected
-- name    : MarshallHall.GeneralGrushko.exists_removed_marked_graph_of_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:28:53.16469+00:00
-- url     : https://prove2.me/theorems/485e38fa-648f-56b5-baf2-514dd1232992
-- title:
--   General Grushko: exists removed marked graph of connected
-- statement:
--   The General Grushko construction uses the exists removed marked graph of connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnsafe.lean#L133-L185
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnsafe.lean#L133-L185

import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
import Definitions.hex_5a.hex_13.Def_MarshallHall_GrushkoUnsafe
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.exists_removed_marked_graph_of_connected {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {v : V} (hbase : M.base ≠ v) (color : Bool)
    (hmono : MonochromaticVertex M.labeling v color)
    (hgen : M.IsGenerating) (hconn : M.WeaklyConnected)
    (hfree : ReverseFree (V := V))
    (hEuler : Fintype.card (AllArrow (V := V)) ≤
      2 * (n + Fintype.card V - 1)) :
    HasRemovedMarkedGraph M hbase color hmono hgen hconn hfree hEuler := by sorry
