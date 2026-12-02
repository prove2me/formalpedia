-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.spanningForestLabel_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:59:07.53241+00:00
-- url     : https://prove2.me/submissions/83c03eb2-d7da-48ff-9827-0d147e7e6c19

import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_cf.hex_ae.Def_SquareMaximality_Dual_RectangleTransferCurrent
import Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Multigraph SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} [Fintype V] [Fintype E]
variable (G : LabeledMultigraph V E)
omit [Fintype V] [Fintype E]
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution (X : Finset E) :
    Function.Injective (G.spanningForestLabel X) := by
  intro p q hpq
  apply Subtype.ext
  rw [← G.spanningForestLabel_ends X p,
    ← G.spanningForestLabel_ends X q, hpq]
end SquareMaximality.Multigraph.LabeledMultigraph
