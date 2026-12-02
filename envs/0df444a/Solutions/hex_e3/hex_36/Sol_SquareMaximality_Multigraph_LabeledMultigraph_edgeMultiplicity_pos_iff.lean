-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.edgeMultiplicity_pos_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:02:46.026166+00:00
-- url     : https://prove2.me/submissions/1cc4a723-2bfb-465a-9af9-e8361e6178ff

import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_40.hex_6c.Def_SquareMaximality_Multigraph_Laplacian

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
open scoped Matrix
variable {V E : Type*} (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.laplacianDecidableEqVertex
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution [Finite E] (u v : V) :
    0 < G.edgeMultiplicity u v ↔ ∃ e, G.IsLink e u v := by
  rw [edgeMultiplicity, Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨e, he⟩⟩, _⟩
    exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    exact ⟨⟨⟨e, he⟩⟩, inferInstance⟩
end SquareMaximality.Multigraph.LabeledMultigraph
