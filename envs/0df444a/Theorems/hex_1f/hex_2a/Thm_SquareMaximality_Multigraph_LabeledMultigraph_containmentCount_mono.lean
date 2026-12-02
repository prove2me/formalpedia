-- Prove2me | Theorems.hex_1f.hex_2a.Thm_SquareMaximality_Multigraph_LabeledMultigraph_containmentCount_mono
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.containmentCount_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:21:15.443159+00:00
-- url     : https://prove2.me/theorems/1f2a2d1f-2829-5cb4-8370-d8ff76d30050
-- title:
--   Labeled Multigraph: containment Count mono
-- statement:
--   The Labeled Multigraph construction uses the containment Count mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Events.lean#L61-L67
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Events.lean#L61-L67

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Mathlib.Data.Real.Basic
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable [Fintype V] [Fintype E]

theorem SquareMaximality.Multigraph.LabeledMultigraph.containmentCount_mono {F F' : Finset E} (hFF' : F ⊆ F') :
    G.containmentCount F' ≤ G.containmentCount F := by sorry
