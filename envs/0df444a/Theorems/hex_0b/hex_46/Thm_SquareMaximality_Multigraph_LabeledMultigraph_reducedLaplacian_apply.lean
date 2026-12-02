-- Prove2me | Theorems.hex_0b.hex_46.Thm_SquareMaximality_Multigraph_LabeledMultigraph_reducedLaplacian_apply
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.reducedLaplacian_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:01:11.961228+00:00
-- url     : https://prove2.me/theorems/0b46b907-5e2b-56c9-a6a1-8428aa7bc1d5
-- title:
--   Labeled Multigraph: reduced Laplacian apply
-- statement:
--   The Labeled Multigraph construction uses the reduced Laplacian apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L207-L210
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L207-L210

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.reducedLaplacian_apply (R : Type*) [CommRing R] [Fintype V] [Finite E]
    (root : V) (u v : AwayFrom root) :
    G.reducedLaplacian R root u v = G.laplacian R u.1 v.1 := by sorry

attribute [defeq] SquareMaximality.Multigraph.LabeledMultigraph.reducedLaplacian_apply
