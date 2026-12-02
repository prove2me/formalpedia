-- Prove2me | solution 1 for SquareMaximality.spanningSubgraph_equality_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:29:10.087304+00:00
-- url     : https://prove2.me/submissions/cd23175a-43ee-4631-ae15-c925140145d8

import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
import Definitions.hex_bd.hex_cd.Def_SquareMaximality_Theorem
import Theorems.hex_02.hex_ad.Thm_SquareMaximality_paper_spanningSubgraph_equality_iff


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
universe uV uE
namespace SquareMaximality
theorem _root_.solution
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2)
    (G : SimpleGraph {p : Point // p ∈ S}) (hG : G ≤ inducedGrid S) :
    treeCount G = tauRect n n ↔
      G = inducedGrid S ∧ IsLatticeSquare S n :=
  paper_spanningSubgraph_equality_iff
    hn S hcard G hG
end SquareMaximality
