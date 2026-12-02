-- Prove2me | solution 1 for SquareMaximality.paper_spanningSubgraph_equality_iff_of_matrixTree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:27:03.405162+00:00
-- url     : https://prove2.me/submissions/fc1596cf-95c0-4459-a930-b3328e28633b

import Definitions.hex_60.hex_f0.Def_SquareMaximality_Staged
import Definitions.hex_23.hex_1b.Def_SquareMaximality_Subgraphs
import Definitions.hex_f9.hex_7b.Def_SquareMaximality_Boundary_MatrixTreeCompletion
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_24.hex_5d.Def_SquareMaximality_Inputs_MatrixTreeTheorem
import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
import Theorems.hex_f6.hex_8b.Thm_SquareMaximality_paper_equality_iff_latticeSquare_of_matrixTree
import Theorems.hex_bf.hex_35.Thm_SquareMaximality_paper_spanningSubgraph_lt_square_of_matrixTree
import Theorems.hex_94.hex_3c.Thm_SquareMaximality_tauRect_pos
import Theorems.hex_e3.hex_f6.Thm_SquareMaximality_treeCount_pos_iff_connected


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2)
    (G : SimpleGraph {p : Point // p ∈ S}) (hG : G ≤ inducedGrid S) :
    treeCount G = tauRect n n ↔
      G = inducedGrid S ∧ IsLatticeSquare S n := by
  constructor
  · intro heq
    have hconn : G.Connected := by
      apply (treeCount_pos_iff_connected G).mp
      rw [heq]
      exact tauRect_pos hn hn
    have hfull : G = inducedGrid S := by
      by_contra hne
      have hproper : G < inducedGrid S :=
        ⟨hG, fun hreverse => hne (le_antisymm hG hreverse)⟩
      have hlt := paper_spanningSubgraph_lt_square_of_matrixTree
        hMatrixTree hn S hcard G hconn hproper
      exact (Nat.ne_of_lt hlt) heq
    refine ⟨hfull, ?_⟩
    apply (paper_equality_iff_latticeSquare_of_matrixTree
      hMatrixTree hn S hcard).mp
    rw [← heq, hfull]
    rfl
  · rintro ⟨rfl, hsquare⟩
    change tau S = tauRect n n
    exact (paper_equality_iff_latticeSquare_of_matrixTree
      hMatrixTree hn S hcard).mpr hsquare
end SquareMaximality
