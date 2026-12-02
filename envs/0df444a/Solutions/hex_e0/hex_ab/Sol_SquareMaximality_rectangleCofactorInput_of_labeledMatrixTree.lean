-- Prove2me | solution 1 for SquareMaximality.rectangleCofactorInput_of_labeledMatrixTree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:29:47.395171+00:00
-- url     : https://prove2.me/submissions/17b70c35-d7c3-4e4a-a3a4-fb9592e09b31

import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Theorems.hex_42.hex_fa.Thm_SquareMaximality_Dual_simpleEdgeLabeledGraph_reducedLaplacian
import Theorems.hex_ac.hex_6e.Thm_SquareMaximality_Dual_simpleEdgeLabeledGraph_spanningTreeCount
import Theorems.hex_eb.hex_56.Thm_SquareMaximality_Dual_spanningForestCount_eq_treeCount
import Theorems.hex_38.hex_1d.Thm_SquareMaximality_standardRectangle_connected


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph
namespace SquareMaximality
theorem _root_.solution
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0}) :
    RectangleCofactorInput := by
  classical
  intro r s hr hs root
  let G : SimpleGraph (Fin r × Fin s) := pathGraph r □ pathGraph s
  have hG : G.Connected := by
    exact (standardRectangleGridIso r s).connected_iff.mp
      (standardRectangle_connected hr hs)
  have hcount :
      (Dual.simpleEdgeLabeledGraph G).spanningTreeCount = tauRect r s := by
    calc
      (Dual.simpleEdgeLabeledGraph G).spanningTreeCount =
          Dual.spanningForestCount G :=
        Dual.simpleEdgeLabeledGraph_spanningTreeCount G hG
      _ = treeCount G := Dual.spanningForestCount_eq_treeCount hG
      _ = treeCount (inducedGrid (rectangle 0 0 r s)) :=
        (treeCount_congr (standardRectangleGridIso r s)).symm
      _ = tauRect r s := rfl
  have hcofactor := hMatrixTree (Fin r × Fin s) G.edgeSet
    (Dual.simpleEdgeLabeledGraph G) root
  rw [hcount, Dual.simpleEdgeLabeledGraph_reducedLaplacian] at hcofactor
  exact hcofactor
end SquareMaximality
