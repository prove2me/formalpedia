-- Prove2me | solution 1 for SquareMaximality.tau_rectangle_eq_tauRect
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:02.853746+00:00
-- url     : https://prove2.me/submissions/0bf81c6d-5caa-44f5-b9a8-e0c10a77d7f7

import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
import Theorems.hex_18.hex_17.Thm_SquareMaximality_tauRect_eq


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph
namespace SquareMaximality
theorem _root_.solution (a b : ℤ) (r s : ℕ) :
    tau (rectangle a b r s) = tauRect r s := by
  rw [tauRect_eq]
  exact (treeCount_congr (rectangleTranslationIso a b r s)).symm
end SquareMaximality
