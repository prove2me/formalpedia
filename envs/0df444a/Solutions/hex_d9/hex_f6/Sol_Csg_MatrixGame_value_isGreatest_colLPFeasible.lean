-- Prove2me | solution 1 for Csg.MatrixGame.value_isGreatest_colLPFeasible
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T22:36:47.727079+00:00
-- url     : https://prove2.me/submissions/af859d5f-42bb-4a77-bb68-eb1cc3cf2f45

import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.StdSimplex
import Definitions.hex_08.hex_38.Def_Csg_MatrixGame
import Theorems.hex_c9.hex_98.Thm_Csg_MatrixGame_optimalRow_mem
import Theorems.hex_7f.hex_38.Thm_Csg_MatrixGame_optimalCol_mem
import Theorems.hex_b4.hex_fe.Thm_Csg_MatrixGame_value_row_optimal
import Theorems.hex_9c.hex_d9.Thm_Csg_MatrixGame_value_col_optimal
import Theorems.hex_99.hex_d5.Thm_Csg_MatrixGame_payoff_single_left
import Theorems.hex_18.hex_2e.Thm_Csg_MatrixGame_payoff_ge_of_row_ge

set_option autoImplicit true
open Csg
variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  [DecidableEq I] [DecidableEq J]
open Csg.MatrixGame
variable (G : MatrixGame I J)
variable {I' : Type*} [Fintype I'] [Nonempty I'] [DecidableEq I']
variable {J' : Type*} [Fintype J'] [Nonempty J'] [DecidableEq J']
namespace Csg.MatrixGame
theorem _root_.solution : IsGreatest (G.colLPFeasible) G.value := by
  constructor
  · refine ⟨G.optimalCol, G.optimalCol_mem, fun i => ?_⟩
    have h := G.value_row_optimal (Pi.single i 1) (single_mem_stdSimplex ℝ i)
    rwa [payoff_single_left] at h
  · rintro t ⟨q, hq, ht⟩
    calc t ≤ G.payoff G.optimalRow q := G.payoff_ge_of_row_ge q t ht G.optimalRow G.optimalRow_mem
      _ ≤ G.value := G.value_col_optimal q hq
end Csg.MatrixGame
