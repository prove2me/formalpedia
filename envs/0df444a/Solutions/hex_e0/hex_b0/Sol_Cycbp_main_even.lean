-- Prove2me | solution 1 for Cycbp.main_even
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:22:21.641191+00:00
-- url     : https://prove2.me/submissions/0d38ba55-c5da-48d0-baec-feb4527c08e3

import Definitions.hex_41.hex_e0.Def_FMS1_MaxRunningTime
import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Definitions.hex_2b.hex_10.Def_FMS1_StepBridge
import Definitions.hex_f9.hex_7e.Def_FMS1_Even_Lower_StepOdd
import Definitions.hex_bd.hex_df.Def_FMS1_Even_Lower_Present
import Definitions.hex_6a.hex_7c.Def_FMS1_Even_Lower_Ell
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Definitions.hex_64.hex_f2.Def_FMS1_Even_Upper_NonBip_MidPath
import Theorems.hex_7f.hex_35.Thm_Cycbp_maxRunTime_ge_even
import Theorems.hex_3d.hex_61.Thm_Cycbp_upper_even_all
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.IntervalCases

open Cycbp
open SimpleGraph

/-- **The even formula.** For every even `k ≥ 6` and every `n ≥ k`,
`M_{C_k}(n) = max(k/2 + 1, ⌈log_{k−1}(2n + k² − 5k)⌉)` (the logarithm as `Nat.clog`). -/
theorem solution (k n : ℕ) (heven : Even k) (hk : 6 ≤ k) (hkn : k ≤ n) :
    maxRunTime k n = max (k / 2 + 1) (rE n k) :=
  le_antisymm (Finset.sup_le fun G _ => upper_even_all hk heven G)
    (maxRunTime_ge_even hk heven hkn)
