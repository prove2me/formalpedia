-- Prove2me | solution 1 for AirrW2MarkovTypeMax.maxDisp_t1_eq_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:54:32.239513+00:00
-- url     : https://prove2.me/submissions/b18511b2-a654-48a7-8ec8-6c750089a479

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_8e.hex_b7.Def_AirrW2MarkovTypeMax

open Finset
open AirrW2MarkovTypeMax

theorem solution {m : ℕ} {X : Type} [MetricSpace X]
    (C : RevChain m) (f : Fin m → X) (p : ℝ) :
    maxDisp C f p 1 = endpointDisp C f p 1 := by
  unfold maxDisp endpointDisp pathMaxDist
  congr 1; ext γ
  congr 2
  apply le_antisymm
  · apply Finset.sup'_le; intro k _
    fin_cases k
    · change dist (f (γ 0)) (f (γ 0)) ≤ _; rw [dist_self]; exact dist_nonneg
    · exact le_rfl
  · exact Finset.le_sup'_of_le _ (Finset.mem_univ (Fin.last 1)) le_rfl
