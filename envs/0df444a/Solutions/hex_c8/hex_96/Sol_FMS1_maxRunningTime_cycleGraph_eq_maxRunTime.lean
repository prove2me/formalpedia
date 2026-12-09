-- Prove2me | solution 1 for FMS1.maxRunningTime_cycleGraph_eq_maxRunTime
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:14:17.28832+00:00
-- url     : https://prove2.me/submissions/b1910854-1491-433b-b30c-c73732d2dc4f

import Definitions.hex_41.hex_e0.Def_FMS1_MaxRunningTime
import Definitions.hex_2b.hex_10.Def_FMS1_StepBridge
import Theorems.hex_4c.hex_20.Thm_FMS1_hStep_cycleGraph_eq_step
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace FMS1

open SimpleGraph

theorem hProcess_cycleGraph_eq_proc {V : Type*} [Fintype V] (k : ℕ) (hk : 3 ≤ k)
    (G : SimpleGraph V) (i : ℕ) : hProcess (cycleGraph k) G i = Cycbp.proc k G i := by
  have h : (hStep (cycleGraph k) : SimpleGraph V → SimpleGraph V) = Cycbp.step k :=
    funext fun G => hStep_cycleGraph_eq_step k hk G
  unfold hProcess Cycbp.proc
  rw [h]

theorem runningTime_cycleGraph_eq_runTime {V : Type*} [Fintype V] (k : ℕ) (hk : 3 ≤ k)
    (G : SimpleGraph V) : runningTime (cycleGraph k) G = Cycbp.runTime k G := by
  unfold runningTime Cycbp.runTime
  simp only [hProcess_cycleGraph_eq_proc k hk]

end FMS1

open FMS1
open SimpleGraph

/-- For `k ≥ 3` and every `n`, `maxRunningTime (cycleGraph k) n = Cycbp.maxRunTime k n`. -/
theorem solution (k : ℕ) (hk : 3 ≤ k) (n : ℕ) :
    maxRunningTime (cycleGraph k) n = Cycbp.maxRunTime k n := by
  unfold maxRunningTime Cycbp.maxRunTime
  rw [Finset.sup'_eq_sup]
  simp only [runningTime_cycleGraph_eq_runTime k hk]
