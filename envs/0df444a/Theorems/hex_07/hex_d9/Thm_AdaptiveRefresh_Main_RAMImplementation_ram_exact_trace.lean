-- Prove2me | Theorems.hex_07.hex_d9.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_exact_trace
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_exact_trace
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T21:10:46.91878+00:00
-- url     : https://prove2.me/theorems/07d99293-7412-5932-a1da-8d8346c8b1be
-- title:
--   Timed output trace of exact RAM execution
-- statement:
--   On either exact branch the full online program terminates. Its nonempty output sequence reports each live graph up to edge permutation, and each completed deletion adds twenty-seven instructions to the initial output time.

import Definitions.hex_f7.hex_e7.Def_AdaptiveRefresh_Main_RAMProgram
import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh
open VehicleRoutingSurvey.Routing MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.ram_exact_trace (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ e ∈ G, e.weight = 1) (hη : 0 < η)
    (hex : G.length ≤ n ∨ budgetSamplingRate K m η (initialMaxDegree n G) = 1) :
    ∃ first ≤ 47+25*G.length + (12*n+15*G.length+8+
        (6*((max 2 m).log2+1)+((max 2 m).log2+1)*(5*(max 2 m).log2+10)+32))+11+22*G.length,
      ∃ k, let s := interaction (sampledRefreshProgram K) n m 0 T η G true S ω k
           s.done = true ∧ s.outputs ≠ [] ∧ (∀ j o, s.outputs[j]? = some o → o.G.Sublist G ∧ o.H.Perm o.G ∧ o.work = first + 27*j) := by sorry
