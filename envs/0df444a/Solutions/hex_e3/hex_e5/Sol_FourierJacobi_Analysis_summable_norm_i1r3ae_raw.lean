-- Prove2me | solution 1 for FourierJacobi.Analysis.summable_norm_i1r3ae_raw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:01:47.49205+00:00
-- url     : https://prove2.me/submissions/f4105277-af2b-467a-a689-eead783b80a7

import Definitions.hex_2f.hex_c5.Def_FourierJacobi_Analysis_MasterSeries
import Definitions.hex_dc.hex_0b.Def_FourierJacobi_Analysis_I1Complete
import Theorems.hex_1e.hex_67.Thm_FourierJacobi_Analysis_i1r3ae_reindexed
import Theorems.hex_2c.hex_57.Thm_FourierJacobi_Analysis_summable_norm_three_geometric


set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace FourierJacobi.Analysis
theorem _root_.solution (t d U V T : ℂ)  (depth : ℕ)
    (h0 : ‖d * T * V * t‖ < 1)
    (h1 : ‖(T * V) ^ 2 * t ^ 2‖ < 1)
    (h2 : ‖t ^ 2‖ < 1) :
    Summable (fun p : I1R3AERow => ‖i1Raw t d U V T p.val depth‖) := by
  apply i1r3aeEquiv.summable_iff.mp
  convert summable_norm_three_geometric
    ((1 - t ^ 2) ^ 3 * d * (T * U) * (T * V)^2 * t^3) (d * T * V * t) ((T * V) ^ 2 * t ^ 2) (t ^ 2)
    h0 h1 h2 using 1
  exact funext fun n => congrArg norm
    (i1r3ae_reindexed t d U V T depth n)
end FourierJacobi.Analysis
