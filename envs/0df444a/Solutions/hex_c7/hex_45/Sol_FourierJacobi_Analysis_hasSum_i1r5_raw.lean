-- Prove2me | solution 1 for FourierJacobi.Analysis.hasSum_i1r5_raw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:25:04.225732+00:00
-- url     : https://prove2.me/submissions/94960672-6210-4364-b082-91fe29376932

import Definitions.hex_2f.hex_c5.Def_FourierJacobi_Analysis_MasterSeries
import Definitions.hex_dc.hex_0b.Def_FourierJacobi_Analysis_I1Complete
import Theorems.hex_29.hex_73.Thm_FourierJacobi_Analysis_i1r5_reindexed
import Theorems.hex_a7.hex_2a.Thm_FourierJacobi_Analysis_hasSum_three_geometric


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
    (h1 : ‖T * U * t ^ 2‖ < 1)
    (h2 : ‖T * U * t ^ 4‖ < 1) :
    HasSum (fun p : I1R5Row => i1Raw t d U V T p.val depth)
      (((1 - t ^ 2) ^ 3 * d * (T * U)^2 * (T * V) * t^5) * (1 - d * T * V * t)⁻¹ * (1 - T * U * t ^ 2)⁻¹ * (1 - T * U * t ^ 4)⁻¹) := by
  apply i1r5Equiv.hasSum_iff.mp
  convert hasSum_three_geometric
    ((1 - t ^ 2) ^ 3 * d * (T * U)^2 * (T * V) * t^5) (d * T * V * t) (T * U * t ^ 2) (T * U * t ^ 4)
    h0 h1 h2 using 1
  exact funext fun n => i1r5_reindexed t d U V T depth n
end FourierJacobi.Analysis
