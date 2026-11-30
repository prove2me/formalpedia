-- Prove2me | solution 1 for FourierJacobi.Analysis.summable_norm_i2_case8a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:34:42.000492+00:00
-- url     : https://prove2.me/submissions/dc876612-f9e4-43c2-a78e-a53605b558f3

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_fe.hex_90.Def_FourierJacobi_Analysis_I2Convergence
import Definitions.hex_f8.hex_01.Def_FourierJacobi_Analysis_I2Complete
import Theorems.hex_ab.hex_89.Thm_FourierJacobi_Analysis_i2_case8a_reindexed
import Theorems.hex_99.hex_94.Thm_FourierJacobi_Analysis_i2_summable_norm_parity_geometric


set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace FourierJacobi.Analysis
theorem _root_.solution (q t d U V T : ℂ)
    (hQ : ‖t ^ 2‖ < 1)
    (hN : ‖T * V * t / d‖ < 1)
    (hE : ‖(T * V) ^ 2 * t ^ 2‖ < 1) :
    Summable (fun p : I2SpatialRow 19 => ‖i2SpatialTerm q t d U V T 19 p.val‖) := by
  apply i2Case8aEquiv.summable_iff.mp
  convert i2_summable_norm_parity_geometric (-q * (1 - t ^ 2) ^ 2 * (d ^ 0) * t ^ 6 * (T * U) ^ 2 * (T * V) ^ 0 * i2DepthMass q 19) (T * V) (T * V * t / d) ((T * V) ^ 2 * t ^ 2) (t ^ 2) hN hE hQ using 1
  exact funext fun n => congrArg norm (i2_case8a_reindexed q t d U V T n)
end FourierJacobi.Analysis
