-- Prove2me | solution 1 for FourierJacobi.Analysis.summable_norm_i2_case6b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:32:51.683698+00:00
-- url     : https://prove2.me/submissions/23eeecb8-caa1-488b-9117-89cc0ca1c576

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_fe.hex_90.Def_FourierJacobi_Analysis_I2Convergence
import Definitions.hex_f8.hex_01.Def_FourierJacobi_Analysis_I2Complete
import Theorems.hex_a5.hex_6a.Thm_FourierJacobi_Analysis_i2_case6b_reindexed
import Theorems.hex_0c.hex_17.Thm_FourierJacobi_Analysis_i2_summable_norm_two_geometric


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
    (hQ : ‖t ^ 2‖ < 1) :
    Summable (fun p : I2SpatialRow 12 => ‖i2SpatialTerm q t d U V T 12 p.val‖) := by
  apply i2Case6bEquiv.summable_iff.mp
  convert i2_summable_norm_two_geometric (-q * (1 - t ^ 2) ^ 2 * ((d⁻¹) ^ 1) * t ^ 7 * (T * U) ^ 1 * (T * V) ^ 1 * i2DepthMass q 12) (t ^ 2) (t ^ 2) hQ hQ using 1
  exact funext fun n => congrArg norm (i2_case6b_reindexed q t d U V T n)
end FourierJacobi.Analysis
