-- Prove2me | solution 1 for FourierJacobi.Analysis.summable_norm_i1r3c_raw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:02:07.502771+00:00
-- url     : https://prove2.me/submissions/5a928725-8366-4fe1-bd5f-e02f118118b2

import Definitions.hex_2f.hex_c5.Def_FourierJacobi_Analysis_MasterSeries
import Definitions.hex_dc.hex_0b.Def_FourierJacobi_Analysis_I1Complete
import Theorems.hex_99.hex_0a.Thm_FourierJacobi_Analysis_i1_summable_norm_two_geometric
import Theorems.hex_31.hex_48.Thm_FourierJacobi_Analysis_i1r3c_reindexed

set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace FourierJacobi.Analysis
theorem _root_.solution (t d U V T : ℂ) (ht : t ≠ 0) (depth : ℕ) (hdepth : 1 ≤ depth)
    (h0 : ‖d * T * V * t‖ < 1)
    (h1 : ‖(T * V) ^ 2 * t ^ 2‖ < 1) :
    Summable (fun p : I1R3CRow => ‖i1Raw t d U V T p.val depth‖) := by
  apply i1r3cEquiv.summable_iff.mp
  convert i1_summable_norm_two_geometric
    ((1 - t ^ 2) ^ 3 * d * (T * V)^2 / t) (d * T * V * t) ((T * V) ^ 2 * t ^ 2)
    h0 h1 using 1
  exact funext fun n => congrArg norm
    (i1r3c_reindexed t d U V T ht depth hdepth n)
end FourierJacobi.Analysis
