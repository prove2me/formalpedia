-- Prove2me | solution 1 for FourierJacobi.Analysis.hasSum_i1r1_master
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:25:37.106837+00:00
-- url     : https://prove2.me/submissions/c47a4928-06c5-41c5-8dc1-6a23a1e00e7f

import Definitions.hex_2c.hex_a4.Def_FourierJacobi_Analysis_I1Partition
import Definitions.hex_49.hex_0c.Def_FourierJacobi_Analysis_CoreParameters
import Definitions.hex_34.hex_e5.Def_FourierJacobi_Analysis_I1Assembly
import Theorems.hex_86.hex_ee.Thm_FourierJacobi_Analysis_i1_qinv_eq
import Theorems.hex_15.hex_24.Thm_FourierJacobi_Analysis_i1r1_master_reindexed
import Theorems.hex_37.hex_ae.Thm_FourierJacobi_Analysis_hasSum_i1r1_raw
import Theorems.hex_a8.hex_c6.Thm_FourierJacobi_Analysis_hasSum_weighted_collision
import Theorems.hex_a6.hex_42.Thm_FourierJacobi_Analysis_summable_norm_i1r1_raw


set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
open FourierJacobi.Algebra
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
namespace FourierJacobi.Analysis
theorem _root_.solution (q t d U V T : ℂ)
    (ht : t ≠ 0) (hq0 : q ≠ 0) (hq1 : q-1 ≠ 0)
    (hqt : q*t^2=1) (h : GeometricRange t d U V T) :
    HasSum (fun p : I1Cell 0 => masterTerm q t d U V T 1 p.val)
      (((1 - t ^ 2) ^ 3 * d * (T * U) * t) * (1 - d * T * V * t)⁻¹ * (1 - t ^ 2)⁻¹ * (1 - t ^ 2)⁻¹) := by
  have hq : ‖q⁻¹‖ < 1 := by rw [i1_qinv_eq q t ht hqt]; exact h.t2
  have hs := hasSum_i1r1_raw t d U V T 0 h.p h.t2 h.t2
  have hn := summable_norm_i1r1_raw t d U V T 0 h.p h.t2 h.t2
  apply i1r1DepthEquiv.hasSum_iff.mp
  convert hasSum_weighted_collision q 1
    (fun p : I1R1Row => p.val.2.1) (fun p : I1R1Row => p.val.2.2)
    (fun p : I1R1Row => i1Raw t d U V T p.val 0) _ hq0 hq1 hq hs hn using 1
  exact funext fun p => i1r1_master_reindexed q t d U V T ht hqt p
end FourierJacobi.Analysis
