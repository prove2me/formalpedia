-- Prove2me | solution 1 for ThreeSum.HierarchyScales.polynomialFactor_subpolynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:33:48.458065+00:00
-- url     : https://prove2.me/submissions/76c0a1eb-38bd-4886-88b8-3be293cf4281

import Definitions.hex_68.hex_69.Def_Submission_ThreeSum_CostLedger
import Definitions.hex_4a.hex_04.Def_Submission_ThreeSum_HierarchyScales
import Theorems.hex_4e.hex_4a.Thm_ThreeSum_HierarchyScales_polynomialFactor_log_rate
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
import Theorems.hex_bf.hex_d1.Thm_ThreeSum_Scales_eventually_le_rpow_of_log_ratio
import Theorems.hex_1e.hex_74.Thm_ThreeSum_Switch_mem_candidates
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices
attribute [local simp] ThreeSum.Switch.mem_candidates



set_option autoImplicit false
open ThreeSum ThreeSum.HierarchyScales
open Filter Set Real ThreeSum.Parameters ThreeSum.Scales ThreeSum.Switch ThreeSum.CostLedger
open scoped Topology BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
noncomputable section
namespace ThreeSum.HierarchyScales
theorem _root_.solution (C : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (polynomialFactor C n : ℝ) ≤ (n : ℝ) ^ d := by
  simpa only [zero_add] using eventually_le_rpow_of_log_ratio (polynomialFactor_log_rate C) hd
end ThreeSum.HierarchyScales
