-- Prove2me | solution 1 for ThreeSum.WeightedGlobalPartitionCount.canonical_output_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:19:48.18005+00:00
-- url     : https://prove2.me/submissions/68b49dd8-6bba-40f5-97c0-898a60310593

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_31.hex_22.Def_Submission_ThreeSum_TernaryTypeLowerBound
import Definitions.hex_c2.hex_49.Def_Submission_ThreeSum_LocalGraph
import Definitions.hex_40.hex_42.Def_Submission_ThreeSum_TernaryCoverPartitionLower
import Definitions.hex_f6.hex_c9.Def_Submission_Weighted_GlobalLocalParameters
import Mathlib.Tactic
import Definitions.hex_4b.hex_a9.Def_Submission_Weighted_Global_TernaryPartitionCount
import Theorems.hex_93.hex_b9.Thm_ThreeSum_WeightedGlobalPartitionCount_canonicalEdge_injective
import Definitions.hex_6f.hex_4f.Def_WeightedCache3SUM_Alias_b7deb5218012ad6d
import Theorems.hex_d9.hex_b6.Thm_ThreeSum_LayerCounts_vertices_card


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalPartitionCount
open Finset TernaryJointType TernaryCoverLocal TernaryCoverRegularity TernaryCoverOutputCap
open TernaryTypeLowerBound
namespace ThreeSum.WeightedGlobalPartitionCount
theorem _root_.solution (t r s : ℕ) :
    (2*r).choose r * ((3*s).choose (2*s) * (2*s).choose s) ≤
    Fintype.card (outputFiber (alphaType t r s) (piType t r s) (canonicalTarget t r s)) := by
  classical
  let f : Parts r s → outputFiber (alphaType t r s) (piType t r s) (canonicalTarget t r s) :=
    fun c => ⟨canonicalEdge c,rfl⟩
  have hf : Function.Injective f := fun _ _ h => canonicalEdge_injective (congrArg Subtype.val h)
  have h := Fintype.card_le_of_injective f hf
  have hc : Fintype.card (Parts r s) =
      (2*r).choose r * ((3*s).choose (2*s) * (2*s).choose s) := by
    rw [Fintype.card_prod]
    rw [Fintype.card_coe,Fintype.card_coe]
    rw [LayerCounts.vertices_card,LayerCounts.edgeSet_card]
  rw [hc] at h
  exact h
end ThreeSum.WeightedGlobalPartitionCount
