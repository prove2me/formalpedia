-- Prove2me | solution 1 for ThreeSum.TernaryTypeCardinality.positions_decode_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:21:24.051097+00:00
-- url     : https://prove2.me/submissions/c7e73606-ac6b-4b9f-b148-0289849c7345

import Definitions.hex_83.hex_52.Def_Submission_ThreeSum_TernaryCoverLocal
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Definitions.hex_ed.hex_3d.Def_Submission_ThreeSum_TernaryTypeCardinality
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
attribute [local simp] ThreeSum.HashFamily.hashMap_apply



set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryTypeCardinality
open Finset ThreeSum.TernaryJointType ThreeSum.TernaryCoverLocal
set_option maxHeartbeats 2000000
namespace ThreeSum.TernaryTypeCardinality
theorem _root_.solution {L : ℕ} (p : Pair L) (hd : Disjoint p.1 p.2) :
    positions (decode p) 1=p.2 := by
  ext i
  simp only [positions,mem_filter,mem_univ,true_and,decode]
  by_cases ht : i∈p.1
  · have ho : i∉p.2 := fun hi => Finset.disjoint_left.mp hd ht hi
    simp [ht,ho,Fin.ext_iff]
  · by_cases ho : i∈p.2 <;> simp [ht,ho,Fin.ext_iff]
end ThreeSum.TernaryTypeCardinality
