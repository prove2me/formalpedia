-- Prove2me | solution 1 for ThreeSum.TernaryCoverRegularity.swapEdge_swapEdge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:11:51.298843+00:00
-- url     : https://prove2.me/submissions/6218e4fd-44a6-4cac-886a-d21f4cd58dab

import Definitions.hex_83.hex_52.Def_Submission_ThreeSum_TernaryCoverLocal
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic
import Definitions.hex_8f.hex_c6.Def_Submission_ThreeSum_TernaryCoverRegularity
import Theorems.hex_5e.hex_f7.Thm_ThreeSum_TernaryCoverRegularity_left_mapEdge
import Theorems.hex_d6.hex_19.Thm_ThreeSum_TernaryCoverRegularity_right_mapEdge
import Theorems.hex_e2.hex_12.Thm_ThreeSum_TernaryCoverRegularity_output_mapEdge
import Theorems.hex_e8.hex_07.Thm_ThreeSum_TernaryCoverRegularity_reindex_symm
import Theorems.hex_21.hex_52.Thm_P2M_ThreeSum_TernaryCoverRegularity_reindex_symm__dc387cbb7851
import Theorems.hex_90.hex_54.Thm_ThreeSum_TernaryCoverRegularity_mapEdge_symm
import Theorems.hex_76.hex_e2.Thm_P2M_ThreeSum_TernaryCoverRegularity_mapEdge_symm__4d2d267acd4d
import Theorems.hex_cd.hex_34.Thm_ThreeSum_TernaryCoverRegularity_left_swapEdge
import Theorems.hex_cd.hex_a1.Thm_ThreeSum_TernaryCoverRegularity_right_swapEdge
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
attribute [local simp] ThreeSum.HashFamily.hashMap_apply


attribute [local simp] ThreeSum.TernaryCoverRegularity.left_mapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.right_mapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.output_mapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.reindex_symm
attribute [local simp] ThreeSum.TernaryCoverRegularity.reindex_symm'
attribute [local simp] ThreeSum.TernaryCoverRegularity.mapEdge_symm
attribute [local simp] ThreeSum.TernaryCoverRegularity.mapEdge_symm'
attribute [local simp] ThreeSum.TernaryCoverRegularity.left_swapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.right_swapEdge

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryCoverRegularity
open Finset TernaryJointType TernaryCoverLocal
variable {L : ℕ}
namespace ThreeSum.TernaryCoverRegularity
theorem _root_.solution {α π : DigitType} (e : LocalEdge L α π) :
    swapEdge (swapEdge e) = e := by apply Subtype.ext; rfl
end ThreeSum.TernaryCoverRegularity
