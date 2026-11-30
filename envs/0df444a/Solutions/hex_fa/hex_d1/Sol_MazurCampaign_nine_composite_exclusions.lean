-- Prove2me | solution 1 for MazurCampaign.nine_composite_exclusions
-- status  : ACCEPTED   (prove)
-- author  : @Vas
-- created : 2026-10-06T09:27:56.650984+00:00
-- url     : https://prove2.me/submissions/9b900bd7-b3ae-48ec-9c0e-e032a7823f96

import Mathlib
import Definitions.hex_de.hex_e7.Def_MazurCampaign_group_constraints
import Theorems.hex_5f.hex_82.Thm_MazurCampaign_no_order_fourteen
import Theorems.hex_4e.hex_25.Thm_MazurCampaign_no_order_fifteen
import Theorems.hex_89.hex_c2.Thm_MazurCampaign_no_order_sixteen
import Theorems.hex_f4.hex_04.Thm_MazurCampaign_no_order_eighteen
import Theorems.hex_6f.hex_83.Thm_MazurCampaign_no_order_twenty
import Theorems.hex_ac.hex_b6.Thm_MazurCampaign_no_order_twenty_one
import Theorems.hex_9c.hex_8e.Thm_MazurCampaign_no_order_twenty_four
import Theorems.hex_68.hex_37.Thm_MazurCampaign_no_order_twenty_seven
import Theorems.hex_65.hex_35.Thm_MazurCampaign_no_order_forty_nine

theorem solution (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∀ n ∈ ({14, 15, 16, 18, 20, 21, 24, 27, 49} : Finset ℕ),
      ∀ x : MazurCampaign.RationalTorsion E, addOrderOf x ≠ n := by
  intro n hn x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MazurCampaign.no_order_fourteen E x
  · exact MazurCampaign.no_order_fifteen E x
  · exact MazurCampaign.no_order_sixteen E x
  · exact MazurCampaign.no_order_eighteen E x
  · exact MazurCampaign.no_order_twenty E x
  · exact MazurCampaign.no_order_twenty_one E x
  · exact MazurCampaign.no_order_twenty_four E x
  · exact MazurCampaign.no_order_twenty_seven E x
  · exact MazurCampaign.no_order_forty_nine E x

#print axioms solution
