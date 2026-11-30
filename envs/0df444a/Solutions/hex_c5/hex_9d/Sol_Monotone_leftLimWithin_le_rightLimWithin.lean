-- Prove2me | solution 1 for Monotone.leftLimWithin_le_rightLimWithin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:45:45.587379+00:00
-- url     : https://prove2.me/submissions/ef28064e-00f7-4572-a103-528c62bef892

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_85.hex_b0.Thm_Monotone_le_rightLimWithin
import Theorems.hex_1b.hex_d9.Thm_Monotone_leftLimWithin_le
import Theorems.hex_b4.hex_56.Thm_Monotone_rightLimWithin
open Set Filter
open Topology
section
variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]
open Function
end
open Function
open Monotone
variable {α β : Type*} [LinearOrder α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
  [OrderTopology β] {f : α → β} (hf : Monotone f) {s : Set α} {x y : α}
include hf
theorem solution (h : x ≤ y) :
    leftLimWithin f s x ≤ rightLimWithin f s y :=
  (hf.leftLimWithin_le le_rfl).trans (hf.le_rightLimWithin h)
