-- Prove2me | solution 1 for Antitone.continuousWithinAt_Ioi_iff_rightLimWithin_eq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:55:41.072988+00:00
-- url     : https://prove2.me/submissions/2568796a-6c9c-431f-8b41-a6fa631eea8f

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_9e.hex_e9.Thm_Monotone_continuousWithinAt_Ioi_iff_rightLimWithin_eq
open Set Filter
open Topology
section
variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]
open Function
end
open Function
namespace Monotone
variable {α β : Type*} [LinearOrder α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
  [OrderTopology β] {f : α → β} (hf : Monotone f) {s : Set α} {x y : α}
include hf
variable [TopologicalSpace α] [OrderTopology α]
end Monotone
open Antitone
variable {α β : Type*} [LinearOrder α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
  [OrderTopology β] {f : α → β} (hf : Antitone f) {s : Set α} {x y : α}
include hf
variable [TopologicalSpace α] [OrderTopology α]
theorem solution :
    ContinuousWithinAt f (Ioi x ∩ s) x ↔ rightLimWithin f s x = f x :=
  hf.dual_right.continuousWithinAt_Ioi_iff_rightLimWithin_eq
