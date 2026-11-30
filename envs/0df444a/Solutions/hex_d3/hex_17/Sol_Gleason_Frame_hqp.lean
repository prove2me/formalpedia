-- Prove2me | solution 1 for Gleason.Frame.hqp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:01:45.339485+00:00
-- url     : https://prove2.me/submissions/3c9a1a98-f84b-476e-aea8-b3530dd27323

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.Frame
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r)
include F
namespace Gleason.Frame
theorem _root_.solution : ⟪q, p⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.hpq
end Gleason.Frame
