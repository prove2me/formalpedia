-- Prove2me | solution 1 for Gleason.Frame.hrq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:02:07.453798+00:00
-- url     : https://prove2.me/submissions/299e6098-3d73-48be-83a5-9ec4a6c9df64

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
theorem _root_.solution : ⟪r, q⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.hqr
end Gleason.Frame
