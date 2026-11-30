-- Prove2me | solution 1 for Gleason.Frame.eq_of_inner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T18:58:29.782597+00:00
-- url     : https://prove2.me/submissions/8b1b2cde-bf85-4c73-b0d5-bb6611569932

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_2d.hex_c3.Thm_Gleason_Frame_expand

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
theorem _root_.solution {a b : EuclideanSpace ℝ (Fin 3)} (h1 : ⟪p, a⟫_ℝ = ⟪p, b⟫_ℝ)
    (h2 : ⟪q, a⟫_ℝ = ⟪q, b⟫_ℝ) (h3 : ⟪r, a⟫_ℝ = ⟪r, b⟫_ℝ) : a = b := by
  calc a = ⟪p, a⟫_ℝ • p + ⟪q, a⟫_ℝ • q + ⟪r, a⟫_ℝ • r := F.expand a
    _ = ⟪p, b⟫_ℝ • p + ⟪q, b⟫_ℝ • q + ⟪r, b⟫_ℝ • r := by rw [h1, h2, h3]
    _ = b := (F.expand b).symm
end Gleason.Frame
