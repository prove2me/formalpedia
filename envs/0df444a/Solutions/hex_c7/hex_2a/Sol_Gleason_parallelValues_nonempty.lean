-- Prove2me | solution 1 for Gleason.parallelValues_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:38:11.609039+00:00
-- url     : https://prove2.me/submissions/accd6745-5c85-4dfd-92a1-d2e68d6fccc0

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Theorems.hex_d1.hex_45.Thm_Gleason_exists_frame_of_latitudes

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → ℝ} {l : ℝ}
namespace Gleason
theorem _root_.solution (hp : ‖p‖ = 1) (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    (parallelValues p f l).Nonempty := by
  obtain ⟨q, -, hqN, hq0, -, -⟩ := exists_frame_of_latitudes hp hl.1
    (by linarith [hl.2] : 0 ≤ 1 - l) le_rfl (by ring)
  exact ⟨f (q 0), q 0, ⟨hqN 0, hq0⟩, rfl⟩
end Gleason
