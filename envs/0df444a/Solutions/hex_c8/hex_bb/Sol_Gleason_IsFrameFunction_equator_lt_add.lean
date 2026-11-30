-- Prove2me | solution 1 for Gleason.IsFrameFunction.equator_lt_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:41:14.978045+00:00
-- url     : https://prove2.me/submissions/4066c787-6ab7-404f-b0c7-77b720bfea94

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Theorems.hex_fd.hex_2d.Thm_Gleason_IsFrameFunction_exists_orthogonal_lt


set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W m : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
namespace Gleason.IsFrameFunction
theorem _root_.solution (hf : IsFrameFunction ℝ f W) (hp : ‖p‖ = 1) {M ξ : ℝ}
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ M) (hpξ : M - ξ < f p)
    (hE : ∀ e ∈ equator p, f e = m) {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    m - ξ < f u := by
  by_contra hle
  push Not at hle
  obtain ⟨t, ht, hpt, hft⟩ := hf.exists_orthogonal_lt hM (m := f u)
    (fun δ hδ => ⟨u, hu, by linarith⟩) (ξ := ξ) hp hpξ
  have := hE t ⟨ht, hpt⟩
  linarith
end Gleason.IsFrameFunction
