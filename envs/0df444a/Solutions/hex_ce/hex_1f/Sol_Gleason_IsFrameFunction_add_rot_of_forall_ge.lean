-- Prove2me | solution 1 for Gleason.IsFrameFunction.add_rot_of_forall_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:50:30.614064+00:00
-- url     : https://prove2.me/submissions/848d5a0c-c9d9-43b7-abe1-949634ade9fd

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_3a.hex_80.Thm_Gleason_IsFrameFunction_add_rot_of_forall_le
public import Theorems.hex_bc.hex_21.Thm_Gleason_IsFrameFunction_neg
public import Theorems.hex_1b.hex_33.Thm_Gleason_IsQuadraticLike_neg


set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
namespace Gleason.IsFrameFunction
theorem _root_.solution (hf : IsFrameFunction ℝ f W) {r : EuclideanSpace ℝ (Fin 3)}
    (hr : ‖r‖ = 1) (hm : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f r ≤ f u) :
    ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 →
      f s + f (rot r s) = (W - f r) - (W - 3 * f r) * latitude r s := by
  intro s hs
  have h := hf.neg.add_rot_of_forall_le hr
    (fun u hu => by show -f u ≤ -f r; linarith [hm u hu]) s hs
  beta_reduce at h
  linarith
end Gleason.IsFrameFunction
