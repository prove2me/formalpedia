-- Prove2me | solution 1 for Gleason.inner_cross_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:52:48.667242+00:00
-- url     : https://prove2.me/submissions/a792da4b-320a-4cfe-83ff-3af5b05d23e2

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_32.hex_a4.Thm_Gleason_real_inner_eq_dotProduct


set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross v w⟫_ℝ = ⟪w, cross u v⟫_ℝ := by
  rw [real_inner_eq_dotProduct, real_inner_eq_dotProduct, coe_cross, coe_cross,
    triple_product_permutation (⇑u) (⇑v) (⇑w), triple_product_permutation (⇑v) (⇑w) (⇑u)]
end Gleason
