-- Prove2me | solution 1 for Gleason.cross_cross_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:19:56.840234+00:00
-- url     : https://prove2.me/submissions/1c157410-14c4-486e-8eba-0e17cfac7a5c

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_22.hex_99.Thm_Gleason_ext_coe
public import Theorems.hex_32.hex_a4.Thm_Gleason_real_inner_eq_dotProduct


set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross (cross u v) w = ⟪u, w⟫_ℝ • v - ⟪v, w⟫_ℝ • u := by
  apply ext_coe
  rw [coe_cross, coe_cross, cross_cross_eq_smul_sub_smul, WithLp.ofLp_sub, WithLp.ofLp_smul,
    WithLp.ofLp_smul, real_inner_eq_dotProduct, real_inner_eq_dotProduct]
end Gleason
