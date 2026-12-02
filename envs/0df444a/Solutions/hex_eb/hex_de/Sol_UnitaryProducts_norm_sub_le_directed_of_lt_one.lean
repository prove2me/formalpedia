-- Prove2me | solution 1 for UnitaryProducts.norm_sub_le_directed_of_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:19:59.72889+00:00
-- url     : https://prove2.me/submissions/6c49d4fb-958f-4021-af57-a574417ed369

module
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_63.hex_64.Def_UnitaryProducts_Spectral_ProjectionGeometry
public import Theorems.hex_be.hex_06.Thm_UnitaryProducts_ProjectionGeometry_directed_le_of_orthogonal_inf_eq_bot
public import Theorems.hex_96.hex_34.Thm_UnitaryProducts_norm_sub_le_max_of_isStarProjection


set_option autoImplicit true
@[expose] public section
public section
open scoped InnerProductSpace Matrix.Norms.L2Operator
open UnitaryProducts
namespace UnitaryProducts
theorem _root_.solution {d : ℕ}
    {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hclose : ‖P - Q‖ < 1) :
    ‖P - Q‖ ≤ ‖(1 - Q) * P‖ := by
  let T := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  have hPT : IsStarProjection (T P) := ⟨hP.isIdempotentElem.map T, hP.isSelfAdjoint.map T⟩
  have hQT : IsStarProjection (T Q) := ⟨hQ.isIdempotentElem.map T, hQ.isSelfAdjoint.map T⟩
  obtain ⟨hU, heP⟩ := isStarProjection_iff_eq_starProjection_range.mp hPT
  obtain ⟨hV, heQ⟩ := isStarProjection_iff_eq_starProjection_range.mp hQT
  let U := (T P).toLinearMap.range
  let V := (T Q).toLinearMap.range
  -- `‖P - Q‖ < 1` forces `ran(P)ᗮ ⊓ ran(Q) = ⊥`: there `(P - Q)x = -x`.
  have hi : U.orthogonal ⊓ V = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hPx : T P x = 0 := by
      rw [heP]; exact (Submodule.starProjection_apply_eq_zero_iff U).mpr hx.1
    have hQx : T Q x = x := by
      rw [heQ]
      exact Submodule.starProjection_eq_self_iff.mpr hx.2
    have hnorm : ‖x‖ ≤ ‖P - Q‖ * ‖x‖ := by
      have hv := (T (P-Q)).le_opNorm x
      rw [Matrix.l2_opNorm_toEuclideanCLM, map_sub, ContinuousLinearMap.sub_apply,
        hPx, hQx, zero_sub, norm_neg] at hv
      exact hv
    have hx0 : x = 0 := by
      by_contra hn
      have ht := mul_lt_mul_of_pos_right hclose (norm_pos_iff.mpr hn)
      rw [one_mul] at ht
      exact (not_lt_of_ge hnorm) ht
    exact hx0
  -- So `‖(1 - P)Q‖ ≤ ‖(1 - Q)P‖`, and `‖P - Q‖` is at most the larger of the two.
  have hrev := ProjectionGeometry.directed_le_of_orthogonal_inf_eq_bot U V hi
  rw [Submodule.starProjection_orthogonal', Submodule.starProjection_orthogonal',
    ← heP, ← heQ] at hrev
  have ht₁ : (1 - T P).comp (T Q) = T ((1-P)*Q) := by rw [map_mul, map_sub, map_one]; rfl
  have ht₂ : (1 - T Q).comp (T P) = T ((1-Q)*P) := by rw [map_mul, map_sub, map_one]; rfl
  rw [ht₁, ht₂, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM] at hrev
  exact (norm_sub_le_max_of_isStarProjection hP hQ).trans (max_le le_rfl hrev)
end UnitaryProducts
