-- Prove2me | solution 1 for Gleason.inner_sq_eq_half_of_vanish
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:25.46756+00:00
-- url     : https://prove2.me/submissions/bee66e3f-8d85-44a2-8ebf-03fa0faed065

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_cc.hex_7c.Thm_Gleason_inner_cross_perm
public import Theorems.hex_68.hex_83.Thm_Gleason_Frame_hpp
public import Theorems.hex_34.hex_fd.Thm_Gleason_inner_rot_eq_inner_rotInv
public import Theorems.hex_3a.hex_24.Thm_Gleason_norm_rotInv
public import Theorems.hex_53.hex_65.Thm_Gleason_exists_unit_orthogonal
public import Theorems.hex_ff.hex_21.Thm_Gleason_inner_cross_cross
public import Theorems.hex_a2.hex_63.Thm_Gleason_inner_cross_left
public import Theorems.hex_33.hex_02.Thm_Gleason_inner_cross_right
public import Theorems.hex_8f.hex_bb.Thm_Gleason_norm_rot


set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p' n : EuclideanSpace ℝ (Fin 3)} {M' : ℝ} (hp' : ‖p'‖ = 1) (hM' : M' ≠ 0)
    (hid : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 →
      h s + h (rot p' s) = M' * (3 * ⟪p', s⟫_ℝ ^ 2 - 1))
    (hn : ‖n‖ = 1) (hz : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → ⟪n, s⟫_ℝ = 0 → h s = 0) :
    ⟪p', n⟫_ℝ ^ 2 = 1 / 2 := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ⟪p', n⟫_ℝ := ⟨_, rfl⟩
  have ha1 : a ^ 2 ≤ 1 := by
    rw [ha, ← sq_abs]
    calc |⟪p', n⟫_ℝ| ^ 2 ≤ (‖p'‖ * ‖n‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p' n) 2
      _ = 1 := by rw [hp', hn]; norm_num
  have hpp : ⟪p', p'⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp']; norm_num
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hprot : ∀ t, ⟪p', rot p' t⟫_ℝ = ⟪p', t⟫_ℝ := fun t => by
    rw [rot, inner_add_right, real_inner_smul_right, hpp, inner_cross_left]; ring
  rcases eq_or_lt_of_le ha1 with h1 | h1
  · -- `n = ± p'`: the whole equator of `p'` is a circle of zeros, so `M' = 0`
    exfalso
    have hnp : n = a • p' := by
      have h2 : ‖n - a • p'‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm p' n, ← ha, norm_smul, hn,
          hp', Real.norm_eq_abs, mul_one, sq_abs, one_pow]
        linear_combination (-1 : ℝ) * h1
      exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2))
    obtain ⟨t, ht, hpt⟩ := exists_unit_orthogonal p'
    have hz1 : h t = 0 := hz t ht (by rw [hnp, real_inner_smul_left, hpt, mul_zero])
    have hz2 : h (rot p' t) = 0 := hz _ (norm_rot hp' ht) (by
      rw [hnp, real_inner_smul_left, hprot, hpt, mul_zero])
    have := hid t ht
    rw [hz1, hz2, hpt] at this
    exact hM' (by linear_combination this)
  · -- the point `t ∝ n × rotInv p' n` and its rotation both lie on the circle
    obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 3), w = rotInv p' n := ⟨_, rfl⟩
    have hw1 : ‖w‖ = 1 := by rw [hw]; exact norm_rotInv hp' hn
    have hww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw1]; norm_num
    have hnw : ⟪n, w⟫_ℝ = a ^ 2 := by
      rw [hw, rotInv, inner_sub_right, real_inner_smul_right, inner_cross_right,
        real_inner_comm p' n, ← ha]
      ring
    have hcross : ⟪cross p' n, cross p' n⟫_ℝ = 1 - a ^ 2 := by
      rw [inner_cross_cross, hpp, hnn, ← ha, real_inner_comm p' n, ← ha]; ring
    obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x = cross n w := ⟨_, rfl⟩
    have hxx : ⟪x, x⟫_ℝ = 1 - a ^ 4 := by
      rw [hx, inner_cross_cross, hnn, hww, real_inner_comm n w, hnw]; ring
    have h7 : (0 : ℝ) < 1 - a ^ 2 := by linarith
    have h8 : (0 : ℝ) < 1 + a ^ 2 := by positivity
    have hxpos : 0 < ⟪x, x⟫_ℝ := by
      rw [hxx, show (1 : ℝ) - a ^ 4 = (1 - a ^ 2) * (1 + a ^ 2) by ring]
      exact mul_pos h7 h8
    have hxn : 0 < ‖x‖ := by
      rw [real_inner_self_eq_norm_sq] at hxpos
      nlinarith [norm_nonneg x]
    have hpx : ⟪p', x⟫_ℝ = -(1 - a ^ 2) := by
      rw [hx, inner_cross_perm, hw, rotInv, inner_sub_left, real_inner_smul_left,
        inner_cross_left, hcross]
      ring
    obtain ⟨t, ht⟩ : ∃ t : EuclideanSpace ℝ (Fin 3), t = (‖x‖⁻¹ : ℝ) • x := ⟨_, rfl⟩
    have ht1 : ‖t‖ = 1 := by
      rw [ht, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxn), inv_mul_cancel₀ hxn.ne']
    have hnt : ⟪n, t⟫_ℝ = 0 := by
      rw [ht, real_inner_smul_right, hx, inner_cross_left, mul_zero]
    have hwt : ⟪w, t⟫_ℝ = 0 := by
      rw [ht, real_inner_smul_right, hx, inner_cross_right, mul_zero]
    have hz1 : h t = 0 := hz t ht1 hnt
    have hz2 : h (rot p' t) = 0 := hz _ (norm_rot hp' ht1) (by
      rw [inner_rot_eq_inner_rotInv, ← hw]; exact hwt)
    have hid' := hid t ht1
    rw [hz1, hz2] at hid'
    have h3 : ⟪p', t⟫_ℝ ^ 2 = 1 / 3 := by
      have : M' * (3 * ⟪p', t⟫_ℝ ^ 2 - 1) = 0 := by linarith
      have h4 := (mul_eq_zero.mp this).resolve_left hM'
      linarith
    -- `⟪p', t⟫² (1 + a²) = (1 − a²)`
    have h9 : (1 : ℝ) - a ^ 4 ≠ 0 := by rw [hxx] at hxpos; exact hxpos.ne'
    have h5 : ⟪p', t⟫_ℝ ^ 2 * (1 + a ^ 2) = 1 - a ^ 2 := by
      rw [ht, real_inner_smul_right, hpx, mul_pow, inv_pow, ← real_inner_self_eq_norm_sq, hxx,
        neg_sq, inv_mul_eq_div, div_mul_eq_mul_div, div_eq_iff h9]
      ring
    rw [h3] at h5
    rw [← ha]
    linarith
end Gleason
