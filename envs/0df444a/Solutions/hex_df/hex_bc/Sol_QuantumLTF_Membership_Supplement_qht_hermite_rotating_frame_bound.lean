-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_hermite_rotating_frame_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T11:40:47.615346+00:00
-- url     : https://prove2.me/submissions/0ef413d2-2992-4e0c-a8a9-817184bd8391

import Mathlib
open Set Complex
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem close_to_initial {W V : ℝ → ℂ} {L e : ℝ} (hL : 0 ≤ L) (he : 0 ≤ e)
    (hsmall : e*L ≤ 1/2)
    (hder : ∀ x ∈ Icc (-L) L, HasDerivAt W (V x) x)
    (hb : ∀ x ∈ Icc (-L) L, ‖V x‖ ≤ e*‖W x‖) :
    ∀ x ∈ Icc (-L) L, ‖W x-W 0‖ ≤ 2*e*L*‖W 0‖ := by
  let J := Icc (-L) L
  have hz : (0:ℝ) ∈ J := ⟨neg_nonpos.mpr hL,hL⟩
  have hcont : ContinuousOn (fun x => ‖W x‖) J :=
    (fun x hx => (hder x hx).continuousAt.continuousWithinAt.norm)
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn (show J.Nonempty from ⟨0,hz⟩) hcont
  let M := ‖W y‖
  have H (x : ℝ) (hx : x ∈ J) : ‖W x-W 0‖ ≤ e*L*M := by
    have H' := (convex_Icc (-L) L).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hder z hz).hasDerivWithinAt)
      (fun z hz => (hb z hz).trans (mul_le_mul_of_nonneg_left (hmax hz) he)) hz hx
    have Hx : ‖x-(0:ℝ)‖ ≤ L := by
      rw [sub_zero,Real.norm_eq_abs]
      exact abs_le.mpr hx
    calc
      _ ≤ (e*M)*‖x-0‖ := H'
      _ ≤ (e*M)*L := mul_le_mul_of_nonneg_left Hx (mul_nonneg he (norm_nonneg _))
      _ = _ := by ring
  have Hy : M ≤ ‖W 0‖+e*L*M := calc
    ‖W y‖ = ‖(W y-W 0)+W 0‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by linarith [H y hy])
  have hM : M ≤ 2*‖W 0‖ := by
    have hm := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ M from norm_nonneg (W y))
    linarith
  intro x hx
  calc
    _ ≤ e*L*M := H x hx
    _ ≤ e*L*(2*‖W 0‖) := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = _ := by ring

theorem solution
    (θ p e : ℝ → ℝ) (w : ℝ → ℂ) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hsmall : ε*L ≤ 1/2) (hθ₀ : θ 0 = 0)
    (hθ : ∀ x ∈ Icc (-L) L, HasDerivAt θ (p x) x)
    (hew : ∀ x ∈ Icc (-L) L, |e x| ≤ ε)
    (hw : ∀ x ∈ Icc (-L) L,
      HasDerivAt w (-I*(p x:ℂ)*w x+I*(e x:ℂ)*(w x).re) x) :
    ∀ x ∈ Icc (-L) L, ‖w x-Complex.exp (-(θ x:ℂ)*I)*w 0‖ ≤ 2*ε*L*‖w 0‖ := by
  let F (x : ℝ) := Complex.exp ((θ x:ℂ)*I)
  let W (x : ℝ) := F x*w x
  let V (x : ℝ) := F x*I*(e x:ℂ)*(w x).re
  have hF (x : ℝ) : ‖F x‖ = 1 := by simp [F,Complex.norm_exp,Complex.mul_re]
  have hW (x : ℝ) (hx : x ∈ Icc (-L) L) : HasDerivAt W (V x) x := by
    have G : HasDerivAt F (F x*((p x:ℂ)*I)) x :=
      (((hθ x hx).ofReal_comp.mul_const I).cexp)
    have H := G.mul (hw x hx)
    have H' : (F x * (↑(p x)*I))*w x+
      F x *(-I*↑(p x)*w x+I*↑(e x)*↑(w x).re) = V x := by unfold V; ring
    exact H' ▸ H
  have hv (x : ℝ) (hx : x ∈ Icc (-L) L) : ‖V x‖ ≤ ε*‖W x‖ := by
    unfold V W
    simp only [norm_mul,hF,norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul]
    exact mul_le_mul (hew x hx) (Complex.abs_re_le_norm _) (abs_nonneg _) hε
  have hzero : W 0 = w 0 := by simp [W,F,hθ₀]
  intro x hx
  have H := close_to_initial hL hε hsmall hW hv x hx
  rw [hzero] at H
  have hinv : Complex.exp (-(θ x:ℂ)*I)*F x = 1 := by
    unfold F
    rw [← Complex.exp_add,show -(θ x:ℂ)*I + (θ x:ℂ)*I = 0 by ring,Complex.exp_zero]
  have He : (w x-Complex.exp (-(θ x:ℂ)*I)*w 0)*F x = W x-w 0 := by
    unfold W
    rw [sub_mul,mul_comm (w x),show
      (Complex.exp (-(θ x:ℂ)*I)*w 0)*F x =
      (Complex.exp (-(θ x:ℂ)*I)*F x)*w 0 by ring,hinv,one_mul]
  have hnorm : ‖w x-Complex.exp (-(θ x:ℂ)*I)*w 0‖ = ‖W x-w 0‖ := by
    rw [← He,norm_mul,hF,mul_one]
  exact hnorm.trans_le H
