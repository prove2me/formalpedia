-- Prove2me | solution 1 for SmaleMeanValue.smale_mean_value_conjecture_optimal
-- status  : ACCEPTED   (disprove)
-- author  : @soup
-- created : 2026-12-18T11:03:29.475818+00:00
-- url     : https://prove2.me/submissions/76a6d3bc-618c-4cfb-9c21-34e2a6779f56

import Mathlib

open Polynomial

/-
Smale's mean value conjecture (K = 1): disproof
Copyright 2026 Tom Adamczewski / Epoch AI
SPDX-License-Identifier: Apache-2.0 (license reproduced below)

Adapted from MeanValueProblem/Resolutions/MeanValueProblem.lean at
https://github.com/tadamcz/mean-value-problem/tree/15e07155da81c4bff042981aa031575f2896e341
The Lean proof was produced by a pre-release version of GPT-6 Astra (OpenAI)
in Epoch AI's LeanOpenProblems harness. The original benchmark statement was
from Formal Conjectures, copyright 2025 The Formal Conjectures Authors.

Changes: port to Mathlib 0df444a, remove unused geometry, normalize the
approximant by adding a constant, and disprove the degree-dependent bound
directly at the original base point, without translating the polynomial.
-/

/-! The base point `z0` is interior to the quartic lemniscate `K`, but lies
on the outward normal at `1`. In the disk coordinate `W` this makes
`Jfun 1` negative real. The boundary jet keeps the derivative of `modelF`
nonzero, while the Blaschke factor expands all boundary secants. -/

namespace SmaleConstruction

noncomputable def z0 : ℂ := 33 / 32 + 2 * Complex.I
noncomputable def radius : ℝ := Real.sqrt 4097
noncomputable def q : ℂ[X] := C ((radius : ℂ)⁻¹) * (X ^ 4 + C (64 * Complex.I))
def K : Set ℂ := {z | ‖q.eval z‖ ≤ 1}
noncomputable def xPoly : ℂ[X] := C ((4097 : ℂ)⁻¹) * (C (64 * Complex.I) * X ^ 4 - C 4096)
noncomputable def S (x : ℂ) : ℂ := (1 + x) ^ (-(1 : ℂ) / 4)
noncomputable def W (z : ℂ) : ℂ := z * S (xPoly.eval z) / S (xPoly.eval 1)
noncomputable def T : ℂ := (64 * Complex.I) / (1 + 64 * Complex.I)
noncomputable def Phi (w : ℂ) : ℂ := w * S (-T * w ^ 4) / S (-T)
noncomputable def Jfun (w : ℂ) : ℂ :=
  w * (1 - T * w ^ 4) - z0 * S (-T) * (1 - T * w ^ 4) / S (-T * w ^ 4)
noncomputable def blaschke (r : ℝ) (w : ℂ) : ℂ := (w - (r : ℂ)) / (1 - (r : ℂ) * w)
noncomputable def modelG (r : ℝ) (z : ℂ) : ℂ := blaschke r (W z) / blaschke r (W z0)
noncomputable def modelF (r : ℝ) (z : ℂ) : ℂ := (z - z0) * modelG r z
noncomputable def basePolynomial (g : ℂ[X]) : ℂ[X] := (X - C z0) * g

open Complex Set Metric
open scoped Topology

noncomputable section

/- ## The analytic fourth root -/

lemma one_add_ne_zero_of_norm_lt_one {x : ℂ} (hx : ‖x‖ < 1) : 1 + x ≠ 0 :=
  Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one hx)

lemma S_ne_zero {x : ℂ} (hx : ‖x‖ < 1) : S x ≠ 0 := by
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (one_add_ne_zero_of_norm_lt_one hx))

lemma S_pow_four (x : ℂ) : S x ^ 4 = (1 + x)⁻¹ := by
  unfold S
  rw [← Complex.cpow_mul_nat]
  norm_num [Complex.cpow_neg_one]

lemma hasDerivAt_S {x : ℂ} (hx : ‖x‖ < 1) :
    HasDerivAt S (-S x / (4 * (1 + x))) x := by
  have h := ((hasDerivAt_id x).const_add 1).cpow_const
    (c := -(1 : ℂ) / 4) (Complex.mem_slitPlane_of_norm_lt_one hx)
  dsimp only [id] at h
  convert! h using 1
  rw [Complex.cpow_sub _ _ (one_add_ne_zero_of_norm_lt_one hx), Complex.cpow_one]
  dsimp [S]
  field_simp

lemma analyticAt_S {x : ℂ} (hx : ‖x‖ < 1) : AnalyticAt ℂ S x :=
  (analyticAt_const.add analyticAt_id).cpow analyticAt_const
    (Complex.mem_slitPlane_of_norm_lt_one hx)

lemma continuousAt_S {x : ℂ} (hx : ‖x‖ < 1) : ContinuousAt S x :=
  (hasDerivAt_S hx).continuousAt

/- ## The polynomial sublevel -/

lemma radius_pos : 0 < radius := by
  exact Real.sqrt_pos.2 (by norm_num)

lemma radius_ne_zero : radius ≠ 0 := ne_of_gt radius_pos

lemma radius_sq : radius ^ 2 = 4097 := by
  exact Real.sq_sqrt (by norm_num)

lemma radius_gt_64 : 64 < radius := by
  nlinarith [radius_sq, radius_pos]

lemma radius_lt_65 : radius < 65 := by
  nlinarith [radius_sq, radius_pos]

lemma radius_coe_ne_zero : (radius : ℂ) ≠ 0 := by
  exact_mod_cast radius_ne_zero

lemma radius_coe_sq : (radius : ℂ) ^ 2 = 4097 := by
  exact_mod_cast radius_sq

lemma q_eval (z : ℂ) : q.eval z = (z ^ 4 + 64 * I) / radius := by
  simp [q, div_eq_mul_inv, mul_comm]

lemma xPoly_eval (z : ℂ) : xPoly.eval z = (64 * I * z ^ 4 - 4096) / 4097 := by
  simp [xPoly, div_eq_mul_inv, mul_comm]

lemma q_eval_norm (z : ℂ) : ‖q.eval z‖ = ‖z ^ 4 + 64 * I‖ / radius := by
  rw [q_eval, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos radius_pos]

lemma mem_K_iff (z : ℂ) : z ∈ K ↔ ‖z ^ 4 + 64 * I‖ ≤ radius := by
  change ‖q.eval z‖ ≤ 1 ↔ _
  rw [q_eval_norm, div_le_iff₀ radius_pos, one_mul]

lemma mem_K_iff_normSq (z : ℂ) : z ∈ K ↔ Complex.normSq (z ^ 4 + 64 * I) ≤ 4097 := by
  rw [mem_K_iff, ← radius_sq, ← Complex.sq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) radius_pos.le).symm

lemma q_norm_lt_one_iff (z : ℂ) : ‖q.eval z‖ < 1 ↔ ‖z ^ 4 + 64 * I‖ < radius := by
  rw [q_eval_norm, div_lt_iff₀ radius_pos, one_mul]

lemma q_norm_lt_one_iff_normSq (z : ℂ) :
    ‖q.eval z‖ < 1 ↔ Complex.normSq (z ^ 4 + 64 * I) < 4097 := by
  rw [q_norm_lt_one_iff, ← radius_sq, ← Complex.sq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) radius_pos.le).symm

/-- The norm of the constant term of the defining quartic. -/
def tau : ℝ := 64 / radius

lemma tau_pos : 0 < tau := div_pos (by norm_num) radius_pos

lemma tau_lt_one : tau < 1 := by
  rw [tau, div_lt_one radius_pos]
  exact radius_gt_64

lemma q_zero_norm : ‖q.eval 0‖ = tau := by
  simp [q_eval_norm, tau]

lemma q_z0_norm_lt_tau : ‖q.eval z0‖ < tau := by
  have hs : Complex.normSq (z0 ^ 4 + 64 * I) < (64 : ℝ) ^ 2 := by
    norm_num [z0, Complex.normSq_apply, pow_succ, Complex.mul_re, Complex.mul_im]
  have hn : ‖z0 ^ 4 + 64 * I‖ < (64 : ℝ) := by
    rw [← Complex.sq_norm] at hs
    nlinarith [norm_nonneg (z0 ^ 4 + 64 * I)]
  rw [q_eval_norm]
  exact div_lt_div_of_pos_right hn radius_pos

lemma q_z0_norm_lt_one : ‖q.eval z0‖ < 1 := q_z0_norm_lt_tau.trans tau_lt_one


lemma norm_pow_four_le (z : ℂ) : ‖z‖ ^ 4 ≤ radius * ‖q.eval z‖ + 64 := by
  calc
    ‖z‖ ^ 4 = ‖z ^ 4‖ := (norm_pow _ _).symm
    _ = ‖(z ^ 4 + 64 * I) - 64 * I‖ := by ring_nf
    _ ≤ ‖z ^ 4 + 64 * I‖ + ‖64 * I‖ := norm_sub_le _ _
    _ = radius * ‖q.eval z‖ + 64 := by
      rw [q_eval_norm, mul_div_cancel₀ _ (ne_of_gt radius_pos)]
      norm_num

lemma norm_lt_four {z : ℂ} (hz : ‖q.eval z‖ ≤ 2) : ‖z‖ < 4 := by
  have hp : ‖z‖ ^ 4 ≤ radius * 2 + 64 := by
    linarith [norm_pow_four_le z, mul_le_mul_of_nonneg_left hz radius_pos.le]
  by_contra h
  have h4 : (4 : ℝ) ^ 4 ≤ ‖z‖ ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (le_of_not_gt h) 4
  linarith [radius_lt_65]

lemma isCompact_sublevel_two : IsCompact {z : ℂ | ‖q.eval z‖ ≤ 2} := by
  apply isCompact_iff_isClosed_bounded.mpr
  refine ⟨isClosed_le q.continuous.norm continuous_const, ?_⟩
  apply (isBounded_closedBall (x := (0 : ℂ)) (r := 4)).subset
  intro z hz
  simpa using (norm_lt_four hz).le

lemma isCompact_K : IsCompact K := by
  apply isCompact_sublevel_two.of_isClosed_subset
    (isClosed_le q.continuous.norm continuous_const)
  intro z hz
  exact (show ‖q.eval z‖ ≤ 1 from hz).trans (by norm_num)

lemma z0_mem_K : z0 ∈ K := q_z0_norm_lt_one.le

lemma q_one_norm : ‖q.eval 1‖ = 1 := by
  rw [q_eval_norm]
  have hn : ‖(1 : ℂ) ^ 4 + 64 * I‖ = radius := by
    rw [Complex.norm_def]
    congr 1
    norm_num [Complex.normSq_apply]
  rw [hn, div_self radius_ne_zero]

lemma one_mem_K : (1 : ℂ) ∈ K := q_one_norm.le

/- ## The constants and the domain of the coordinate -/

lemma normal_ne_zero : (1 + 64 * I : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num at this

lemma norm_normal : ‖(1 + 64 * I : ℂ)‖ = radius := by
  rw [Complex.norm_def]
  congr 1
  norm_num [Complex.normSq_apply]

lemma norm_T : ‖T‖ = 64 / radius := by
  rw [T, norm_div, norm_normal]
  norm_num

lemma norm_T_lt_one : ‖T‖ < 1 := by
  rw [norm_T, div_lt_iff₀ radius_pos, one_mul]
  exact radius_gt_64

lemma one_sub_T : 1 - T = (1 + 64 * I)⁻¹ := by
  unfold T
  field_simp [normal_ne_zero]
  ring

lemma S_neg_T_ne_zero : S (-T) ≠ 0 :=
  S_ne_zero (by simpa using norm_T_lt_one)

lemma xPoly_eq_q (z : ℂ) : xPoly.eval z = (64 * I / radius) * q.eval z := by
  rw [xPoly_eval, q_eval]
  field_simp
  rw [radius_coe_sq]
  ring_nf
  simp [I_sq, add_comm]

lemma norm_xPoly (z : ℂ) : ‖xPoly.eval z‖ = (64 / radius) * ‖q.eval z‖ := by
  rw [xPoly_eq_q, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos radius_pos]
  norm_num

lemma norm_xPoly_lt_one {z : ℂ} (hz : z ∈ K) : ‖xPoly.eval z‖ < 1 := by
  rw [norm_xPoly]
  calc
    _ ≤ (64 / radius) * 1 := mul_le_mul_of_nonneg_left hz (div_nonneg (by norm_num) radius_pos.le)
    _ < 1 := by simpa [norm_T] using norm_T_lt_one

lemma norm_xPoly_one_lt_one : ‖xPoly.eval 1‖ < 1 := norm_xPoly_lt_one one_mem_K

lemma S_xPoly_one_ne_zero : S (xPoly.eval 1) ≠ 0 := S_ne_zero norm_xPoly_one_lt_one

lemma one_add_xPoly (z : ℂ) :
    1 + xPoly.eval z = (1 + 64 * I * z ^ 4) / 4097 := by
  rw [xPoly_eval]
  ring

lemma coordinate_denom_ne_zero {z : ℂ} (hz : ‖xPoly.eval z‖ < 1) :
    1 + 64 * I * z ^ 4 ≠ 0 := by
  have h := one_add_ne_zero_of_norm_lt_one hz
  rw [one_add_xPoly] at h
  exact (div_ne_zero_iff.mp h).1

lemma norm_Phi_argument_lt_one {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖-T * w ^ 4‖ < 1 := by
  rw [norm_mul, norm_neg, norm_pow]
  calc
    ‖T‖ * ‖w‖ ^ 4 ≤ ‖T‖ * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hw) (norm_nonneg _)
    _ < 1 := by simpa using norm_T_lt_one

lemma Phi_denom_ne_zero {w : ℂ} (hw : ‖-T * w ^ 4‖ < 1) : 1 - T * w ^ 4 ≠ 0 := by
  simpa [sub_eq_add_neg] using one_add_ne_zero_of_norm_lt_one hw

/- ## Algebraic and differential formulas -/

@[simp] lemma Phi_one : Phi 1 = 1 := by simp [Phi, S_neg_T_ne_zero]

lemma W_pow_four (z : ℂ) :
    W z ^ 4 = (1 + 64 * I) * z ^ 4 / (1 + 64 * I * z ^ 4) := by
  rw [W, div_pow, mul_pow, S_pow_four, S_pow_four, one_add_xPoly, one_add_xPoly]
  norm_num
  field_simp

lemma Phi_pow_four (w : ℂ) :
    Phi w ^ 4 = (1 - T) * w ^ 4 / (1 - T * w ^ 4) := by
  rw [Phi, div_pow, mul_pow, S_pow_four, S_pow_four]
  simp only [neg_mul, ← sub_eq_add_neg]
  field_simp

lemma hasDerivAt_xPoly (z : ℂ) :
    HasDerivAt (fun z => xPoly.eval z) (256 * I * z ^ 3 / 4097) z := by
  convert! xPoly.hasDerivAt z using 1
  simp [xPoly]
  ring

lemma hasDerivAt_W {z : ℂ} (hz : ‖xPoly.eval z‖ < 1) :
    HasDerivAt W (S (xPoly.eval z) / (S (xPoly.eval 1) * (1 + 64 * I * z ^ 4))) z := by
  have h := ((hasDerivAt_id z).mul ((hasDerivAt_S hz).comp z (hasDerivAt_xPoly z))).div_const
    (S (xPoly.eval 1))
  convert! h using 1
  simp only [Function.comp_apply, id_eq, one_mul]
  rw [one_add_xPoly]
  field_simp [S_xPoly_one_ne_zero, coordinate_denom_ne_zero hz]
  ring

lemma deriv_W {z : ℂ} (hz : ‖xPoly.eval z‖ < 1) :
    deriv W z = S (xPoly.eval z) / (S (xPoly.eval 1) * (1 + 64 * I * z ^ 4)) :=
  (hasDerivAt_W hz).deriv

lemma analyticAt_W {z : ℂ} (hz : ‖xPoly.eval z‖ < 1) : AnalyticAt ℂ W z := by
  exact (analyticAt_id.mul ((analyticAt_S hz).comp (f := fun z : ℂ => xPoly.eval z)
    (xPoly.differentiable.analyticAt z))).div analyticAt_const S_xPoly_one_ne_zero

lemma hasDerivAt_Phi {w : ℂ} (hw : ‖-T * w ^ 4‖ < 1) :
    HasDerivAt Phi (S (-T * w ^ 4) / (S (-T) * (1 - T * w ^ 4))) w := by
  have h := ((hasDerivAt_id w).mul ((hasDerivAt_S hw).comp w
    (((hasDerivAt_id w).pow 4).const_mul (-T)))).div_const (S (-T))
  convert! h using 1
  simp only [Function.comp_apply, id_eq, one_mul, mul_one, Pi.pow_apply, neg_mul,
    ← sub_eq_add_neg]
  field_simp [S_neg_T_ne_zero, Phi_denom_ne_zero hw]
  ring

lemma deriv_Phi {w : ℂ} (hw : ‖-T * w ^ 4‖ < 1) :
    deriv Phi w = S (-T * w ^ 4) / (S (-T) * (1 - T * w ^ 4)) :=
  (hasDerivAt_Phi hw).deriv

lemma deriv_Phi_ne_zero {w : ℂ} (hw : ‖-T * w ^ 4‖ < 1) : deriv Phi w ≠ 0 := by
  rw [deriv_Phi hw]
  exact div_ne_zero (S_ne_zero hw) (mul_ne_zero S_neg_T_ne_zero (Phi_denom_ne_zero hw))

lemma analyticAt_Phi {w : ℂ} (hw : ‖-T * w ^ 4‖ < 1) : AnalyticAt ℂ Phi w := by
  exact (analyticAt_id.mul ((analyticAt_S hw).comp (f := fun w : ℂ => -T * w ^ 4)
    (analyticAt_const.mul (analyticAt_id.pow 4)))).div analyticAt_const S_neg_T_ne_zero

lemma analyticOnNhd_Phi : AnalyticOnNhd ℂ Phi (closedBall 0 1) := by
  intro w hw
  exact analyticAt_Phi (norm_Phi_argument_lt_one (by simpa using hw))

lemma deriv_Phi_one : deriv Phi 1 = 1 + 64 * I := by
  rw [deriv_Phi (by simpa using norm_T_lt_one)]
  simp only [one_pow, mul_one]
  rw [one_sub_T]
  field_simp [S_neg_T_ne_zero]

/- ## The exact disk geometry -/

lemma fourth_power_coordinate_norm_identity (u : ℂ) :
    Complex.normSq ((1 + 64 * I) * u) - Complex.normSq (1 + 64 * I * u) =
      Complex.normSq (u + 64 * I) - 4097 := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

lemma norm_W_pow_eight (z : ℂ) :
    ‖W z‖ ^ 8 = Complex.normSq ((1 + 64 * I) * z ^ 4) /
      Complex.normSq (1 + 64 * I * z ^ 4) := by
  have h : ‖W z‖ ^ 8 = Complex.normSq (W z ^ 4) := by
    rw [← Complex.sq_norm, norm_pow]
    ring
  rw [h, W_pow_four, Complex.normSq_div]

lemma norm_W_le_one_iff {z : ℂ} (hz : 1 + 64 * I * z ^ 4 ≠ 0) :
    ‖W z‖ ≤ 1 ↔ z ∈ K := by
  rw [← pow_le_one_iff_of_nonneg (norm_nonneg (W z)) (by norm_num : 8 ≠ 0),
    norm_W_pow_eight, div_le_iff₀ (Complex.normSq_pos.mpr hz), one_mul,
    mem_K_iff_normSq]
  have h := fourth_power_coordinate_norm_identity (z ^ 4)
  constructor <;> intro he <;> linarith

lemma norm_W_lt_one_iff {z : ℂ} (hz : 1 + 64 * I * z ^ 4 ≠ 0) :
    ‖W z‖ < 1 ↔ ‖q.eval z‖ < 1 := by
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg (W z)) (by norm_num : 8 ≠ 0),
    norm_W_pow_eight, div_lt_iff₀ (Complex.normSq_pos.mpr hz), one_mul,
    q_norm_lt_one_iff_normSq]
  have h := fourth_power_coordinate_norm_identity (z ^ 4)
  constructor <;> intro he <;> linarith

lemma W_mem_closedBall {z : ℂ} (hz : z ∈ K) : W z ∈ closedBall 0 1 := by
  simpa using (norm_W_le_one_iff (coordinate_denom_ne_zero (norm_xPoly_lt_one hz))).mpr hz

lemma norm_W_eq_one_of_q_norm_eq_one {z : ℂ} (hz : ‖q.eval z‖ = 1) : ‖W z‖ = 1 := by
  have hK : z ∈ K := hz.le
  have hle : ‖W z‖ ≤ 1 := by simpa using W_mem_closedBall hK
  apply le_antisymm hle
  by_contra h
  have hlt := (norm_W_lt_one_iff (coordinate_denom_ne_zero (norm_xPoly_lt_one hK))).mp
    (lt_of_not_ge h)
  rw [hz] at hlt
  exact (lt_irrefl _ hlt)

lemma norm_W_z0_lt_one : ‖W z0‖ < 1 :=
  (norm_W_lt_one_iff (coordinate_denom_ne_zero (norm_xPoly_lt_one z0_mem_K))).mpr
    q_z0_norm_lt_one

lemma coordinate_denom_Phi {w : ℂ} (hw : 1 - T * w ^ 4 ≠ 0) :
    1 + 64 * I * Phi w ^ 4 = (1 - T * w ^ 4)⁻¹ := by
  rw [Phi_pow_four]
  field_simp [hw]
  unfold T
  field_simp [normal_ne_zero]
  ring

lemma W_Phi_pow_four {w : ℂ} (hw : 1 - T * w ^ 4 ≠ 0) : W (Phi w) ^ 4 = w ^ 4 := by
  rw [W_pow_four, coordinate_denom_Phi hw, Phi_pow_four, one_sub_T]
  field_simp [hw, normal_ne_zero]
  exact mul_div_cancel_right₀ _ (by simpa [mul_comm] using hw)

lemma norm_W_Phi {w : ℂ} (hw : 1 - T * w ^ 4 ≠ 0) : ‖W (Phi w)‖ = ‖w‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : 4 ≠ 0)).mp
  simpa only [norm_pow] using congrArg norm (W_Phi_pow_four hw)

lemma Phi_mem_K {w : ℂ} (hw : ‖w‖ ≤ 1) : Phi w ∈ K := by
  have hP := Phi_denom_ne_zero (norm_Phi_argument_lt_one hw)
  have hD : 1 + 64 * I * Phi w ^ 4 ≠ 0 := by
    rw [coordinate_denom_Phi hP]
    exact inv_ne_zero hP
  apply (norm_W_le_one_iff hD).mp
  rw [norm_W_Phi hP]
  exact hw

lemma W_injOn : InjOn W K := by
  intro z hz y hy hzy
  have hDz := coordinate_denom_ne_zero (norm_xPoly_lt_one hz)
  have hDy := coordinate_denom_ne_zero (norm_xPoly_lt_one hy)
  have h4 := congrArg (fun u : ℂ => u ^ 4) hzy
  change W z ^ 4 = W y ^ 4 at h4
  rw [W_pow_four, W_pow_four] at h4
  have he := (div_eq_div_iff hDz hDy).mp h4
  have he' : (1 + 64 * I) * (z ^ 4 - y ^ 4) = 0 := by
    linear_combination he
  have hpow : z ^ 4 = y ^ 4 := sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left normal_ne_zero)
  have hx : xPoly.eval z = xPoly.eval y := by simp only [xPoly_eval, hpow]
  unfold W at hzy
  rw [hx] at hzy
  exact mul_right_cancel₀ (S_ne_zero (norm_xPoly_lt_one hy))
    ((div_left_inj' S_xPoly_one_ne_zero).mp hzy)

/- The multiplier has no removable singularity at zero.  Its fourth power is
one, so continuity into a finite set pins down the branch on the whole disk. -/

private def inverseMultiplier (w : ℂ) : ℂ :=
  S (xPoly.eval (Phi w)) * S (-T * w ^ 4) / (S (xPoly.eval 1) * S (-T))

private lemma W_Phi_eq_multiplier (w : ℂ) : W (Phi w) = w * inverseMultiplier w := by
  unfold W inverseMultiplier Phi
  ring

private lemma inverseMultiplier_pow_four {w : ℂ} (hw : ‖w‖ ≤ 1) :
    inverseMultiplier w ^ 4 = 1 := by
  have hP := Phi_denom_ne_zero (norm_Phi_argument_lt_one hw)
  unfold inverseMultiplier
  rw [div_pow, mul_pow, mul_pow, S_pow_four, S_pow_four, S_pow_four, S_pow_four,
    one_add_xPoly, one_add_xPoly, coordinate_denom_Phi hP]
  simp only [neg_mul, ← sub_eq_add_neg, one_pow, mul_one]
  rw [one_sub_T]
  field_simp [hP, normal_ne_zero]

private lemma continuousOn_inverseMultiplier : ContinuousOn inverseMultiplier (closedBall 0 1) := by
  intro w hw
  have hw' : ‖w‖ ≤ 1 := by simpa using hw
  apply ContinuousAt.continuousWithinAt
  unfold inverseMultiplier
  apply ContinuousAt.div_const
  apply ContinuousAt.mul
  · exact (continuousAt_S (norm_xPoly_lt_one (Phi_mem_K hw'))).comp
      (f := fun u : ℂ => xPoly.eval (Phi u))
      (xPoly.continuous.continuousAt.comp (analyticOnNhd_Phi w hw).continuousAt)
  · exact (continuousAt_S (norm_Phi_argument_lt_one hw')).comp
      (f := fun u : ℂ => -T * u ^ 4) (by fun_prop)

private lemma inverseMultiplier_one : inverseMultiplier 1 = 1 := by
  unfold inverseMultiplier
  simp [S_xPoly_one_ne_zero, S_neg_T_ne_zero]

private lemma inverseMultiplier_eq_one {w : ℂ} (hw : ‖w‖ ≤ 1) : inverseMultiplier w = 1 := by
  have hfinite : {u : ℂ | u ^ 4 = 1}.Finite := by
    have hp : (X ^ 4 - C (1 : ℂ)) ≠ 0 := by
      intro hp
      have := congrArg (fun p : ℂ[X] => p.eval 0) hp
      norm_num at this
    simpa [Polynomial.IsRoot, sub_eq_zero] using Polynomial.finite_setOfPred_isRoot hp
  have hc : IsPreconnected (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hm : MapsTo inverseMultiplier (closedBall 0 1) {u : ℂ | u ^ 4 = 1} := by
    intro u hu
    exact inverseMultiplier_pow_four (by simpa using hu)
  have he := hc.constant_of_mapsTo hfinite.isDiscrete continuousOn_inverseMultiplier hm
    (show w ∈ closedBall 0 1 by simpa using hw) (show (1 : ℂ) ∈ closedBall 0 1 by simp)
  exact he.trans inverseMultiplier_one

lemma W_Phi {w : ℂ} (hw : ‖w‖ ≤ 1) : W (Phi w) = w := by
  rw [W_Phi_eq_multiplier, inverseMultiplier_eq_one hw, mul_one]

lemma Phi_W {z : ℂ} (hz : z ∈ K) : Phi (W z) = z := by
  have hw : ‖W z‖ ≤ 1 := by simpa using W_mem_closedBall hz
  apply W_injOn (Phi_mem_K hw) hz
  exact W_Phi hw

lemma deriv_W_Phi_mul_deriv_Phi {w : ℂ} (hw : ‖w‖ ≤ 1) :
    deriv W (Phi w) * deriv Phi w = 1 := by
  have hP := Phi_denom_ne_zero (norm_Phi_argument_lt_one hw)
  rw [deriv_W (norm_xPoly_lt_one (Phi_mem_K hw)),
    deriv_Phi (norm_Phi_argument_lt_one hw), coordinate_denom_Phi hP]
  calc
    _ = inverseMultiplier w := by
      unfold inverseMultiplier
      field_simp [hP]
    _ = 1 := inverseMultiplier_eq_one hw

/- ## The quotient jet at the distinguished boundary point -/

lemma Jfun_eq {w : ℂ} (hw : ‖-T * w ^ 4‖ < 1) :
    Jfun w = (Phi w - z0) / deriv Phi w := by
  rw [deriv_Phi hw]
  unfold Jfun Phi
  have hs : S (-(w ^ 4 * T)) ≠ 0 := by simpa only [neg_mul, mul_comm] using S_ne_zero hw
  field_simp [S_ne_zero hw, hs, S_neg_T_ne_zero, Phi_denom_ne_zero hw]

lemma Jfun_eq_mul_deriv_W {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Jfun w = (Phi w - z0) * deriv W (Phi w) := by
  rw [Jfun_eq (norm_Phi_argument_lt_one hw)]
  have h : deriv W (Phi w) = 1 / deriv Phi w :=
    (eq_div_iff (deriv_Phi_ne_zero (norm_Phi_argument_lt_one hw))).mpr
      (deriv_W_Phi_mul_deriv_Phi hw)
  rw [h, mul_one_div]

lemma analyticAt_Jfun {w : ℂ} (hw : ‖-T * w ^ 4‖ < 1) : AnalyticAt ℂ Jfun w := by
  have hP : AnalyticAt ℂ (fun u : ℂ => 1 - T * u ^ 4) w :=
    analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.pow 4))
  have hS : AnalyticAt ℂ (fun u : ℂ => S (-T * u ^ 4)) w :=
    (analyticAt_S hw).comp (f := fun u : ℂ => -T * u ^ 4)
      (analyticAt_const.mul (analyticAt_id.pow 4))
  exact (analyticAt_id.mul hP).sub ((analyticAt_const.mul hP).div hS (S_ne_zero hw))

lemma analyticOnNhd_Jfun : AnalyticOnNhd ℂ Jfun (closedBall 0 1) := by
  intro w hw
  exact analyticAt_Jfun (norm_Phi_argument_lt_one (by simpa using hw))

lemma continuousOn_Jfun : ContinuousOn Jfun (closedBall 0 1) := analyticOnNhd_Jfun.continuousOn

lemma analyticAt_Jfun_one : AnalyticAt ℂ Jfun 1 := analyticOnNhd_Jfun 1 (by simp)

lemma one_sub_z0 : 1 - z0 = -(1 + 64 * I) / 32 := by
  unfold z0
  ring

lemma Jfun_one : Jfun 1 = -(1 : ℂ) / 32 := by
  rw [Jfun_eq (by simpa using norm_T_lt_one), Phi_one, deriv_Phi_one, one_sub_z0]
  field_simp [normal_ne_zero]

lemma hasDerivAt_Jfun {w : ℂ} (hw : ‖-T * w ^ 4‖ < 1) :
    HasDerivAt Jfun
      (1 - 5 * T * w ^ 4 + 5 * z0 * S (-T) * T * w ^ 3 / S (-T * w ^ 4)) w := by
  have hP : HasDerivAt (fun u : ℂ => 1 - T * u ^ 4) (-4 * T * w ^ 3) w := by
    convert! (hasDerivAt_const w 1).sub (((hasDerivAt_id w).pow 4).const_mul T) using 1
    simp
    ring
  have hS : HasDerivAt (fun u : ℂ => S (-T * u ^ 4))
      ((-S (-T * w ^ 4) / (4 * (1 + -T * w ^ 4))) * (-4 * T * w ^ 3)) w := by
    have hx : HasDerivAt (fun u : ℂ => -T * u ^ 4) (-4 * T * w ^ 3) w := by
      convert! (((hasDerivAt_id w).pow 4).const_mul (-T)) using 1
      simp
      ring
    exact (hasDerivAt_S hw).comp w hx
  have h := ((hasDerivAt_id w).mul hP).sub
    ((hP.const_mul (z0 * S (-T))).div hS (S_ne_zero hw))
  convert! h using 1
  dsimp only [id]
  simp only [neg_mul, ← sub_eq_add_neg]
  field_simp [S_ne_zero hw, Phi_denom_ne_zero hw]
  ring

lemma deriv_Jfun {w : ℂ} (hw : ‖-T * w ^ 4‖ < 1) :
    deriv Jfun w = 1 - 5 * T * w ^ 4 + 5 * z0 * S (-T) * T * w ^ 3 / S (-T * w ^ 4) :=
  (hasDerivAt_Jfun hw).deriv

lemma deriv_Jfun_one : deriv Jfun 1 = 1 + 10 * I := by
  rw [deriv_Jfun (by simpa using norm_T_lt_one)]
  simp only [one_pow, mul_one]
  have he : 5 * z0 * S (-T) * T / S (-T) = 5 * z0 * T := by
    field_simp [S_neg_T_ne_zero]
  rw [he]
  unfold z0 T
  field_simp [normal_ne_zero]
  ring

/- ## Chain-rule interface for the model -/

lemma blaschke_denom_ne_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : 1 - (r : ℂ) * w ≠ 0 := by
  have hn : ‖(r : ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact (mul_le_mul_of_nonneg_left hw hr0).trans_lt (by simpa using hr1)
  intro he
  have he' : (r : ℂ) * w = 1 := (sub_eq_zero.mp he).symm
  rw [he', norm_one] at hn
  exact (lt_irrefl _ hn)

lemma hasDerivAt_blaschke {r : ℝ} {w : ℂ} (hw : 1 - (r : ℂ) * w ≠ 0) :
    HasDerivAt (blaschke r) ((1 - (r : ℂ) ^ 2) / (1 - (r : ℂ) * w) ^ 2) w := by
  have h := ((hasDerivAt_id w).sub_const (r : ℂ)).div
    ((hasDerivAt_const w 1).sub ((hasDerivAt_id w).const_mul (r : ℂ))) hw
  convert! h using 1
  dsimp only [id, Pi.sub_apply]
  ring

lemma analyticAt_blaschke {r : ℝ} {w : ℂ} (hw : 1 - (r : ℂ) * w ≠ 0) :
    AnalyticAt ℂ (blaschke r) w :=
  (analyticAt_id.sub analyticAt_const).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hw

lemma hasDerivAt_modelG {r : ℝ} {z : ℂ} (hz : ‖xPoly.eval z‖ < 1)
    (hw : 1 - (r : ℂ) * W z ≠ 0) :
    HasDerivAt (modelG r)
      (((1 - (r : ℂ) ^ 2) / (1 - (r : ℂ) * W z) ^ 2) * deriv W z /
        blaschke r (W z0)) z := by
  exact ((hasDerivAt_blaschke hw).comp z
    (analyticAt_W hz).differentiableAt.hasDerivAt).div_const _

lemma hasDerivAt_modelF {r : ℝ} {z : ℂ} (hz : ‖xPoly.eval z‖ < 1)
    (hw : 1 - (r : ℂ) * W z ≠ 0) :
    HasDerivAt (modelF r)
      (modelG r z + (z - z0) *
        (((1 - (r : ℂ) ^ 2) / (1 - (r : ℂ) * W z) ^ 2) * deriv W z /
          blaschke r (W z0))) z := by
  simpa only [one_mul, id_eq] using!
    ((hasDerivAt_id z).sub_const z0).mul (hasDerivAt_modelG hz hw)

lemma analyticAt_modelG {r : ℝ} {z : ℂ} (hz : ‖xPoly.eval z‖ < 1)
    (hw : 1 - (r : ℂ) * W z ≠ 0) : AnalyticAt ℂ (modelG r) z := by
  simpa only [modelG, div_eq_mul_inv] using!
    ((analyticAt_blaschke hw).comp (f := W) (analyticAt_W hz)).mul
      (analyticAt_const (v := (blaschke r (W z0))⁻¹))

lemma analyticAt_modelF {r : ℝ} {z : ℂ} (hz : ‖xPoly.eval z‖ < 1)
    (hw : 1 - (r : ℂ) * W z ≠ 0) : AnalyticAt ℂ (modelF r) z :=
  (analyticAt_id.sub analyticAt_const).mul (analyticAt_modelG hz hw)

lemma analyticOnNhd_modelG {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    AnalyticOnNhd ℂ (modelG r) K := by
  intro z hz
  exact analyticAt_modelG (norm_xPoly_lt_one hz)
    (blaschke_denom_ne_zero hr0 hr1 (by simpa using W_mem_closedBall hz))

lemma analyticOnNhd_modelF {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    AnalyticOnNhd ℂ (modelF r) K := by
  intro z hz
  exact analyticAt_modelF (norm_xPoly_lt_one hz)
    (blaschke_denom_ne_zero hr0 hr1 (by simpa using W_mem_closedBall hz))

/-- Exact model derivative in the disk coordinate.  Nonvanishing of the
normalizing Blaschke value is not needed for this algebraic identity. -/
lemma deriv_modelF_Phi {r : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1)
    (hrw : 1 - (r : ℂ) * w ≠ 0) :
    deriv (modelF r) (Phi w) =
      ((w - (r : ℂ)) * (1 - (r : ℂ) * w) + (1 - (r : ℂ) ^ 2) * Jfun w) /
        (blaschke r (W z0) * (1 - (r : ℂ) * w) ^ 2) := by
  have h := hasDerivAt_modelF (r := r) (norm_xPoly_lt_one (Phi_mem_K hw))
    (by simpa only [W_Phi hw] using hrw)
  rw [h.deriv, modelG, W_Phi hw, Jfun_eq_mul_deriv_W hw]
  by_cases hB : blaschke r (W z0) = 0
  · simp [hB]
  · change (w - (r : ℂ)) / (1 - (r : ℂ) * w) / blaschke r (W z0) +
      (Phi w - z0) * (((1 - (r : ℂ) ^ 2) / (1 - (r : ℂ) * w) ^ 2) *
        deriv W (Phi w) / blaschke r (W z0)) = _
    field_simp [hB, hrw]

lemma deriv_modelF_Phi_of_mem_closedBall {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    deriv (modelF r) (Phi w) =
      ((w - (r : ℂ)) * (1 - (r : ℂ) * w) + (1 - (r : ℂ) ^ 2) * Jfun w) /
        (blaschke r (W z0) * (1 - (r : ℂ) * w) ^ 2) :=
  deriv_modelF_Phi hw (blaschke_denom_ne_zero hr0 hr1 hw)

end
end SmaleConstruction

/-
# A zero-free disk expression from a boundary jet

Only a bound on `J` on the closed disk and a quadratic Taylor bound near `1`
are needed. Analyticity at `1` supplies the latter. The proof compares with a
factored quadratic whose two roots lie strictly to the right of the disk;
no root-counting or implicit-function theorem is used.
-/

namespace SmaleConstruction

open Filter Set
open scoped Topology

/-- The first-order Taylor polynomial of an analytic function has a locally
quadratically bounded remainder. -/
theorem disk_quadratic_remainder {J : ℂ → ℂ} {z : ℂ} (hJ : AnalyticAt ℂ J z) :
    ∃ C > 0, ∃ δ > 0, ∀ w : ℂ, ‖w - z‖ < δ →
      ‖J w - J z - deriv J z * (w - z)‖ ≤ C * ‖w - z‖ ^ 2 := by
  obtain ⟨p, hp⟩ := hJ
  have hsum (x : ℂ) : p.partialSum 2 x = J z + deriv J z * x := by
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, hp.coeff_zero]
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    simp only [pow_one, FormalMultilinearSeries.coeff, smul_eq_mul]
    rw [mul_comm, hp.deriv]
    rfl
  obtain ⟨C, hC, hbound⟩ := (hp.isBigO_sub_partialSum_pow 2).exists_pos
  obtain ⟨δ, hδ, hδbound⟩ := Metric.eventually_nhds_iff.mp hbound.bound
  refine ⟨C, hC, δ, hδ, fun w hw => ?_⟩
  have hb := hδbound (y := w - z) (by simpa only [dist_zero_right] using hw)
  simpa only [hsum, add_sub_cancel, norm_pow, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), sub_add_eq_sub_sub] using hb

/-- If the real part of `y` is at most `-u`, the two imaginary roots of
`y² + s²` give this elementary lower bound. -/
theorem disk_quadratic_norm_lower {y : ℂ} {u s : ℝ}
    (hs : 0 ≤ s) (hy : y.re ≤ -u) :
    u * s ≤ ‖-y ^ 2 - (s : ℂ) ^ 2‖ := by
  let v : ℂ := y - (s : ℂ) * Complex.I
  let w : ℂ := y + (s : ℂ) * Complex.I
  have hv : u ≤ ‖v‖ := by
    have h := Complex.re_le_norm (-v)
    simp only [v, Complex.neg_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, zero_mul, sub_zero, norm_neg] at h
    linarith
  have hw : u ≤ ‖w‖ := by
    have h := Complex.re_le_norm (-w)
    simp only [w, Complex.neg_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, zero_mul, sub_zero, add_zero, norm_neg] at h
    linarith
  have hdist : 2 * s ≤ ‖v‖ + ‖w‖ := by
    have heq : v - w = -((2 * s : ℝ) : ℂ) * Complex.I := by
      dsimp [v, w]
      push_cast
      ring
    have := norm_sub_le v w
    rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num) hs), Complex.norm_I, mul_one] at this
    exact this
  have hmul : u * s ≤ ‖v‖ * ‖w‖ := by
    rcases le_total ‖v‖ ‖w‖ with h | h
    · have hsw : s ≤ ‖w‖ := by linarith
      exact mul_le_mul hv hsw hs (norm_nonneg _)
    · have hsv : s ≤ ‖v‖ := by linarith
      calc
        u * s ≤ ‖w‖ * ‖v‖ := mul_le_mul hw hsv hs (norm_nonneg _)
        _ = ‖v‖ * ‖w‖ := mul_comm _ _
  have heq : -y ^ 2 - (s : ℂ) ^ 2 = -(v * w) := by
    dsimp [v, w]
    linear_combination -(s : ℂ) ^ 2 * Complex.I_sq
  simpa only [heq, norm_neg, norm_mul] using hmul

/-- The numerator whose nonvanishing is needed for the model derivative. -/
def diskExpression (J : ℂ → ℂ) (r : ℝ) (w : ℂ) : ℂ :=
  (w - (r : ℂ)) * (1 - (r : ℂ) * w) + (1 - (r : ℂ) ^ 2) * J w

/-- The comparison quadratic for the parameter `r = 1 - t²`. -/
def diskQuadratic (a : ℝ) (β : ℂ) (t : ℝ) (w : ℂ) : ℂ :=
  -(w - 1 - β * (t : ℂ) ^ 2) ^ 2 - 2 * (a : ℂ) * (t : ℂ) ^ 2

lemma disk_expression_identity (J : ℂ → ℂ) (t : ℝ) (w : ℂ) :
    diskExpression J (1 - t ^ 2) w =
      -((1 - t ^ 2 : ℝ) : ℂ) * (w - 1) ^ 2 + (t : ℂ) ^ 4 * w +
        ((2 * t ^ 2 - t ^ 4 : ℝ) : ℂ) * J w := by
  unfold diskExpression
  push_cast
  ring

/-- The global bound forces any putative zero into a disk of radius `O(t)`
about `1`. -/
theorem disk_zero_localizes {J : ℂ → ℂ} {B t : ℝ} {w : ℂ}
    (hB : 0 ≤ B) (ht : 0 ≤ t) (htsq : t ^ 2 ≤ 1 / 2)
    (hw : ‖w‖ ≤ 1) (hJw : ‖J w‖ ≤ B)
    (hz : diskExpression J (1 - t ^ 2) w = 0) :
    ‖w - 1‖ ≤ 2 * (B + 1) * t := by
  have ht4 : t ^ 4 ≤ t ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - t ^ 2 by linarith)]
  have hc : 0 ≤ 2 * t ^ 2 - t ^ 4 := by nlinarith [sq_nonneg t]
  have heq : ((1 - t ^ 2 : ℝ) : ℂ) * (w - 1) ^ 2 =
      (t : ℂ) ^ 4 * w + ((2 * t ^ 2 - t ^ 4 : ℝ) : ℂ) * J w := by
    rw [disk_expression_identity] at hz
    linear_combination -hz
  have hn := norm_add_le ((t : ℂ) ^ 4 * w)
    (((2 * t ^ 2 - t ^ 4 : ℝ) : ℂ) * J w)
  rw [← heq] at hn
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht, abs_of_nonneg hc,
    abs_of_nonneg (show 0 ≤ 1 - t ^ 2 by linarith)] at hn
  have hu : (1 - t ^ 2) * ‖w - 1‖ ^ 2 ≤ (1 + 2 * B) * t ^ 2 := by
    calc
      _ ≤ t ^ 4 * ‖w‖ + (2 * t ^ 2 - t ^ 4) * ‖J w‖ := hn
      _ ≤ t ^ 4 * 1 + (2 * t ^ 2) * B := by
        gcongr
        · nlinarith [pow_nonneg ht 4]
      _ ≤ (1 + 2 * B) * t ^ 2 := by nlinarith
  have hx2 : ‖w - 1‖ ^ 2 ≤ (2 + 4 * B) * t ^ 2 := by
    have hh := mul_nonneg (show 0 ≤ 1 / 2 - t ^ 2 by linarith)
      (sq_nonneg ‖w - 1‖)
    nlinarith
  have hD : 2 + 4 * B ≤ (2 * (B + 1)) ^ 2 := by nlinarith [sq_nonneg B]
  have hh := mul_le_mul_of_nonneg_right hD (sq_nonneg t)
  have hpos : 0 ≤ 2 * (B + 1) * t := by positivity
  nlinarith

/-- On an `O(t)` neighborhood of `1`, the error from the comparison quadratic
is `O(t⁴)`. The same global bound `B` can be used here. -/
theorem disk_quadratic_error {J : ℂ → ℂ} {a B C D t : ℝ} {β w : ℂ}
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hw : ‖w‖ ≤ 1) (hJw : ‖J w‖ ≤ B)
    (hx : ‖w - 1‖ ≤ D * t)
    (hR : ‖J w + (a : ℂ) - β * (w - 1)‖ ≤ C * ‖w - 1‖ ^ 2) :
    ‖diskExpression J (1 - t ^ 2) w - diskQuadratic a β t w‖ ≤
      ((1 + 2 * C) * D ^ 2 + 1 + B + ‖β‖ ^ 2) * t ^ 4 := by
  have heq : diskExpression J (1 - t ^ 2) w - diskQuadratic a β t w =
      (t : ℂ) ^ 2 * (w - 1) ^ 2 + (t : ℂ) ^ 4 * (w - J w + β ^ 2) +
        2 * (t : ℂ) ^ 2 * (J w + (a : ℂ) - β * (w - 1)) := by
    unfold diskExpression diskQuadratic
    push_cast
    ring
  have hmid : ‖w - J w + β ^ 2‖ ≤ 1 + B + ‖β‖ ^ 2 := by
    calc
      _ ≤ ‖w - J w‖ + ‖β ^ 2‖ := norm_add_le _ _
      _ ≤ (‖w‖ + ‖J w‖) + ‖β ^ 2‖ := add_le_add_left (norm_sub_le _ _) _
      _ ≤ 1 + B + ‖β‖ ^ 2 := by rw [norm_pow]; gcongr
  calc
    _ = ‖(t : ℂ) ^ 2 * (w - 1) ^ 2 + (t : ℂ) ^ 4 * (w - J w + β ^ 2) +
        2 * (t : ℂ) ^ 2 * (J w + (a : ℂ) - β * (w - 1))‖ := congrArg norm heq
    _ ≤ (‖(t : ℂ) ^ 2 * (w - 1) ^ 2‖ +
          ‖(t : ℂ) ^ 4 * (w - J w + β ^ 2)‖) +
          ‖2 * (t : ℂ) ^ 2 * (J w + (a : ℂ) - β * (w - 1))‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = t ^ 2 * ‖w - 1‖ ^ 2 + t ^ 4 * ‖w - J w + β ^ 2‖ +
          2 * t ^ 2 * ‖J w + (a : ℂ) - β * (w - 1)‖ := by
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht, Complex.norm_ofNat]
    _ ≤ t ^ 2 * (D * t) ^ 2 + t ^ 4 * (1 + B + ‖β‖ ^ 2) +
          2 * t ^ 2 * (C * (D * t) ^ 2) := by
      gcongr
      exact hR.trans (by gcongr)
    _ = _ := by ring

/-- On the closed unit disk the comparison quadratic has a cubic lower
bound, positive when `a`, `β.re`, and `t` are positive. -/
theorem disk_quadratic_lower {a t : ℝ} {β w : ℂ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hw : ‖w‖ ≤ 1) :
    β.re * Real.sqrt (2 * a) * t ^ 3 ≤ ‖diskQuadratic a β t w‖ := by
  have hy : (w - 1 - β * (t : ℂ) ^ 2).re ≤ -(β.re * t ^ 2) := by
    rw [← Complex.ofReal_pow]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    linarith [Complex.re_le_norm w]
  have hs : 0 ≤ Real.sqrt (2 * a) * t := mul_nonneg (Real.sqrt_nonneg _) ht
  have hs2 : (((Real.sqrt (2 * a) * t : ℝ) : ℂ)) ^ 2 =
      2 * (a : ℂ) * (t : ℂ) ^ 2 := by
    exact_mod_cast (show (Real.sqrt (2 * a) * t) ^ 2 = 2 * a * t ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by positivity)])
  calc
    _ = (β.re * t ^ 2) * (Real.sqrt (2 * a) * t) := by ring
    _ ≤ ‖-(w - 1 - β * (t : ℂ) ^ 2) ^ 2 -
          ((Real.sqrt (2 * a) * t : ℝ) : ℂ) ^ 2‖ := disk_quadratic_norm_lower hs hy
    _ = ‖diskQuadratic a β t w‖ := by rw [hs2]; rfl

/-- Quantitative-remainder version of disk exclusion. No regularity of `J`
away from `1` is needed: its boundedness on the disk is enough. -/
theorem disk_exclusion_of_bounds {J : ℂ → ℂ} {a B C δ : ℝ} {β : ℂ}
    (ha : 0 < a) (hβ : 0 < β.re) (hB : 0 ≤ B)
    (hbound : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖J w‖ ≤ B)
    (hC : 0 ≤ C) (hδ : 0 < δ)
    (hrem : ∀ w : ℂ, ‖w - 1‖ < δ →
      ‖J w + (a : ℂ) - β * (w - 1)‖ ≤ C * ‖w - 1‖ ^ 2) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ w : ℂ, ‖w‖ ≤ 1 → diskExpression J r w ≠ 0 := by
  let D : ℝ := 2 * (B + 1)
  let E : ℝ := (1 + 2 * C) * D ^ 2 + 1 + B + ‖β‖ ^ 2
  let c : ℝ := β.re * Real.sqrt (2 * a)
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hsmall : (0 : ℝ) < min (1 / 2) (min (δ / D) (c / E)) :=
    lt_min (by norm_num) (lt_min (div_pos hδ hD) (div_pos hc hE))
  obtain ⟨t, ht, htsmall⟩ := exists_between hsmall
  obtain ⟨ht1, htδ, htE⟩ := lt_min_iff.mp htsmall |>.imp_right lt_min_iff.mp
  have htsq : t ^ 2 ≤ 1 / 2 := by nlinarith
  have hDt : D * t < δ := by
    have := (lt_div_iff₀ hD).mp htδ
    linarith
  have hEt : E * t < c := by
    have := (lt_div_iff₀ hE).mp htE
    linarith
  refine ⟨1 - t ^ 2, by linarith, by nlinarith [sq_pos_of_pos ht], ?_⟩
  intro w hw hz
  have hx : ‖w - 1‖ ≤ D * t := disk_zero_localizes hB ht.le htsq hw (hbound w hw) hz
  have hlocal : ‖w - 1‖ < δ := hx.trans_lt hDt
  have herr : ‖diskExpression J (1 - t ^ 2) w - diskQuadratic a β t w‖ ≤ E * t ^ 4 :=
    disk_quadratic_error hC ht.le hw (hbound w hw) hx (hrem w hlocal)
  have hlow : c * t ^ 3 ≤ ‖diskQuadratic a β t w‖ := disk_quadratic_lower ha.le ht.le hw
  rw [hz, zero_sub, norm_neg] at herr
  have hstrict : ‖diskQuadratic a β t w‖ < c * t ^ 3 := by
    calc
      _ ≤ E * t ^ 4 := herr
      _ = (E * t) * t ^ 3 := by ring
      _ < c * t ^ 3 := mul_lt_mul_of_pos_right hEt (pow_pos ht 3)
  exact (not_lt_of_ge hlow) hstrict

/-- Analytic disk exclusion with only a global boundedness hypothesis. -/
theorem disk_exclusion_of_bounded {J : ℂ → ℂ} {a : ℝ}
    (hbounded : ∃ B : ℝ, ∀ w : ℂ, ‖w‖ ≤ 1 → ‖J w‖ ≤ B)
    (hJ : AnalyticAt ℂ J 1) (ha : 0 < a) (hJone : J 1 = -(a : ℂ))
    (hderiv : 0 < (deriv J 1).re) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ w : ℂ, ‖w‖ ≤ 1 →
      (w - (r : ℂ)) * (1 - (r : ℂ) * w) + (1 - (r : ℂ) ^ 2) * J w ≠ 0 := by
  obtain ⟨B, hbound⟩ := hbounded
  have hB : 0 ≤ B := (norm_nonneg (J 0)).trans (hbound 0 (by simp))
  obtain ⟨C, hC, δ, hδ, hrem⟩ := disk_quadratic_remainder hJ
  have hR (w : ℂ) (hw : ‖w - 1‖ < δ) :
      ‖J w + (a : ℂ) - deriv J 1 * (w - 1)‖ ≤ C * ‖w - 1‖ ^ 2 := by
    simpa only [hJone, sub_neg_eq_add] using hrem w hw
  exact disk_exclusion_of_bounds ha hderiv hB hbound hC.le hδ hR

/-- A negative real boundary value and a derivative with positive real part
force the model numerator to be zero-free on the entire closed unit disk,
for some real `r` strictly between `0` and `1`. -/
theorem disk_exclusion {J : ℂ → ℂ} {a : ℝ}
    (hcontinuous : ContinuousOn J (Metric.closedBall (0 : ℂ) 1))
    (hanalytic : AnalyticAt ℂ J 1) (ha : 0 < a) (hJone : J 1 = -(a : ℂ))
    (hderiv : 0 < (deriv J 1).re) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ w : ℂ, ‖w‖ ≤ 1 →
      (w - (r : ℂ)) * (1 - (r : ℂ) * w) + (1 - (r : ℂ) ^ 2) * J w ≠ 0 := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcontinuous
  apply disk_exclusion_of_bounded ?_ hanalytic ha hJone hderiv
  refine ⟨B, fun w hw => hB w ?_⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using hw

end SmaleConstruction

/-
# Polynomial approximation of the Smale model

We use only the binomial series, the geometric series, and Cauchy's estimate.
The closure of polynomial functions is a convenient way to combine finite
truncations without introducing unnecessarily large explicit indices.
-/

namespace SmaleConstruction

open Complex Set Metric Filter
open scoped Topology NNReal ENNReal

noncomputable section

namespace PolynomialApproximation

/-- Uniform closure of the complex polynomial functions on a compact set.
No assertion that this is the whole continuous-function algebra is used. -/
def polynomialClosure (s : Set ℂ) [CompactSpace s] : Subalgebra ℂ C(s, ℂ) :=
  (polynomialFunctions s).topologicalClosure

lemma polynomial_mem_closure (s : Set ℂ) [CompactSpace s] (p : ℂ[X]) :
    p.toContinuousMapOn s ∈ polynomialClosure s := by
  apply (polynomialFunctions s).le_topologicalClosure
  change p.toContinuousMapOn s ∈ (polynomialFunctions s : Set C(s, ℂ))
  rw [polynomialFunctions_coe]
  exact ⟨p, rfl⟩

lemma exists_polynomial_near_of_mem_closure {s : Set ℂ} [CompactSpace s]
    {f : C(s, ℂ)} (hf : f ∈ polynomialClosure s) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], ∀ z : s, ‖p.eval (z : ℂ) - f z‖ < ε := by
  change f ∈ closure (polynomialFunctions s : Set C(s, ℂ)) at hf
  obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp hf ε hε
  rw [polynomialFunctions_coe] at hp
  obtain ⟨p, rfl⟩ := hp
  refine ⟨p, fun z => ?_⟩
  have h := (ContinuousMap.dist_apply_le_dist z).trans_lt hdist
  simpa [dist_eq_norm, norm_sub_rev] using h

/-- A scalar power series on the unit disk can be applied inside the closed
polynomial algebra, provided its argument has norm strictly less than one.
Compactness supplies a single strict subdisk for all arguments. -/
lemma powerSeries_comp_mem_closure {s : Set ℂ} [CompactSpace s]
    {f g : C(s, ℂ)} {F : ℂ → ℂ} {c : ℕ → ℂ}
    (hf : f ∈ polynomialClosure s) (hfnorm : ∀ z : s, ‖f z‖ < 1)
    (hF : HasFPowerSeriesOnBall F (.ofScalars ℂ c) 0 1)
    (hg : ∀ z : s, g z = F (f z)) :
    g ∈ polynomialClosure s := by
  have hnorm : ‖f‖ < 1 := (f.norm_lt_iff zero_lt_one).mpr hfnorm
  obtain ⟨τ, hτ, hτ1⟩ := exists_between hnorm
  let τ' : ℝ≥0 := ⟨τ, (norm_nonneg f).trans hτ.le⟩
  have hτ' : (τ' : ℝ≥0∞) < 1 := by exact_mod_cast hτ1
  have hu := hF.tendstoUniformlyOn hτ'
  let p : ℕ → C(s, ℂ) := fun n => ∑ k ∈ Finset.range n, c k • f ^ k
  have hp : ∀ n, p n ∈ polynomialClosure s := by
    intro n
    exact (polynomialClosure s).sum_mem fun k _ =>
      (polynomialClosure s).smul_mem ((polynomialClosure s).pow_mem hf k) (c k)
  have ht : Tendsto p atTop (𝓝 g) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
    intro z
    have hz : f z ∈ ball (0 : ℂ) (τ' : ℝ) := by
      simpa only [mem_ball, dist_zero_right] using! (f.norm_coe_le_norm z).trans_lt hτ
    have h := hn (f z) hz
    simpa [p, FormalMultilinearSeries.partialSum, FormalMultilinearSeries.ofScalars_apply_eq,
      hg z, dist_eq_norm, norm_sub_rev, mul_comm] using h
  exact (polynomialFunctions s).isClosed_topologicalClosure.mem_of_tendsto ht
    (Eventually.of_forall hp)

/-- The geometric-series denominator cannot vanish in the open unit disk. -/
lemma one_sub_ne_zero_of_norm_lt_one {x : ℂ} (hx : ‖x‖ < 1) : 1 - x ≠ 0 := by
  simpa only [← sub_eq_add_neg] using
    (one_add_ne_zero_of_norm_lt_one (x := -x) (by simpa using hx))

/-- Polynomial approximation on any compact set on which both series used in
`modelG` converge. The normalizing constant may even vanish: in that case the
model is identically zero and the assertion still holds. -/
lemma exists_polynomial_modelG_uniform_approx_on {L : Set ℂ} (hL : IsCompact L)
    {r : ℝ} (hx : ∀ z ∈ L, ‖xPoly.eval z‖ < 1)
    (hw : ∀ z ∈ L, ‖(r : ℂ) * W z‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], ∀ z ∈ L, ‖p.eval z - modelG r z‖ < ε := by
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have hSc : ContinuousOn (fun z : ℂ => S (xPoly.eval z)) L := by
    intro z hz
    exact ((continuousAt_S (hx z hz)).comp (f := fun z : ℂ => xPoly.eval z)
      xPoly.continuous.continuousAt).continuousWithinAt
  let Sm : C(L, ℂ) := ⟨fun z => S (xPoly.eval z), hSc.domRestrict⟩
  have hSm : Sm ∈ polynomialClosure L := by
    apply powerSeries_comp_mem_closure (f := xPoly.toContinuousMapOn L)
      (polynomial_mem_closure L xPoly) (fun z => hx z z.property)
      (show HasFPowerSeriesOnBall S
        (.ofScalars ℂ (Ring.choose (-(1 : ℂ) / 4) ·)) 0 1 from
        Complex.one_add_cpow_hasFPowerSeriesOnBall_zero)
    intro z
    rfl
  have hWc : ContinuousOn W L := fun z hz =>
    (analyticAt_W (hx z hz)).continuousAt.continuousWithinAt
  let Wm : C(L, ℂ) := ⟨fun z => W z, hWc.domRestrict⟩
  have hWm : Wm ∈ polynomialClosure L := by
    have he : Wm = (S (xPoly.eval 1))⁻¹ • (X.toContinuousMapOn L * Sm) := by
      ext z
      change W z = (S (xPoly.eval 1))⁻¹ *
        ((X : ℂ[X]).eval (z : ℂ) * S (xPoly.eval (z : ℂ)))
      rw [W, div_eq_mul_inv, eval_X, mul_comm]
    rw [he]
    exact (polynomialClosure L).smul_mem
      ((polynomialClosure L).mul_mem (polynomial_mem_closure L X) hSm) _
  have hden : ∀ z ∈ L, 1 - (r : ℂ) * W z ≠ 0 := fun z hz =>
    one_sub_ne_zero_of_norm_lt_one (hw z hz)
  have hIc : ContinuousOn (fun z : ℂ => 1 / (1 - (r : ℂ) * W z)) L :=
    continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul hWc)) hden
  let Im : C(L, ℂ) := ⟨fun z => 1 / (1 - (r : ℂ) * W z), hIc.domRestrict⟩
  have hIm : Im ∈ polynomialClosure L := by
    apply powerSeries_comp_mem_closure (f := (r : ℂ) • Wm)
      ((polynomialClosure L).smul_mem hWm (r : ℂ)) (fun z => hw z z.property)
      Complex.one_div_one_sub_hasFPowerSeriesOnBall_zero
    intro z
    rfl
  have hGc : ContinuousOn (modelG r) L := fun z hz =>
    (analyticAt_modelG (hx z hz) (hden z hz)).continuousAt.continuousWithinAt
  let Gm : C(L, ℂ) := ⟨fun z => modelG r z, hGc.domRestrict⟩
  have hGm : Gm ∈ polynomialClosure L := by
    have he : Gm = (blaschke r (W z0))⁻¹ •
        ((Wm - algebraMap ℂ C(L, ℂ) (r : ℂ)) * Im) := by
      ext z
      change ((W z - (r : ℂ)) / (1 - (r : ℂ) * W z)) / blaschke r (W z0) =
        (blaschke r (W z0))⁻¹ * ((W z - (r : ℂ)) * (1 / (1 - (r : ℂ) * W z)))
      simp only [div_eq_mul_inv, one_mul]
      ring
    rw [he]
    exact (polynomialClosure L).smul_mem
      ((polynomialClosure L).mul_mem
        ((polynomialClosure L).sub_mem hWm ((polynomialClosure L).algebraMap_mem _)) hIm) _
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_mem_closure hGm hε
  exact ⟨p, fun z hz => hp ⟨z, hz⟩⟩

end PolynomialApproximation

/-- A common open domain for the binomial and geometric expansions. -/
def approximationDomain (r : ℝ) : Set ℂ :=
  {z | ‖xPoly.eval z‖ < 1 ∧ ‖(r : ℂ) * W z‖ < 1}

lemma isOpen_approximationDomain (r : ℝ) : IsOpen (approximationDomain r) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hx := xPoly.continuous.norm.continuousAt.eventually_lt continuousAt_const hz.1
  have hw := (continuousAt_const.mul (analyticAt_W hz.1).continuousAt).norm.eventually_lt
    continuousAt_const hz.2
  exact inter_mem hx hw

lemma K_subset_approximationDomain {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    K ⊆ approximationDomain r := by
  intro z hz
  refine ⟨norm_xPoly_lt_one hz, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  have hw : ‖W z‖ ≤ 1 := by simpa using W_mem_closedBall hz
  exact (mul_le_mul_of_nonneg_left hw hr0).trans_lt (by simpa using hr1)

lemma analyticOnNhd_modelG_approximationDomain (r : ℝ) :
    AnalyticOnNhd ℂ (modelG r) (approximationDomain r) := by
  intro z hz
  exact analyticAt_modelG hz.1
    (PolynomialApproximation.one_sub_ne_zero_of_norm_lt_one hz.2)

/-- Every model with `0 < r < 1` is approximable by complex polynomials in the
C¹ norm on `K`. The derivative is the formal polynomial derivative evaluated
at the point, so the conclusion is ready for the algebraic construction. -/
lemma exists_polynomial_modelG_C1_approx {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ[X], ∀ z ∈ K,
      ‖g.eval z - modelG r z‖ < ε ∧
      ‖g.derivative.eval z - deriv (modelG r) z‖ < ε := by
  obtain ⟨δ, hδ, hsub⟩ := isCompact_K.exists_cthickening_subset_open
    (isOpen_approximationDomain r) (K_subset_approximationDomain hr0.le hr1)
  obtain ⟨g, hg⟩ := PolynomialApproximation.exists_polynomial_modelG_uniform_approx_on
    (isCompact_K.cthickening (r := δ)) (fun z hz => (hsub hz).1)
    (fun z hz => (hsub hz).2) (lt_min hε (mul_pos hε hδ))
  have hG := analyticOnNhd_modelG_approximationDomain r
  refine ⟨g, fun z hz => ⟨?_, ?_⟩⟩
  · exact (hg z (self_subset_cthickening (δ := δ) K hz)).trans_le (min_le_left _ _)
  · have hball : closedBall z δ ⊆ approximationDomain r :=
      (closedBall_subset_cthickening hz δ).trans hsub
    have hsphere : sphere z δ ⊆ approximationDomain r := sphere_subset_closedBall.trans hball
    have he := Complex.norm_cderiv_sub_lt hδ
      (fun w hw => (hg w (closedBall_subset_cthickening hz δ (sphere_subset_closedBall hw))).trans_le
        (min_le_right _ _)) g.continuous.continuousOn (hG.continuousOn.mono hsphere)
    rw [Complex.cderiv_eq_deriv isOpen_univ g.differentiable.differentiableOn hδ (subset_univ _),
      Complex.cderiv_eq_deriv (isOpen_approximationDomain r) hG.differentiableOn hδ hball,
      Polynomial.deriv, mul_div_cancel_right₀ _ hδ.ne'] at he
    exact he

/-- Subtract the value error at `z0`. This leaves the derivative unchanged. -/
lemma exists_normalized_polynomial_modelG_C1_approx {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hnorm : modelG r z0 = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ[X], g.eval z0 = 1 ∧ ∀ z ∈ K,
      ‖g.eval z - modelG r z‖ < ε ∧
      ‖g.derivative.eval z - deriv (modelG r) z‖ < ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_modelG_C1_approx hr0 hr1 (half_pos hε)
  have h0 := (hp z0 z0_mem_K).1
  rw [hnorm] at h0
  refine ⟨p - C (p.eval z0 - 1), by simp, fun z hz => ?_⟩
  obtain ⟨hv, hd⟩ := hp z hz
  constructor
  · rw [eval_sub, eval_C, sub_right_comm]
    exact (norm_sub_le _ _).trans_lt ((add_lt_add hv h0).trans_eq (add_halves ε))
  · simpa only [derivative_sub, derivative_C, sub_zero] using hd.trans (half_lt_self hε)

/-- Transfer the three model conditions to an actual complex polynomial.
Compactness turns nonvanishing of `modelF'` and the strict boundary inequality
into uniform margins; normalized C¹ approximation preserves both margins. -/
theorem exists_base_polynomial {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hnorm : modelG r z0 = 1)
    (hderiv : ∀ z ∈ K, deriv (modelF r) z ≠ 0)
    (hboundary : ∀ z : ℂ, ‖q.eval z‖ = 1 → 1 < ‖modelG r z‖) :
    ∃ g : ℂ[X], g.eval z0 = 1 ∧
      (∀ z ∈ K, (basePolynomial g).derivative.eval z ≠ 0) ∧
      (∀ z : ℂ, ‖q.eval z‖ = 1 → 1 < ‖g.eval z‖) := by
  have hG := analyticOnNhd_modelG hr0.le hr1
  have hF := analyticOnNhd_modelF hr0.le hr1
  obtain ⟨a, ha, hmin⟩ := isCompact_K.exists_isMinOn ⟨z0, z0_mem_K⟩
    hF.deriv.continuousOn.norm
  have hμ : 0 < ‖deriv (modelF r) a‖ := norm_pos_iff.mpr (hderiv a ha)
  let B : Set ℂ := {z | ‖q.eval z‖ = 1}
  have hBK : B ⊆ K := fun _ hz => hz.le
  have hBc : IsCompact B := isCompact_K.of_isClosed_subset
    (isClosed_eq q.continuous.norm continuous_const) hBK
  obtain ⟨b, hb, hminB⟩ := hBc.exists_isMinOn ⟨1, q_one_norm⟩
    (hG.continuousOn.norm.mono hBK)
  have hlambda : 0 < ‖modelG r b‖ - 1 := sub_pos.mpr (hboundary b hb)
  obtain ⟨R, hR⟩ := isCompact_K.exists_bound_of_continuousOn
    (show ContinuousOn (fun z : ℂ => z - z0) K from
      (continuous_id.sub continuous_const).continuousOn)
  have hR0 : 0 ≤ R := by simpa using hR z0 z0_mem_K
  have hR1 : 0 < 1 + R := by positivity
  let ε : ℝ := min (‖deriv (modelF r) a‖ / (1 + R)) (‖modelG r b‖ - 1)
  have hε : 0 < ε := lt_min (div_pos hμ hR1) hlambda
  have hεμ : ε * (1 + R) ≤ ‖deriv (modelF r) a‖ :=
    (le_div_iff₀ hR1).mp (min_le_left _ _)
  have hεboundary : ε ≤ ‖modelG r b‖ - 1 := min_le_right _ _
  obtain ⟨g, hg0, hg⟩ := exists_normalized_polynomial_modelG_C1_approx hr0 hr1 hnorm hε
  have hfder : ∀ z ∈ K, deriv (modelF r) z =
      modelG r z + (z - z0) * deriv (modelG r) z := by
    intro z hz
    simpa only [id_eq, one_mul] using!
      (((hasDerivAt_id z).sub_const z0).mul (hG z hz).differentiableAt.hasDerivAt).deriv
  refine ⟨g, hg0, ?_, ?_⟩
  · intro z hz
    have he : (basePolynomial g).derivative.eval z - deriv (modelF r) z =
        (g.eval z - modelG r z) +
          (z - z0) * (g.derivative.eval z - deriv (modelG r) z) := by
      rw [hfder z hz]
      simp only [basePolynomial, derivative_mul, derivative_sub, derivative_X, derivative_C,
        sub_zero, eval_add, eval_mul, one_mul, eval_sub, eval_X, eval_C]
      ring
    have hclose : ‖(basePolynomial g).derivative.eval z - deriv (modelF r) z‖ <
        ‖deriv (modelF r) a‖ := by
      rw [he]
      calc
        _ ≤ ‖g.eval z - modelG r z‖ +
            ‖(z - z0) * (g.derivative.eval z - deriv (modelG r) z)‖ := norm_add_le _ _
        _ < ε + R * ε := by
          apply add_lt_add_of_lt_of_le (hg z hz).1
          rw [norm_mul]
          exact mul_le_mul (hR z hz) (hg z hz).2.le (norm_nonneg _) hR0
        _ ≤ ‖deriv (modelF r) a‖ := by nlinarith only [hεμ]
    intro hzero
    have hlow := hmin hz
    simp only [hzero, zero_sub, norm_neg] at hclose
    exact (not_lt_of_ge hlow) hclose
  · intro z hz
    have hnormdiff := norm_sub_norm_le (modelG r z) (g.eval z)
    rw [norm_sub_rev] at hnormdiff
    have hclose := ((hg z (hBK hz)).1).trans_le hεboundary
    have hlow : ‖modelG r b‖ ≤ ‖modelG r z‖ := hminB hz
    linarith

end
end SmaleConstruction

/- ## Bounds for the large-power perturbation -/

namespace SmaleConstruction
namespace Perturbation

open Complex Set Metric Filter
open scoped Topology BigOperators

noncomputable section

lemma norm_le_q_growth (z : ℂ) : ‖z‖ ≤ 130 * max 1 ‖q.eval z‖ := by
  have ht : ‖z‖ ≤ ‖z‖ ^ 4 + 1 := by
    by_cases h : ‖z‖ ≤ 1
    · nlinarith [pow_nonneg (norm_nonneg z) 4]
    · have h1 : 1 ≤ ‖z‖ := le_of_not_ge h
      have hh : ‖z‖ ≤ ‖z‖ ^ 4 := by
        simpa using (pow_le_pow_right₀ h1 (show 1 ≤ 4 by norm_num))
      linarith
  have hR : 1 ≤ max 1 ‖q.eval z‖ := le_max_left _ _
  have hr : ‖q.eval z‖ ≤ max 1 ‖q.eval z‖ := le_max_right _ _
  have hb : radius * ‖q.eval z‖ ≤ 65 * max 1 ‖q.eval z‖ :=
    mul_le_mul radius_lt_65.le hr (norm_nonneg _) (by norm_num)
  linarith [norm_pow_four_le z]

/-- A global coefficient bound measured by the quartic, not merely by `‖z‖`.
This bound is valid throughout the unbounded exterior of the lemniscate. -/
lemma polynomial_growth (p : ℂ[X]) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
      ‖p.eval z‖ ≤ C * max 1 ‖q.eval z‖ ^ p.natDegree := by
  let C : ℝ := ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ * 130 ^ k
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (by positivity)
  refine ⟨C + 1, by positivity, fun z => ?_⟩
  have hR : 1 ≤ max 1 ‖q.eval z‖ := le_max_left _ _
  calc
    ‖p.eval z‖ = ‖∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * z ^ k‖ := by
      rw [Polynomial.eval_eq_sum_range]
    _ ≤ ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (p.natDegree + 1),
        (‖p.coeff k‖ * 130 ^ k) * max 1 ‖q.eval z‖ ^ p.natDegree := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc
        ‖p.coeff k * z ^ k‖ = ‖p.coeff k‖ * ‖z‖ ^ k := by rw [norm_mul, norm_pow]
        _ ≤ ‖p.coeff k‖ * (130 * max 1 ‖q.eval z‖) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) (norm_le_q_growth z) k)
            (norm_nonneg _)
        _ = (‖p.coeff k‖ * 130 ^ k) * max 1 ‖q.eval z‖ ^ k := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hk') (by positivity)
    _ = C * max 1 ‖q.eval z‖ ^ p.natDegree := by rw [Finset.sum_mul]
    _ ≤ (C + 1) * max 1 ‖q.eval z‖ ^ p.natDegree := by gcongr; linarith

/-- A positive continuous function has a positive uniform lower bound on `K`. -/
lemma derivative_lower_bound (p : ℂ[X]) (hp : ∀ z ∈ K, p.derivative.eval z ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ K, μ ≤ ‖p.derivative.eval z‖ := by
  exact isCompact_K.exists_forall_le' p.derivative.continuous.norm.continuousOn
    (fun z hz => norm_pos_iff.mpr (hp z hz))

/-- Compactness turns a strict boundary inequality into an inequality on a
whole fixed collar.  The collar is above `tau`, below level two, and is
separated from the anchoring point. -/
lemma good_collar (g : ℂ[X])
    (hg : ∀ z : ℂ, ‖q.eval z‖ = 1 → 1 < ‖g.eval z‖) :
    ∃ σ δ η : ℝ, 0 < σ ∧ σ < 1 ∧ tau < 1 - σ ∧
      0 < δ ∧ 0 < η ∧
      ∀ z : ℂ, 1 - σ ≤ ‖q.eval z‖ → ‖q.eval z‖ ≤ 1 + σ →
        1 + δ < ‖g.eval z‖ ∧ η ≤ ‖z - z0‖ := by
  let B : Set ℂ := {z | ‖q.eval z‖ = 1}
  have hB : IsCompact B := isCompact_sublevel_two.of_isClosed_subset
    (isClosed_eq q.continuous.norm continuous_const)
    (fun z hz => by change ‖q.eval z‖ = 1 at hz; simp [hz])
  obtain ⟨b, hb, hbg⟩ := hB.exists_forall_le' g.continuous.norm.continuousOn hg
  let δ : ℝ := (b - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδb : 1 + δ < b := by dsimp [δ]; linarith
  let D : Set ℂ := {z | ‖q.eval z‖ ≤ 2 ∧ ‖g.eval z‖ ≤ 1 + δ}
  have hD : IsCompact D := isCompact_sublevel_two.inter_right
    (isClosed_le g.continuous.norm continuous_const)
  obtain ⟨e, he, heD⟩ := hD.exists_forall_le'
    ((q.continuous.norm.sub continuous_const).abs.continuousOn)
    (a := 0) (fun z hz => by
      apply abs_pos.mpr
      intro h
      have hzB : z ∈ B := sub_eq_zero.mp h
      have := hbg z hzB
      exact (not_lt_of_ge (le_trans this hz.2)) hδb)
  obtain ⟨σ, hσ, hσsmall⟩ := exists_between
    (lt_min he (sub_pos.mpr tau_lt_one))
  have hστ : σ < 1 - tau := hσsmall.trans_le (min_le_right _ _)
  have hσ1 : σ < 1 := by linarith [tau_pos]
  have hcollar : ∀ z : ℂ, 1 - σ ≤ ‖q.eval z‖ → ‖q.eval z‖ ≤ 1 + σ →
      1 + δ < ‖g.eval z‖ := by
    intro z hz1 hz2
    by_contra h
    have hzD : z ∈ D := ⟨by linarith, le_of_not_gt h⟩
    have hh : |‖q.eval z‖ - 1| ≤ σ := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (hσsmall.trans_le (min_le_left _ _)).not_ge ((heD z hzD).trans hh)
  let L : Set ℂ := {z | 1 - σ ≤ ‖q.eval z‖ ∧ ‖q.eval z‖ ≤ 1 + σ}
  have hL : IsCompact L := isCompact_sublevel_two.of_isClosed_subset
    ((isClosed_le continuous_const q.continuous.norm).inter
      (isClosed_le q.continuous.norm continuous_const))
    (fun z hz => by
      change _ ∧ _ at hz
      change ‖q.eval z‖ ≤ 2
      linarith [hz.2])
  obtain ⟨η, hη, hηL⟩ := hL.exists_forall_le'
    ((continuous_id.sub continuous_const).norm.continuousOn)
    (a := 0) (fun z hz => by
      apply norm_pos_iff.mpr
      intro heq
      have heq' : z = z0 := sub_eq_zero.mp heq
      rw [heq'] at hz
      have := q_z0_norm_lt_tau
      have := hz.1
      linarith)
  exact ⟨σ, δ, η, hσ, hσ1, by linarith, hδ, hη,
    fun z hz1 hz2 => ⟨hcollar z hz1 hz2, hηL z ⟨hz1, hz2⟩⟩⟩

lemma derivative_upper_bound (p : ℂ[X]) :
    ∃ V : ℝ, 0 < V ∧ ∀ z : ℂ, ‖q.eval z‖ ≤ 2 → ‖p.derivative.eval z‖ ≤ V := by
  obtain ⟨V, hV⟩ := isCompact_sublevel_two.exists_bound_of_continuousOn
    p.derivative.continuous.continuousOn
  refine ⟨max 1 V, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz => ?_⟩
  exact (hV z hz).trans (le_max_right _ _)

/-
# Finite primitives and radial estimates

The primitive is an explicit finite binomial sum.  Its straight-segment
integral formula is deduced from its polynomial derivative, not from a
primitive-existence theorem.  The estimate outside level `tau` is useful on
the moving critical set; no convergence on an exterior collar is asserted.
-/

open MeasureTheory

/-- The primitive of `q^m` that vanishes at the center of the radial segments. -/
def radialPrimitive (m : ℕ) : ℂ[X] :=
  C ((radius : ℂ)⁻¹ ^ m) * ∑ k ∈ Finset.range (m + 1),
    C ((Nat.choose m k : ℂ) * (64 * I) ^ (m - k) / ((4 * k + 1 : ℕ) : ℂ)) *
      X ^ (4 * k + 1)

lemma derivative_primitive_term (a : ℂ) (k : ℕ) :
    (C (a / ((k + 1 : ℕ) : ℂ)) * X ^ (k + 1)).derivative = C a * X ^ k := by
  have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [derivative_C_mul, derivative_X_pow]
  simp only [Nat.add_sub_cancel]
  rw [← mul_assoc, ← C_mul, div_mul_cancel₀ _ hk]

lemma derivative_radialPrimitive (m : ℕ) : (radialPrimitive m).derivative = q ^ m := by
  unfold radialPrimitive q
  rw [derivative_C_mul, derivative_sum, mul_pow, ← C_pow, add_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [derivative_primitive_term]
  simp [pow_mul, mul_comm, mul_left_comm]
  left
  simp only [← pow_mul, Nat.mul_comm]

@[simp] lemma radialPrimitive_zero (m : ℕ) : (radialPrimitive m).eval 0 = 0 := by
  simp [radialPrimitive, Polynomial.eval_finsetSum]

/-- The perturbation primitive is anchored at `z0`, not at the radial center. -/
def anchoredPrimitive (m : ℕ) : ℂ[X] :=
  radialPrimitive m - C ((radialPrimitive m).eval z0)

@[simp] lemma anchoredPrimitive_eval (m : ℕ) : (anchoredPrimitive m).eval z0 = 0 := by
  simp [anchoredPrimitive]

@[simp] lemma derivative_anchoredPrimitive (m : ℕ) :
    (anchoredPrimitive m).derivative = q ^ m := by
  simp [anchoredPrimitive, derivative_radialPrimitive]

lemma radialPrimitive_segment (m : ℕ) (z : ℂ) :
    (radialPrimitive m).eval z = z * ∫ t : ℝ in 0..1, q.eval ((t : ℂ) * z) ^ m := by
  have hd : ∀ t : ℝ,
      HasDerivAt (fun t : ℝ => (radialPrimitive m).eval ((t : ℂ) * z))
        (z * q.eval ((t : ℂ) * z) ^ m) t := by
    intro t
    have h := ((radialPrimitive m).hasDerivAt ((t : ℂ) * z)).comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).mul_const z)
    simpa [derivative_radialPrimitive, mul_comm] using h.comp_ofReal
  have hi : IntervalIntegrable (fun t : ℝ => z * q.eval ((t : ℂ) * z) ^ m) volume 0 1 :=
    (continuous_const.mul ((q.continuous.comp
      (Complex.continuous_ofReal.mul continuous_const)).pow m)).intervalIntegrable 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  simpa [intervalIntegral.integral_const_mul] using h.symm

lemma q_eval_real_mul (t : ℝ) (z : ℂ) :
    q.eval ((t : ℂ) * z) = (t : ℂ) ^ 4 * q.eval z + (1 - (t : ℂ) ^ 4) * q.eval 0 := by
  simp only [q_eval, zero_pow (by norm_num : 4 ≠ 0), zero_add]
  ring

lemma radial_norm_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (z : ℂ) :
    ‖q.eval ((t : ℂ) * z)‖ ≤ t ^ 4 * ‖q.eval z‖ + (1 - t ^ 4) * tau := by
  have ht40 : 0 ≤ t ^ 4 := pow_nonneg ht0 _
  have ht41 : t ^ 4 ≤ 1 := pow_le_one₀ ht0 ht1
  rw [q_eval_real_mul]
  calc
    _ ≤ ‖(t : ℂ) ^ 4 * q.eval z‖ + ‖(1 - (t : ℂ) ^ 4) * q.eval 0‖ := norm_add_le _ _
    _ = _ := by
      rw [norm_mul, norm_mul, ← Complex.ofReal_pow,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht40,
        abs_of_nonneg (sub_nonneg.mpr ht41), q_zero_norm]

lemma radial_norm_le_linear {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {z : ℂ} (hz : tau ≤ ‖q.eval z‖) :
    ‖q.eval ((t : ℂ) * z)‖ ≤ tau + (‖q.eval z‖ - tau) * t := by
  have ht4 : t ^ 4 ≤ t := by
    simpa [pow_succ] using mul_le_mul_of_nonneg_right (pow_le_one₀ ht0 ht1 (n := 3)) ht0
  have h := mul_le_mul_of_nonneg_left ht4 (sub_nonneg.mpr hz)
  linarith [radial_norm_le ht0 ht1 z]

lemma radial_norm_le_tau {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {z : ℂ} (hz : ‖q.eval z‖ ≤ tau) : ‖q.eval ((t : ℂ) * z)‖ ≤ tau := by
  have h := mul_le_mul_of_nonneg_left hz (pow_nonneg ht0 4)
  linarith [radial_norm_le ht0 ht1 z]

/-- The elementary real integral responsible for the factor `1/(m+1)`. -/
lemma integral_affine_pow (a b : ℝ) (hab : a < b) (m : ℕ) :
    (∫ t : ℝ in 0..1, (a + (b - a) * t) ^ m) =
      (b ^ (m + 1) - a ^ (m + 1)) / (((m : ℝ) + 1) * (b - a)) := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hd : ∀ t : ℝ,
      HasDerivAt (fun t : ℝ => (a + (b - a) * t) ^ (m + 1) /
        (((m : ℝ) + 1) * (b - a))) ((a + (b - a) * t) ^ m) t := by
    intro t
    convert! (((((hasDerivAt_id t).const_mul (b - a)).const_add a).pow (m + 1)).div_const
      (((m : ℝ) + 1) * (b - a))) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, id, mul_one]
    field_simp
  have hi : IntervalIntegrable (fun t : ℝ => (a + (b - a) * t) ^ m) volume 0 1 :=
    (continuous_const.add (continuous_const.mul continuous_id)).pow m |>.intervalIntegrable 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  simpa [sub_div] using h

/-- Exact `O(1/m)` radial bound when the endpoint is above level `tau`. -/
lemma radialPrimitive_norm_le (m : ℕ) {z : ℂ} (hz : tau < ‖q.eval z‖) :
    ‖(radialPrimitive m).eval z‖ ≤
      ‖z‖ * ‖q.eval z‖ ^ (m + 1) / (((m : ℝ) + 1) * (‖q.eval z‖ - tau)) := by
  have hc : Continuous (fun t : ℝ => q.eval ((t : ℂ) * z) ^ m) :=
    (q.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).pow m
  have hr : Continuous (fun t : ℝ => (tau + (‖q.eval z‖ - tau) * t) ^ m) :=
    (continuous_const.add (continuous_const.mul continuous_id)).pow m
  have hi : (∫ t : ℝ in 0..1, ‖q.eval ((t : ℂ) * z) ^ m‖) ≤
      ∫ t : ℝ in 0..1, (tau + (‖q.eval z‖ - tau) * t) ^ m := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hc.norm.intervalIntegrable _ _)
      (hr.intervalIntegrable _ _)
    intro t ht
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (radial_norm_le_linear ht.1 ht.2 hz.le) m
  rw [integral_affine_pow tau _ hz m] at hi
  rw [radialPrimitive_segment, norm_mul]
  calc
    _ ≤ ‖z‖ * (∫ t : ℝ in 0..1, ‖q.eval ((t : ℂ) * z) ^ m‖) :=
      mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm (by norm_num))
        (norm_nonneg z)
    _ ≤ ‖z‖ * ((‖q.eval z‖ ^ (m + 1) - tau ^ (m + 1)) /
        (((m : ℝ) + 1) * (‖q.eval z‖ - tau))) :=
      mul_le_mul_of_nonneg_left hi (norm_nonneg z)
    _ ≤ ‖z‖ * (‖q.eval z‖ ^ (m + 1) /
        (((m : ℝ) + 1) * (‖q.eval z‖ - tau))) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
      exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg tau_pos.le _))
        (mul_nonneg (by positivity) (sub_nonneg.mpr hz.le))
    _ = _ := (mul_div_assoc _ _ _).symm

lemma radialPrimitive_norm_le_tau (m : ℕ) {z : ℂ} (hz : ‖q.eval z‖ ≤ tau) :
    ‖(radialPrimitive m).eval z‖ ≤ ‖z‖ * tau ^ m := by
  rw [radialPrimitive_segment, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
  have h : ‖∫ t : ℝ in 0..1, q.eval ((t : ℂ) * z) ^ m‖ ≤ tau ^ m * |(1 : ℝ) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (radial_norm_le_tau ht.1.le ht.2 hz) m
  simpa using h

lemma anchoredPrimitive_norm_le (m : ℕ) {z : ℂ} (hz : tau < ‖q.eval z‖) :
    ‖(anchoredPrimitive m).eval z‖ ≤
      ‖z‖ * ‖q.eval z‖ ^ (m + 1) / (((m : ℝ) + 1) * (‖q.eval z‖ - tau)) +
        ‖z0‖ * tau ^ m := by
  calc
    _ = ‖(radialPrimitive m).eval z - (radialPrimitive m).eval z0‖ := by
      simp [anchoredPrimitive]
    _ ≤ ‖(radialPrimitive m).eval z‖ + ‖(radialPrimitive m).eval z0‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (radialPrimitive_norm_le m hz)
      (radialPrimitive_norm_le_tau m q_z0_norm_lt_tau.le)

/-
# Control of the entire critical set

The derivative is an additive perturbation `p' + q^(2*n)`.  A global polynomial
bound excludes the whole unbounded exterior, and a compact positive lower
bound excludes the inner sublevel.  The primitive estimate is then applied
only at critical points, where its otherwise growing numerator is bounded.
-/

/-- The unnormalized additive perturbation. -/
def perturbedPolynomial (p : ℂ[X]) (n : ℕ) : ℂ[X] :=
  p + anchoredPrimitive (2 * n)

@[simp] lemma derivative_perturbedPolynomial (p : ℂ[X]) (n : ℕ) :
    (perturbedPolynomial p n).derivative = p.derivative + q ^ (2 * n) := by
  simp [perturbedPolynomial]

@[simp] lemma perturbedPolynomial_eval_z0 (p : ℂ[X]) (n : ℕ) :
    (perturbedPolynomial p n).eval z0 = p.eval z0 := by
  simp [perturbedPolynomial]

lemma critical_norm_eq (p : ℂ[X]) (n : ℕ) {z : ℂ}
    (hz : (perturbedPolynomial p n).derivative.eval z = 0) :
    ‖q.eval z‖ ^ (2 * n) = ‖p.derivative.eval z‖ := by
  have h : p.derivative.eval z + q.eval z ^ (2 * n) = 0 := by simpa using hz
  have hq := eq_neg_of_add_eq_zero_right h
  rw [← norm_pow, hq, norm_neg]

lemma even_pow_tendsto_zero {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Tendsto (fun n : ℕ => a ^ (2 * n)) atTop (𝓝 0) := by
  simpa only [pow_mul] using tendsto_pow_atTop_nhds_zero_of_lt_one
    (pow_nonneg ha0 2) (pow_lt_one₀ ha0 ha1 (by norm_num : 2 ≠ 0))

/-- Simultaneous localization of **all** complex critical points. -/
lemma eventually_critical_in_collar (p : ℂ[X])
    (hp : ∀ z ∈ K, p.derivative.eval z ≠ 0)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ,
      (perturbedPolynomial p n).derivative.eval z = 0 →
        1 - σ < ‖q.eval z‖ ∧ ‖q.eval z‖ < 1 + σ := by
  obtain ⟨μ, hμ, hμp⟩ := derivative_lower_bound p hp
  obtain ⟨C, hC, hCp⟩ := polynomial_growth p.derivative
  have hin : ∀ᶠ n : ℕ in atTop, (1 - σ) ^ (2 * n) < μ :=
    (even_pow_tendsto_zero (by linarith) (by linarith)).eventually_lt_const hμ
  have hout : ∀ᶠ n : ℕ in atTop, C < (1 + σ) ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < 1 + σ)).eventually
      (eventually_gt_atTop C)
  filter_upwards [hin, hout, eventually_ge_atTop p.derivative.natDegree] with n hni hno hnd
  intro z hz
  have hcrit := critical_norm_eq p n hz
  constructor
  · by_contra h
    have hR : ‖q.eval z‖ ≤ 1 - σ := le_of_not_gt h
    have hzK : z ∈ K := by change ‖q.eval z‖ ≤ 1; linarith
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hR (2 * n)
    have hmin := hμp z hzK
    linarith
  · by_contra h
    have hR : 1 + σ ≤ ‖q.eval z‖ := le_of_not_gt h
    have hR1 : 1 ≤ ‖q.eval z‖ := by linarith
    have hR0 : 0 < ‖q.eval z‖ := by linarith
    have hgrowth := hCp z
    rw [max_eq_right hR1] at hgrowth
    have hh : C * ‖q.eval z‖ ^ p.derivative.natDegree < ‖q.eval z‖ ^ (2 * n) := by
      calc
        _ < (1 + σ) ^ n * ‖q.eval z‖ ^ p.derivative.natDegree :=
          mul_lt_mul_of_pos_right hno (pow_pos hR0 _)
        _ ≤ ‖q.eval z‖ ^ n * ‖q.eval z‖ ^ n :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hR n)
            (pow_le_pow_right₀ hR1 hnd) (pow_nonneg (norm_nonneg _) _) (by positivity)
        _ = _ := by rw [two_mul, pow_add]
    linarith

/-- A uniform explicit upper bound for the anchored primitive at a critical
point in a fixed collar.  Unlike a bound on a fixed exterior collar, this
bound tends to zero. -/
lemma critical_primitive_bound (p : ℂ[X]) (n : ℕ)
    {σ V : ℝ} (hσ1 : σ < 1) (hστ : tau < 1 - σ) (hV : 0 < V)
    {z : ℂ} (hz : (perturbedPolynomial p n).derivative.eval z = 0)
    (hz1 : 1 - σ ≤ ‖q.eval z‖) (hz2 : ‖q.eval z‖ ≤ 1 + σ)
    (hzV : ‖p.derivative.eval z‖ ≤ V) :
    ‖(anchoredPrimitive (2 * n)).eval z‖ ≤
      (8 * V / (1 - σ - tau)) * (1 / ((n : ℝ) + 1)) + ‖z0‖ * tau ^ (2 * n) := by
  have hzτ : tau < ‖q.eval z‖ := hστ.trans_le hz1
  have hz2' : ‖q.eval z‖ ≤ 2 := by linarith
  have hzn : ‖z‖ ≤ 4 := (norm_lt_four hz2').le
  have hgap : 0 < 1 - σ - tau := by linarith
  have hpow : ‖q.eval z‖ ^ (2 * n) ≤ V := (critical_norm_eq p n hz).trans_le hzV
  have hnum : ‖z‖ * ‖q.eval z‖ ^ (2 * n + 1) ≤ 8 * V := by
    rw [pow_succ]
    calc
      _ ≤ 4 * (V * 2) :=
        mul_le_mul hzn
          (mul_le_mul hpow hz2' (norm_nonneg _) hV.le)
          (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) (by norm_num)
      _ = _ := by ring
  have hden : ((n : ℝ) + 1) * (1 - σ - tau) ≤
      (((2 * n : ℕ) : ℝ) + 1) * (‖q.eval z‖ - tau) := by
    apply mul_le_mul
    · norm_num
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · linarith
    · exact hgap.le
    · positivity
  have hdiv := div_le_div₀ (by positivity : 0 ≤ 8 * V) hnum
    (mul_pos (by positivity) hgap) hden
  have heq : (8 * V) / (((n : ℝ) + 1) * (1 - σ - tau)) =
      (8 * V / (1 - σ - tau)) * (1 / ((n : ℝ) + 1)) := by
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
    ring
  rw [heq] at hdiv
  exact (anchoredPrimitive_norm_le (2 * n) hzτ).trans (add_le_add hdiv le_rfl)

/-- The entire moving critical set has a small primitive quotient, for every
sufficiently large exponent.  The exponent is deliberately not specified. -/
lemma eventually_critical_control (p : ℂ[X])
    (hp : ∀ z ∈ K, p.derivative.eval z ≠ 0)
    {σ η ε : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hστ : tau < 1 - σ)
    (hη : 0 < η) (hε : 0 < ε)
    (hdist : ∀ z : ℂ, 1 - σ ≤ ‖q.eval z‖ → ‖q.eval z‖ ≤ 1 + σ → η ≤ ‖z - z0‖) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ,
      (perturbedPolynomial p n).derivative.eval z = 0 →
        1 - σ < ‖q.eval z‖ ∧ ‖q.eval z‖ < 1 + σ ∧
          ‖(anchoredPrimitive (2 * n)).eval z / (z - z0)‖ < ε := by
  obtain ⟨V, hV, hVp⟩ := derivative_upper_bound p
  let E : ℕ → ℝ := fun n =>
    (8 * V / (1 - σ - tau)) * (1 / ((n : ℝ) + 1)) + ‖z0‖ * tau ^ (2 * n)
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (8 * V / (1 - σ - tau))).add
        ((even_pow_tendsto_zero tau_pos.le tau_lt_one).const_mul ‖z0‖)
  have hsmall : ∀ᶠ n : ℕ in atTop, E n < ε * η := hE.eventually_lt_const (mul_pos hε hη)
  filter_upwards [eventually_critical_in_collar p hp hσ0 hσ1, hsmall] with n hn hEn
  intro z hz
  obtain ⟨hz1, hz2⟩ := hn z hz
  have hzd := hdist z hz1.le hz2.le
  have hz2' : ‖q.eval z‖ ≤ 2 := by linarith
  have hb := critical_primitive_bound p n hσ1 hστ hV hz hz1.le hz2.le (hVp z hz2')
  refine ⟨hz1, hz2, ?_⟩
  rw [norm_div, div_lt_iff₀ (hη.trans_le hzd)]
  exact (hb.trans_lt hEn).trans_le (mul_le_mul_of_nonneg_left hzd hε.le)

lemma q_natDegree : q.natDegree = 4 := by
  rw [q, natDegree_C_mul (inv_ne_zero radius_coe_ne_zero), natDegree_X_pow_add_C]

lemma two_le_natDegree_perturbedPolynomial (p : ℂ[X]) {n : ℕ}
    (hpn : p.derivative.natDegree < 8 * n) :
    2 ≤ (perturbedPolynomial p n).natDegree := by
  have hq : (q ^ (2 * n)).natDegree = 8 * n := by rw [natDegree_pow, q_natDegree]; omega
  have hd : (perturbedPolynomial p n).derivative.natDegree = 8 * n := by
    rw [derivative_perturbedPolynomial,
      natDegree_add_eq_right_of_natDegree_lt (hpn.trans_eq hq.symm), hq]
  have h := natDegree_derivative_le (perturbedPolynomial p n)
  rw [hd] at h
  omega

lemma eventually_two_le_natDegree (p : ℂ[X]) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ (perturbedPolynomial p n).natDegree := by
  filter_upwards [eventually_gt_atTop p.derivative.natDegree] with n hn
  apply two_le_natDegree_perturbedPolynomial p
  omega

/-- Derivative at the base point, independent of the choice of `g`. -/
def normalizingScalar (n : ℕ) : ℂ := 1 + q.eval z0 ^ (2 * n)

lemma base_derivative_eval_z0 (g : ℂ[X]) (hg : g.eval z0 = 1) :
    (basePolynomial g).derivative.eval z0 = 1 := by
  simp [basePolynomial, hg]

lemma perturbed_base_derivative_eval_z0 (g : ℂ[X]) (hg : g.eval z0 = 1) (n : ℕ) :
    (perturbedPolynomial (basePolynomial g) n).derivative.eval z0 = normalizingScalar n := by
  simp [base_derivative_eval_z0 g hg, normalizingScalar]

lemma eventually_normalizingScalar {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, normalizingScalar n ≠ 0 ∧ ‖normalizingScalar n‖ < 1 + ε := by
  have hsmall : ∀ᶠ n : ℕ in atTop, ‖q.eval z0‖ ^ (2 * n) < min 1 ε :=
    (even_pow_tendsto_zero (norm_nonneg _) q_z0_norm_lt_one).eventually_lt_const
      (lt_min zero_lt_one hε)
  filter_upwards [hsmall] with n hn
  obtain ⟨hn1, hnε⟩ := lt_min_iff.mp hn
  constructor
  · intro h
    have hh : q.eval z0 ^ (2 * n) = -1 := eq_neg_of_add_eq_zero_right h
    have hh' : ‖q.eval z0‖ ^ (2 * n) = 1 := by rw [← norm_pow, hh, norm_neg, norm_one]
    linarith
  · have h := norm_add_le (1 : ℂ) (q.eval z0 ^ (2 * n))
    rw [norm_one, norm_pow] at h
    change ‖1 + q.eval z0 ^ (2 * n)‖ < 1 + ε
    linarith

/-- For sufficiently large `n`, every critical secant of the perturbed
polynomial at `z0` has modulus greater than the derivative there. -/
theorem exists_counterexample (g : ℂ[X])
    (hg0 : g.eval z0 = 1)
    (hderiv : ∀ z ∈ K, (basePolynomial g).derivative.eval z ≠ 0)
    (hboundary : ∀ z : ℂ, ‖q.eval z‖ = 1 → 1 < ‖g.eval z‖) :
    ∃ p : ℂ[X], 2 ≤ p.natDegree ∧ p.eval z0 = 0 ∧ p.derivative.eval z0 ≠ 0 ∧
      ∀ c : ℂ, p.derivative.eval c = 0 → ‖p.derivative.eval z0‖ < ‖p.eval c / (c - z0)‖ := by
  obtain ⟨σ, δ, η, hσ0, hσ1, hστ, hδ, hη, hgood⟩ :=
    good_collar g hboundary
  have hε : 0 < δ / 2 := by positivity
  have hcontrol := eventually_critical_control (basePolynomial g) hderiv
    hσ0 hσ1 hστ hη hε (fun z hz1 hz2 => (hgood z hz1 hz2).2)
  obtain ⟨n, hn, hAn, hdegree⟩ := (hcontrol.and ((eventually_normalizingScalar hε).and
    (eventually_two_le_natDegree (basePolynomial g)))).exists
  have hp1 := perturbed_base_derivative_eval_z0 g hg0 n
  refine ⟨perturbedPolynomial (basePolynomial g) n, hdegree, by simp [basePolynomial],
    by rw [hp1]; exact hAn.1, ?_⟩
  intro z hz
  obtain ⟨hz1, hz2, hzH⟩ := hn z hz
  obtain ⟨hzg, hzd⟩ := hgood z hz1.le hz2.le
  have hzne : z - z0 ≠ 0 := norm_pos_iff.mp (hη.trans_le hzd)
  have hratio : (perturbedPolynomial (basePolynomial g) n).eval z / (z - z0) =
      g.eval z + (anchoredPrimitive (2 * n)).eval z / (z - z0) := by
    simp only [perturbedPolynomial, basePolynomial, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, add_div, mul_div_cancel_left₀ _ hzne]
  have hnorm : ‖g.eval z‖ - ‖(anchoredPrimitive (2 * n)).eval z / (z - z0)‖ ≤
      ‖(perturbedPolynomial (basePolynomial g) n).eval z / (z - z0)‖ := by
    rw [hratio]
    simpa only [norm_neg, sub_neg_eq_add] using
      norm_sub_norm_le (g.eval z) (-((anchoredPrimitive (2 * n)).eval z / (z - z0)))
  rw [hp1]
  linarith [hAn.2]

end
end Perturbation
end SmaleConstruction

/- ## The holomorphic model -/

namespace SmaleConstruction
open Complex Set Metric

lemma blaschke_normSq_difference (r : ℝ) (w : ℂ) :
    Complex.normSq (w - (r : ℂ)) - Complex.normSq (1 - (r : ℂ) * w) =
      (1 - r ^ 2) * (Complex.normSq w - 1) := by
  simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im]
  ring

lemma norm_blaschke_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {w : ℂ} (hw : ‖w‖ < 1) : ‖blaschke r w‖ < 1 := by
  have hd := blaschke_denom_ne_zero hr0 hr1 hw.le
  have hdiff := blaschke_normSq_difference r w
  rw [← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm] at hdiff
  have hr : 0 < 1 - r ^ 2 := by nlinarith
  have hw2 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  have hneg : (1 - r ^ 2) * (‖w‖ ^ 2 - 1) < 0 :=
    mul_neg_of_pos_of_neg hr (by linarith)
  have hn : ‖w - (r : ℂ)‖ < ‖1 - (r : ℂ) * w‖ := by
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  rw [blaschke, norm_div]
  exact (div_lt_iff₀ (norm_pos_iff.mpr hd)).mpr (by simpa using hn)

lemma norm_blaschke_eq_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {w : ℂ} (hw : ‖w‖ = 1) : ‖blaschke r w‖ = 1 := by
  have hd := blaschke_denom_ne_zero hr0 hr1 hw.le
  have hdiff := blaschke_normSq_difference r w
  rw [← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm, hw] at hdiff
  have hn : ‖w - (r : ℂ)‖ = ‖1 - (r : ℂ) * w‖ := by
    nlinarith [norm_nonneg (w - (r : ℂ)), norm_nonneg (1 - (r : ℂ) * w)]
  rw [blaschke, norm_div, hn, div_self (norm_ne_zero_iff.mpr hd)]

lemma Jfun_at_base : Jfun (W z0) = 0 := by
  rw [Jfun_eq_mul_deriv_W norm_W_z0_lt_one.le, Phi_W z0_mem_K]
  simp

/-- A fully normalized holomorphic model with a zero-free derivative on the
whole quartic lemniscate and strictly expanding boundary quotients. -/
theorem exists_model :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ modelG r z0 = 1 ∧
      (∀ z ∈ K, deriv (modelF r) z ≠ 0) ∧
      (∀ z : ℂ, ‖q.eval z‖ = 1 → 1 < ‖modelG r z‖) := by
  obtain ⟨r, hr0, hr1, hM⟩ := disk_exclusion (J := Jfun) (a := 1 / 32)
    continuousOn_Jfun analyticAt_Jfun_one (by norm_num)
    (by rw [Jfun_one]; push_cast; ring) (by rw [deriv_Jfun_one]; norm_num)
  have hB : blaschke r (W z0) ≠ 0 := by
    intro hz
    have hd := blaschke_denom_ne_zero hr0.le hr1 norm_W_z0_lt_one.le
    have heq : W z0 = (r : ℂ) := by
      have : W z0 - (r : ℂ) = 0 := (div_eq_zero_iff.mp hz).resolve_right hd
      exact sub_eq_zero.mp this
    apply hM (W z0) norm_W_z0_lt_one.le
    rw [Jfun_at_base, heq]
    ring
  refine ⟨r, hr0, hr1, ?_, ?_, ?_⟩
  · simp [modelG, hB]
  · intro z hz
    have hw : ‖W z‖ ≤ 1 := by simpa using W_mem_closedBall hz
    have hd := blaschke_denom_ne_zero hr0.le hr1 hw
    have he := deriv_modelF_Phi_of_mem_closedBall hr0.le hr1 hw
    rw [Phi_W hz] at he
    rw [he]
    exact div_ne_zero (hM (W z) hw) (mul_ne_zero hB (pow_ne_zero 2 hd))
  · intro z hz
    have hw := norm_W_eq_one_of_q_norm_eq_one hz
    have hb := norm_blaschke_lt_one hr0.le hr1 norm_W_z0_lt_one
    rw [modelG, norm_div, norm_blaschke_eq_one hr0.le hr1 hw]
    exact (lt_div_iff₀ (norm_pos_iff.mpr hB)).mpr (by simpa using hb)

end SmaleConstruction

-- The prescribed negation names both proof binders `hP` and `hz`.
set_option linter.unusedVariables false in
theorem solution : ¬ (∀ (P : ℂ[X]) (hP : 2 ≤ P.natDegree) (z : ℂ)
    (hz : P.derivative.eval z ≠ 0),
    ∃ c : ℂ, P.derivative.eval c = 0 ∧
      ‖(P.eval z - P.eval c) / (z - c)‖ ≤
        (((P.natDegree : ℝ) - 1) / P.natDegree) * ‖P.derivative.eval z‖) := by
  intro h
  obtain ⟨r, hr0, hr1, hnorm, hderiv, hboundary⟩ := SmaleConstruction.exists_model
  obtain ⟨g, hg0, hgderiv, hgboundary⟩ :=
    SmaleConstruction.exists_base_polynomial hr0 hr1 hnorm hderiv hboundary
  obtain ⟨P, hP, hzero, hreg, hbad⟩ :=
    SmaleConstruction.Perturbation.exists_counterexample g hg0 hgderiv hgboundary
  obtain ⟨c, hc, hle⟩ := h P hP SmaleConstruction.z0 hreg
  have hgt := hbad c hc
  rw [hzero, zero_sub, norm_div, norm_neg, norm_sub_rev] at hle
  rw [norm_div] at hgt
  have hd : (0 : ℝ) < P.natDegree := by exact_mod_cast (show 0 < P.natDegree by omega)
  have hfactor : ((P.natDegree : ℝ) - 1) / P.natDegree ≤ 1 :=
    (div_le_one hd).mpr (sub_le_self _ zero_le_one)
  exact hgt.not_ge (hle.trans (mul_le_of_le_one_left (norm_nonneg _) hfactor))

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
