-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.small_time_affine_laplace_generator_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:19:00.985508+00:00
-- url     : https://prove2.me/submissions/73bd9203-9d38-45bd-8068-3d87ab556551

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Slope

open Filter Set
open scoped Topology
set_option autoImplicit false

theorem solution
    (u : ℝ → ℝ) (θ ψ : ℝ) (h0 : u 0 = θ)
    (hD : HasDerivWithinAt u (-ψ) (Ici 0) 0) :
    Tendsto (fun h : ℝ => θ/h + (Real.exp (-(h^2 * u h)) - 1) / (h*h^2))
      (𝓝[>] (0:ℝ)) (𝓝 ψ) := by
  have hID : Ici (0:ℝ) \ {0} = Ioi 0 := by ext x; simp [lt_iff_le_and_ne, ne_comm]
  have hd := hasDerivWithinAt_iff_tendsto_slope.mp hD
  rw [hID] at hd
  simp only [slope_fun_def_field, h0, sub_zero] at hd
  have hm : Tendsto (fun h : ℝ => (θ-u h)/h) (𝓝[>] (0:ℝ)) (𝓝 ψ) := by
    convert hd.neg using 1
    · ext h
      ring
    · simp
  have hx : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 θ) := by
    rw [← h0]
    exact hD.continuousWithinAt.mono Ioi_subset_Ici_self
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hv : Tendsto (fun h : ℝ => -(h^2 * u h)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((hh.pow 2).mul hx).neg
  let R := fun h : ℝ =>
    (Real.exp (-(h^2 * u h)) - 1 + h^2 * u h) / (h*h^2)
  have hR : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hB : Tendsto (fun h : ℝ => h * |u h|^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using hh.mul (hx.abs.pow 2)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hB
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)), hv (Ioo_mem_nhds
      (show (-1:ℝ) < 0 by norm_num) (show (0:ℝ) < 1 by norm_num))] with h hp hV
    have hp' : 0 < h := hp
    have hV' : |-(h^2 * u h)| ≤ 1 := (abs_lt.mpr hV).le
    have hE : |Real.exp (-(h^2 * u h)) - 1 + h^2*u h| ≤ |-(h^2 * u h)|^2 := by
      simpa only [sub_neg_eq_add, Real.norm_eq_abs] using Real.norm_exp_sub_one_sub_id_le hV'
    dsimp [R]
    rw [abs_div, abs_of_pos (by positivity : 0 < h*h^2)]
    apply (div_le_iff₀ (by positivity : 0 < h*h^2)).mpr
    refine hE.trans_eq ?_
    rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg h)]
    ring
  have hsum := hm.add hR
  rw [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with h hh
  have hn : h ≠ 0 := (show 0 < h from hh).ne'
  dsimp [R]
  field_simp
  ring
