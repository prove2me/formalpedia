-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.log_concave_slope_limit_at_positive_origin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:25:51.830876+00:00
-- url     : https://prove2.me/submissions/5e993aff-4e98-4f01-bab4-36cd5a31d349

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.LiminfLimsup

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (W : ℝ → ℝ)
    (h0 : 0 < W 0)
    (hc : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 (W 0)))
    (hp : ∀ a > 0, 0 < W a)
    (hd : ∀ a > 0, DifferentiableAt ℝ W a)
    (hlog : ConcaveOn ℝ (Ioi 0) (fun x => Real.log (W x))) :
    Tendsto (fun x => ((deriv W x : ℝ) : EReal)) (𝓝[>] (0 : ℝ))
      (𝓝 (liminf (fun x => ((deriv W x : ℝ) : EReal)) (𝓝[>] (0 : ℝ)))) := by
  let f : ℝ → EReal := fun y => (deriv W y / W y : ℝ)
  have heq (y : ℝ) (hy : 0 < y) : deriv (fun x => Real.log (W x)) y = deriv W y / W y :=
    (((hd y hy).hasDerivAt.log (hp y hy).ne')).deriv
  have ha := hlog.antitoneOn_deriv (fun y hy => ((hd y hy).hasDerivAt.log (hp y hy).ne').differentiableAt)
  have H : Antitone (fun x : Ioi (0 : ℝ) => f x) := by
    intro x y hxy
    exact EReal.coe_le_coe_iff.mpr (by rw [← heq x x.2,← heq y y.2]; exact ha x.2 y.2 hxy)
  let L : EReal := ⨆ x : Ioi (0 : ℝ), f x
  have hL : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    rw [← map_coe_Ioi_atBot]
    exact tendsto_map'_iff.mpr (tendsto_atBot_iSup H)
  have hW := EReal.tendsto_coe.mpr hc
  have hne : (W 0 : EReal) ≠ 0 := by exact_mod_cast h0.ne'
  have hm := EReal.Tendsto.mul hW hL (Or.inl hne) (Or.inl hne)
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  have hf : Tendsto (fun x => ((deriv W x : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 ((W 0 : EReal)*L)) := by
    apply hm.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
    dsimp [f]
    rw [← EReal.coe_mul, mul_div_cancel₀ _ (hp x hx).ne']
  simpa only [hf.liminf_eq] using hf
