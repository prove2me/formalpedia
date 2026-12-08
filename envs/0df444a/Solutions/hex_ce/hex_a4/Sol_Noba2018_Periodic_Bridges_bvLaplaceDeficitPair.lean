-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.bvLaplaceDeficitPair
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:24:55.99516+00:00
-- url     : https://prove2.me/submissions/62eecc96-91f1-477c-ace8-27641b665655

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (N D : ℝ → ℝ) (d : ℝ) (hd : 0 < d)
    (hN : MonotoneOn N (Ioi 0)) (hNlim : Tendsto N atTop atTop)
    (hD : Tendsto (fun θ : ℝ => D θ/θ) atTop (𝓝 d)) :
    let A : ℝ → ℝ := fun θ => N θ/(θ*D θ)
    (∀ᶠ θ : ℝ in atTop, (1/4096)*A θ ≤ A (16*θ)) ∧
      Tendsto (fun θ : ℝ => θ^2*A θ) atTop atTop := by
  let A : ℝ → ℝ := fun θ => N θ/(θ*D θ)
  have hD' : ∀ᶠ θ : ℝ in atTop, d/2 < D θ/θ ∧ D θ/θ < 2*d :=
    hD.eventually (Ioo_mem_nhds (half_lt_self hd) (by linarith))
  have hs : Tendsto (fun θ : ℝ => 16*θ) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [eventually_ge_atTop (z/16)] with θ hθ
    linarith
  have hn : ∀ᶠ θ : ℝ in atTop, 0 ≤ N θ := (tendsto_atTop.1 hNlim) 0
  refine ⟨?_,?_⟩
  · filter_upwards [hD',hs.eventually hD',hn,eventually_gt_atTop (0:ℝ)] with θ hθ h16 hNθ hθp
    have h16p : 0 < 16*θ := by positivity
    have hL := (lt_div_iff₀ hθp).1 hθ.1
    have hR := (div_lt_iff₀ h16p).1 h16.2
    have hp : 0 < D θ := (by positivity : 0 < d/2*θ).trans hL
    have hp' : 0 < D (16*θ) :=
      (by positivity : 0 < d/2*(16*θ)).trans ((lt_div_iff₀ h16p).1 h16.1)
    have hDen : (16*θ)*D (16*θ) ≤ 4096*(θ*D θ) := by
      have h64 : D (16*θ) ≤ 64*D θ := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h64 h16p.le,hp.le,
        mul_nonneg hp.le hθp.le]
    have h0 : 0 < θ*D θ := mul_pos hθp hp
    change 1/4096*(N θ/(θ*D θ)) ≤ N (16*θ)/((16*θ)*D (16*θ))
    rw [show (1/4096 : ℝ)*(N θ/(θ*D θ)) = N θ/(4096*(θ*D θ)) by
      field_simp [h0.ne']]
    exact (div_le_div_of_nonneg_left hNθ (mul_pos h16p hp') hDen).trans
      (div_le_div_of_nonneg_right (hN (mem_Ioi.mpr hθp) (mem_Ioi.mpr h16p) (by linarith)) (mul_pos h16p hp').le)
  · refine (tendsto_atTop.2 fun b => ?_)
    filter_upwards [hD',hn,(tendsto_atTop.1 hNlim) (2*d*b),eventually_gt_atTop (0:ℝ)] with θ hθ hNθ hb hθp
    have hL := (lt_div_iff₀ hθp).1 hθ.1
    have hp : 0 < D θ := (by positivity : 0 < d/2*θ).trans hL
    have hDb := (div_lt_iff₀ hθp).1 hθ.2
    change b ≤ θ^2*(N θ/(θ*D θ))
    rw [show θ^2*(N θ/(θ*D θ)) = N θ/(D θ/θ) by
      field_simp [hθp.ne',hp.ne']]
    have hDp : 0 < D θ/θ := div_pos hp hθp
    exact ((le_div_iff₀ (by positivity : 0 < 2*d)).2 (by linarith)).trans
      (div_le_div_of_nonneg_left hNθ hDp hθ.2.le)
