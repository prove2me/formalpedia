-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.positiveRootInverseDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:10:45.966111+00:00
-- url     : https://prove2.me/submissions/e95bb8cd-eedb-4efb-bd6d-ca4c90d00321

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (ψ Φ : ℝ → ℝ) (q : ℝ) (hq : 0 < q)
    (hzero : ψ 0 = 0) (hconv : ConvexOn ℝ (Ici 0) ψ)
    (hroot : ∀ p > 0, 0 < Φ p ∧ ψ (Φ p) = p ∧
      ∀ t ≥ 0, (Φ p < t ↔ p < ψ t))
    (hd : DifferentiableAt ℝ ψ (Φ q)) :
    0 < deriv ψ (Φ q) ∧ HasDerivAt Φ (1/deriv ψ (Φ q)) q := by
  obtain ⟨hp0,hpq,hdom⟩ := hroot q hq
  have hg : 0 < deriv ψ (Φ q) := by
    have H := hconv.slope_le_deriv (mem_Ici.mpr (le_refl (0 : ℝ)))
      (mem_Ici.mpr hp0.le) hp0 hd
    have H' : q / Φ q ≤ deriv ψ (Φ q) := by
      simpa [slope_def_field,hzero,hpq] using H
    exact (div_pos hq hp0).trans_le H'
  have hc : ContinuousAt Φ q := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let m := min (Φ q/2) (ε/2)
    let a := Φ q-m
    let b := Φ q+ε/2
    have hm : 0 < m := lt_min (by positivity) (by positivity)
    have hmφ : m ≤ Φ q/2 := min_le_left _ _
    have hmε : m ≤ ε/2 := min_le_right _ _
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have ha' : a < Φ q := by dsimp [a]; linarith
    have hb' : Φ q < b := by dsimp [b]; linarith
    have hb : 0 ≤ b := (hp0.trans hb').le
    have hbelow : ψ a < q := by
      let u := a / Φ q
      have hu0 : 0 ≤ u := div_nonneg ha hp0.le
      have hu1 : u < 1 := (div_lt_one hp0).2 ha'
      have he : u * Φ q = a := div_mul_cancel₀ _ hp0.ne'
      have H := hconv.2 (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr hp0.le)
        (sub_nonneg.mpr hu1.le) hu0 (sub_add_cancel (1 : ℝ) u)
      simp only [smul_eq_mul,mul_zero,zero_add,he,hzero,hpq] at H
      exact H.trans_lt (by nlinarith)
    have habove : q < ψ b := (hdom b hb).1 hb'
    let δ := min (q/2) (min (q-ψ a) (ψ b-q))
    have hδq : δ ≤ q/2 := min_le_left _ _
    have hδa : δ ≤ q-ψ a := (min_le_right _ _).trans (min_le_left _ _)
    have hδb : δ ≤ ψ b-q := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨δ,lt_min (by positivity) (lt_min (sub_pos.mpr hbelow) (sub_pos.mpr habove)),?_⟩
    intro p hp
    rw [Real.dist_eq,abs_lt] at hp ⊢
    have hp' : 0 < p := by linarith [hp.1]
    have hpa : ψ a < p := by linarith [hp.1]
    have hpb : p < ψ b := by linarith [hp.2]
    have hda : a ≤ Φ p := le_of_not_gt (fun h => hpa.not_ge ((hroot p hp').2.2 a ha |>.1 h).le)
    have hdb : Φ p < b := ((hroot p hp').2.2 b hb).2 hpb
    dsimp [a,b] at hda hdb
    exact ⟨by linarith,by linarith⟩
  have he : ∀ᶠ y in 𝓝 q, ψ (Φ y) = y := by
    filter_upwards [Ioi_mem_nhds hq] with y hy
    exact (hroot y hy).2.1
  exact ⟨hg,by simpa [one_div] using
    HasDerivAt.of_local_left_inverse hc hd.hasDerivAt hg.ne' he⟩
