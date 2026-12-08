-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.killedMassUniformSandwich
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:45:42.756927+00:00
-- url     : https://prove2.me/submissions/f9b1ce89-ff0f-4b41-b11f-a96cfa309d45

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic
open Filter Set
open scoped Topology
set_option autoImplicit false

theorem solution (C : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (a : ℝ)
    (hF : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 1))
    (hUp : ∀ r > 0, ∀ y ≥ a, C r y ≤ 1)
    (hMon : ∀ r > 0, ∀ y ≥ a, C r a ≤ C r y)
    (hRect : ∀ r > 0, ∀ δ > 0, F δ*(1-Real.exp (-(r*δ))) ≤ C r a) :
    ∀ ε > 0, ∀ᶠ r in atTop, ∀ y ≥ a, |C r y-1| < ε := by
  intro ε hε
  have hN : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hE : ∀ᶠ δ : ℝ in 𝓝[>] 0, 1-ε < F δ := hF.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨δ,hδ,hFδ⟩ := (hN.and hE).exists
  have hMul : Tendsto (fun r : ℝ => r*δ) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos hδ).2 tendsto_id
  have hExp : Tendsto (fun r : ℝ => Real.exp (-(r*δ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hMul
  have hProd : Tendsto (fun r : ℝ => F δ*(1-Real.exp (-(r*δ)))) atTop (𝓝 (F δ)) := by
    simpa only [sub_zero,mul_one] using
      (tendsto_const_nhds (x := F δ)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hExp)
  filter_upwards [eventually_gt_atTop (0:ℝ),hProd.eventually (Ioi_mem_nhds hFδ)] with r hr hR
  intro y hy
  rw [abs_of_nonpos (sub_nonpos.mpr (hUp r hr y hy))]
  have hh := hR.trans_le ((hRect r hr δ hδ).trans (hMon r hr y hy))
  linarith
