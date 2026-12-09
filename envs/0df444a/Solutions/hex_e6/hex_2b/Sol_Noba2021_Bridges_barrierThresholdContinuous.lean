-- Prove2me | solution 1 for Noba2021.Bridges.barrierThresholdContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:51:17.091616+00:00
-- url     : https://prove2.me/submissions/4e4b3f06-e267-4c20-822e-3171ab4eabb8

import Theorems.hex_70.hex_b0.Thm_Noba2021_Bridges_antitoneBarrierThreshold
import Mathlib
open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (β : ℝ) (hβ : 1 < β)
    (hanti : AntitoneOn f (Ioi 0)) (hlim : Tendsto f atTop (𝓝 0))
    (hzero : Tendsto f (𝓝[>]0) (𝓝 1)) (hcont : ContinuousOn f (Ioi 0)) :
    let a := sInf {b : ℝ | 0 < b ∧ β*f b ≤ 1}
    0 < a ∧ β*f a = 1 := by
  dsimp only
  let S := {b : ℝ | 0 < b ∧ β*f b ≤ 1}
  let a := sInf S
  have hb : 0 < β := zero_lt_one.trans hβ
  obtain ⟨hne,hB,ha,hbelow,habove⟩ :=
    Noba2021.Bridges.antitoneBarrierThreshold f β hb hanti hlim
  have hsmall : ∀ᶠ b in 𝓝[>] (0:ℝ), 1 < β * f b := by
    exact (hzero.const_mul β).eventually (lt_mem_nhds (by simpa only [mul_one] using hβ))
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhdsWithin_iff.mp hsmall
  have hlow : ε ≤ a := by
    refine le_csInf hne fun b hb' => ?_
    by_contra! h
    exact hb'.2.not_gt (hh ⟨by
      change dist b 0 < ε
      rw [Real.dist_eq,sub_zero,abs_of_pos hb'.1]
      exact h, hb'.1⟩)
  have hap : 0 < a := hε.trans_le hlow
  have hca : ContinuousAt (fun b => β*f b) a :=
    continuousAt_const.mul ((hcont a hap).continuousAt (Ioi_mem_nhds hap))
  have hright : β*f a ≤ 1 := by
    have H : Tendsto (fun b => β*f b) (𝓝[>]a) (𝓝 (β*f a)) :=
      hca.tendsto.mono_left nhdsWithin_le_nhds
    have hh : ∀ᶠ b in 𝓝[>]a, a < b := self_mem_nhdsWithin
    exact le_of_tendsto H (hh.mono (fun b hb => habove b hb))
  have hleft : 1 ≤ β*f a := by
    have H : Tendsto (fun b => β*f b) (𝓝[<]a) (𝓝 (β*f a)) :=
      hca.tendsto.mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto H
    have hl : ∀ᶠ b in 𝓝[<]a, 0 < b := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hap)
    filter_upwards [hl,self_mem_nhdsWithin] with b hp hba
    exact (hbelow b hp hba).le
  exact ⟨hap,le_antisymm hright hleft⟩
