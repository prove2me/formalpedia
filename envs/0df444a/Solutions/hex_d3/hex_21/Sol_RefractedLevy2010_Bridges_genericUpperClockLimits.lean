-- Prove2me | solution 1 for RefractedLevy2010.Bridges.genericUpperClockLimits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:41:53.902349+00:00
-- url     : https://prove2.me/submissions/8ae5a8b5-2bef-4501-8414-100d213d7f2e

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_5f.hex_d4.Thm_RefractedLevy2010_Bridges_aeMonotoneClocksAtMeanContinuity
import Theorems.hex_99.hex_05.Thm_RefractedLevy2010_Bridges_upperClockConvergesAtStableBarrier

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal NNReal Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hU : ∀ a, AEMeasurable (upper U a) P) (hlim : UniformOnCompacts P Un U) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ a ∉ bad,
      ∀ᵐ ω ∂P, Tendsto (fun n => upper (Un n) a ω) atTop (𝓝 (upper U a ω)) := by
  have hM (ω : Ω) : Monotone (fun a => upper U a ω) := by
    intro s t hst
    exact le_iInf₂ fun u hu => (iInf_le _ u).trans (iInf_le _ ⟨hu.1,hst.trans_lt hu.2⟩)
  let G (a : ℝ) := ∫⁻ ω, ((upper U a ω)⁻¹+1)⁻¹ ∂P
  obtain ⟨hCount,hGood⟩ := Bridges.aeMonotoneClocksAtMeanContinuity P (upper U) hU hM
  refine ⟨{a | ¬ContinuousAt G a},hCount,?_⟩
  intro a ha
  have hG : ContinuousAt G a := not_not.mp ha
  let ε (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  have hε (n : ℕ) : 0 < ε n := inv_pos.mpr (by positivity)
  have hE : Antitone ε := by
    intro i j hij
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have hAt : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro s
    obtain ⟨k,hk⟩ := exists_nat_ge s
    filter_upwards [eventually_ge_atTop k] with n hn
    have H : (k:ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hEL : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hAt
  have hl : Tendsto (fun n => a-ε n) atTop (𝓝 a) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hEL
  have hr : Tendsto (fun n => a+ε n) atTop (𝓝 a) := by
    simpa only [add_zero] using tendsto_const_nhds.add hEL
  have hS := hGood a (fun n => a-ε n) (fun n => a+ε n) hG
    (fun i j hij => sub_le_sub_left (hE hij) _) (fun i j hij => add_le_add_right (hE hij) _)
    (fun n => sub_le_self _ (hε n).le) (fun n => le_add_of_nonneg_right (hε n).le) hl hr
  have hUn : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ e > (0:ℝ), ∃ N : ℕ,
     ∀ n ≥ N, ∀ t ≤ (k:ℝ≥0), |Un n t ω-U t ω|<e :=
    ae_all_iff.mpr (fun k => hlim k)
  filter_upwards [hS,hUn] with w hw hW
  refine Bridges.upperClockConvergesAtStableBarrier U Un w a ε hε ?_ hw.1 hw.2
  intro T e he
  obtain ⟨k,hk⟩ := exists_nat_ge T
  obtain ⟨N,hN⟩ := hW k e he
  filter_upwards [eventually_ge_atTop N] with n hn t ht
  exact (hN n hn t (ht.trans hk)).le
