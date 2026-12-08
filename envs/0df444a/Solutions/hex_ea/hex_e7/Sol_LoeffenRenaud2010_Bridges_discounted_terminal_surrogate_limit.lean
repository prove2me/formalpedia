-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.discounted_terminal_surrogate_limit
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:15:29.223916+00:00
-- url     : https://prove2.me/submissions/356bbb1b-60ce-432a-aeeb-083feb3b5a1f

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → ℝ) (hZ : Integrable Z P) (A : ℕ → Set Ω)
    (hA : ∀ n, MeasurableSet (A n)) (hM : Monotone A)
    (hZ0 : ∀ w ∉ ⋃ n, A n, Z w = 0)
    (C : ℕ → ℝ≥0∞) (c : ℝ≥0∞) (hc : Tendsto C atTop (𝓝 c))
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (v : ℝ)
    (h : ∀ n, (C n : EReal) +
      (fun z : ℝ => (z : EReal)) ((∫ w, (A n).indicator Z w ∂P)-r n) ≤ v) :
    (c : EReal) + (fun z : ℝ => (z : EReal)) (∫ w, Z w ∂P) ≤ v := by
  classical
  have hind : Tendsto (fun n => ∫ w, (A n).indicator Z w ∂P) atTop (𝓝 (∫ w, Z w ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun w => ‖Z w‖)
    · intro n; exact (hZ.indicator (hA n)).aestronglyMeasurable
    · exact hZ.norm
    · intro n; exact Filter.Eventually.of_forall fun w => by
        rw [Set.indicator_apply]; split_ifs <;> simp
    · exact Filter.Eventually.of_forall fun w => by
        by_cases hw : w ∈ ⋃ n, A n
        · obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hw
          apply tendsto_const_nhds.congr'
          filter_upwards [Filter.eventually_ge_atTop m] with n hn
          rw [Set.indicator_of_mem (hM hn hm)]
        · have := hZ0 w hw
          apply tendsto_const_nhds.congr'
          filter_upwards with n
          have hn : w ∉ A n := fun hn => hw (Set.mem_iUnion.2 ⟨n, hn⟩)
          simp [Set.indicator, hn, this]
  have hr' : Tendsto (fun n => ∫ w, (A n).indicator Z w ∂P - r n) atTop (𝓝 (∫ w, Z w ∂P)) := by
    simpa using hind.sub hr
  have h1 : Tendsto (fun n => (C n : EReal)) atTop (𝓝 (c : EReal)) :=
    (continuous_coe_ennreal_ereal.tendsto c).comp hc
  have h2 : Tendsto (fun n => ((∫ w, (A n).indicator Z w ∂P - r n : ℝ) : EReal)) atTop
      (𝓝 ((∫ w, Z w ∂P : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hr'
  have hE := (EReal.continuousAt_add (p := ((c : EReal), ((∫ w, Z w ∂P : ℝ) : EReal)))
    (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))).tendsto.comp (h1.prodMk_nhds h2)
  exact le_of_tendsto' hE h

