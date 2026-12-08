-- Prove2me | solution 1 for Noba2018.Periodic.rootParameterLimits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:34:10.619228+00:00
-- url     : https://prove2.me/submissions/7e7d81c9-9de2-450f-8cad-6750eb84b36e

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology
set_option autoImplicit false

/-- The positive root's monotonicity and two limiting regimes follow directly
from its comparison with the exponent, with no global inverse choice. -/
theorem solution (ψ Φ : ℝ → ℝ) (q : ℝ) (hq : 0 < q)
    (hroot : ∀ p > 0, 0 < Φ p ∧ ψ (Φ p) = p ∧
      ∀ a ≥ 0, (Φ p < a ↔ p < ψ a)) :
    StrictMonoOn (fun r => Φ (q+r)) (Ici 0) ∧
    Tendsto (fun r => Φ (q+r)) atTop atTop ∧
    Tendsto (fun r => Φ (q+r)) (𝓝[>] (0:ℝ)) (𝓝 (Φ q)) := by
  have hΦq := hroot q hq
  have hθ (r : ℝ) (hr : 0 ≤ r) := hroot (q+r) (add_pos_of_pos_of_nonneg hq hr)
  have hmono : StrictMonoOn (fun r => Φ (q+r)) (Ici 0) := by
    intro r hr s hs hrs
    apply ((hθ r hr).2.2 _ (hθ s hs).1.le).mpr
    rw [(hθ s hs).2.1]
    linarith
  refine ⟨hmono,?_,?_⟩
  · apply tendsto_atTop.2
    intro a
    let b := max a 1
    have hb : 0 ≤ b := zero_le_one.trans (le_max_right a 1)
    filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_gt_atTop (ψ b-q)] with r hr hbr
    have ht : ¬ Φ (q+r) < b := by
      rw [(hθ r hr).2.2 b hb]
      linarith
    exact (le_max_left a 1).trans (le_of_not_gt ht)
  · refine tendsto_order.2 ⟨?_,?_⟩
    · intro a ha
      filter_upwards [(self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi 0)] with r hr
      have hr' : 0 < r := hr
      have hm : Φ (q+(0:ℝ)) ≤ Φ (q+r) :=
        hmono.monotoneOn (show 0 ∈ Ici (0:ℝ) from self_mem_Ici) (show r ∈ Ici (0:ℝ) from mem_Ici.mpr hr'.le) hr'.le
      exact ha.trans_le (by simpa only [add_zero] using hm)
    · intro a ha
      have ha0 : 0 ≤ a := hΦq.1.le.trans ha.le
      have hapos : 0 < ψ a-q := sub_pos.mpr ((hΦq.2.2 a ha0).mp ha)
      filter_upwards [(self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi 0),
        nhdsWithin_le_nhds (Iio_mem_nhds hapos)] with r hr hu
      exact ((hθ r (le_of_lt (show 0 < r from hr))).2.2 a ha0).mpr (by change r < ψ a-q at hu; linarith)

#print axioms solution
