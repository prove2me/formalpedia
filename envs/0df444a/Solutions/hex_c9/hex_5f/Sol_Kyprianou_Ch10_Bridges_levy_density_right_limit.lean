-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.levy_density_right_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T20:49:11.260641+00:00
-- url     : https://prove2.me/submissions/6480966e-5ea1-420e-9c7b-aa5bad27b4ab

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyDensity)
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X) (x t : Time) (w : Ω)
    (a : ℕ → Time) (ha : Tendsto a atTop (nhds t)) (hge : ∀ n, t ≤ a n) :
    Tendsto (fun n : ℕ => levyDensity X x (a n) w)
      atTop (nhds (levyDensity X x t w)) := by
  let τ := Levy.firstStrictNegative X.path w
  have harr : Tendsto a atTop (nhdsWithin t (Ici t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall hge⟩
  change Tendsto (fun n => if (a n : Mass) < τ then
    ENNReal.ofReal (X.path (a n) w / (x : ℝ)) else 0) atTop
    (nhds (if (t : Mass) < τ then ENNReal.ofReal (X.path t w / (x : ℝ)) else 0))
  by_cases ht : (t : Mass) < τ
  · rw [if_pos ht]
    have hcast : Tendsto (fun n => (a n : Mass)) atTop (nhds (t : Mass)) :=
      ENNReal.continuous_coe.continuousAt.tendsto.comp ha
    have hev : ∀ᶠ n in atTop, (a n : Mass) < τ := hcast.eventually_lt_const ht
    apply Tendsto.congr' (f₁ := fun n => ENNReal.ofReal (X.path (a n) w / (x : ℝ)))
    · filter_upwards [hev] with n hn
      rw [if_pos hn]
    · exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((hX.1 w t).comp harr).div_const (x : ℝ))
  · rw [if_neg ht]
    have hn (n : ℕ) : ¬ (a n : Mass) < τ := fun h =>
      ht ((ENNReal.coe_le_coe.mpr (hge n)).trans_lt h)
    simp only [if_neg (hn _)]
    exact tendsto_const_nhds
