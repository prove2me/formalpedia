-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.stopped_levy_density_as_forward_mass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T21:19:18.548481+00:00
-- url     : https://prove2.me/submissions/34dda6d9-e66c-45b5-b644-8904096a6728

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyDensity)

set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (x t : Time) (w : Ω) :
    let σ := Clock.inverse (Clock.reciprocal X.path w) (t : Mass)
    (if σ = ⊤ then 0 else levyDensity X x σ.toNNReal w) =
      ENNReal.ofReal ((lampertiForward X (fun _ => ⊤) w t).toReal / (x : ℝ)) := by
  intro σ
  let τ := Levy.firstStrictNegative X.path w
  change (if σ = ⊤ then 0 else levyDensity X x σ.toNNReal w) =
    ENNReal.ofReal ((if (⊤ : Mass) ≠ ⊤ ∧ ⊤ ≤ σ then (⊤ : Mass)
        else if τ ≠ ⊤ ∧ τ ≤ σ then 0
        else if σ = ⊤ then ⊤
        else ENNReal.ofReal (X.path σ.toNNReal w)).toReal / (x : ℝ))
  simp only [ne_eq, not_true_eq_false, false_and, if_false]
  by_cases hσ : σ = ⊤
  · rw [if_pos hσ]
    split <;> simp [hσ]
  · rw [if_neg hσ, if_neg hσ]
    have hs : ((σ.toNNReal : Time) : Mass) = σ := ENNReal.coe_toNNReal hσ
    change (if (σ.toNNReal : Mass) < τ then
        ENNReal.ofReal (X.path σ.toNNReal w / (x : ℝ)) else 0) = _
    rw [hs]
    by_cases h : σ < τ
    · rw [if_pos h, if_neg (fun a => h.not_ge a.2)]
      have hp : 0 ≤ X.path σ.toNNReal w := by
        by_contra! hn
        exact h.not_ge (sInf_le (show σ ∈ {t : Mass | t ≠ ⊤ ∧ X.path t.toNNReal w < 0}
          from ⟨hσ,hn⟩))
      rw [ENNReal.toReal_ofReal hp]
    · have hle : τ ≤ σ := le_of_not_gt h
      rw [if_neg h, if_pos ⟨ne_top_of_le_ne_top hσ hle, hle⟩]
      simp
