-- Prove2me | solution 1 for Kyprianou.Ch06.persistenceSeriesComparison
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:42:55.808965+00:00
-- url     : https://prove2.me/submissions/183d3c5e-9b0c-40ce-b469-a50eb1d1f1d5

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
open Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

/-- The logarithmic sign series diverges uniformly if its exponential
persistence probability vanishes, and is bounded if persistence is
bounded away from zero. -/
theorem solution (F T : Real → ENNReal) (b : Real → Real)
    (hF : ∀ h, 0<h → F h=ENNReal.ofReal (b h))
    (hT : ∀ h, 0<h → (T h).toReal=Real.exp (-b h))
    (hfin : ∀ h, T h≤1) :
    ((∀ e : Real, 0<e → ∃ δ : Real, 0<δ ∧
        ∀ h, 0<h → h<δ → T h≤ENNReal.ofReal e) →
      ∀ M : ENNReal, M<⊤ → ∃ δ : Real, 0<δ ∧
        ∀ h, 0<h → h<δ → M≤F h) ∧
    ((∃ c : ENNReal, 0<c ∧ c<⊤ ∧ ∃ δ : Real, 0<δ ∧
        ∀ h, 0<h → h<δ → c≤T h) →
      ∃ C : ENNReal, C<⊤ ∧ ∃ δ : Real, 0<δ ∧
        ∀ h, 0<h → h<δ → F h≤C) := by
  constructor
  · intro hsmall M hM
    obtain ⟨δ,hδ,hd⟩ := hsmall (Real.exp (-M.toReal)) (Real.exp_pos _)
    refine ⟨δ,hδ,fun h hh hlt => ?_⟩
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hd h hh hlt)
    rw [hT h hh,ENNReal.toReal_ofReal (Real.exp_pos _).le] at ht
    rw [hF h hh,← ENNReal.ofReal_toReal hM.ne]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_le_exp.mp ht])
  · rintro ⟨c,hc,hct,δ,hδ,hd⟩
    have hcR : 0<c.toReal := ENNReal.toReal_pos (ne_of_gt hc) hct.ne
    refine ⟨ENNReal.ofReal (-Real.log c.toReal),ENNReal.ofReal_lt_top,
      δ,hδ,fun h hh hlt => ?_⟩
    have ht := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (hfin h)) (hd h hh hlt)
    rw [hT h hh,← Real.exp_log hcR] at ht
    rw [hF h hh]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_le_exp.mp ht])
