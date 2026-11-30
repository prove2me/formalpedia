-- Prove2me | solution 1 for FoundationsRL.E2DStructured.e2d_regret_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:37:27.727781+00:00
-- url     : https://prove2.me/submissions/50e130e1-c4eb-4f30-bb33-180611b2a3ee

import Mathlib
import Definitions.hex_d1.hex_c9.Def_FoundationsRL_E2DStructured_IsRewardClass
import Definitions.hex_73.hex_5d.Def_FoundationsRL_E2DStructured_HasFiniteGame
import Definitions.hex_b8.hex_e7.Def_FoundationsRL_E2DStructured_decHull
import Definitions.hex_a7.hex_07.Def_FoundationsRL_E2DStructured_decSup
import Definitions.hex_0b.hex_f3.Def_FoundationsRL_E2DStructured_IsE2DChoice
import Definitions.hex_13.hex_6d.Def_FoundationsRL_E2DStructured_regret
import Definitions.hex_ae.hex_44.Def_FoundationsRL_E2DStructured_OnlineRegressionGuarantee
import Theorems.hex_83.hex_6e.Thm_FoundationsRL_E2DStructured_ereal_sum_bound
import Theorems.hex_38.hex_af.Thm_FoundationsRL_E2DStructured_dec_hull_eq_dec_sup

open MeasureTheory
open scoped ENNReal
open FoundationsRL.E2DStructured

theorem solution {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Set (D → ℝ)) (hF : IsRewardClass F)
    (fstar : D → ℝ) (hfstar : fstar ∈ F) (γ : ℝ) (hγ : 0 < γ) (T : ℕ) (δ est : ℝ)
    (p : ℕ → Ω → ProbabilityMeasure D) (fhat : ℕ → Ω → D → ℝ)
    (hfhat : ∀ t < T, ∀ ω, Measurable (fhat t ω))
    (hE2D : ∀ t < T, ∀ ω, IsE2DChoice γ F (fhat t ω) (p t ω))
    (horacle : OnlineRegressionGuarantee P T δ est p fhat fstar) :
    ENNReal.ofReal (1 - δ) ≤ P {ω | ((regret T fstar (fun t => p t ω) : ℝ≥0∞) : EReal) ≤
        decSup γ F * (T : EReal) + (γ : EReal) * (est : EReal)} ∧
    (HasFiniteGame F → ENNReal.ofReal (1 - δ) ≤ P {ω | ((regret T fstar (fun t => p t ω) : ℝ≥0∞) : EReal) ≤
        decHull γ F * (T : EReal) + (γ : EReal) * (est : EReal)}) := by
  have ha : ENNReal.ofReal (1 - δ) ≤ P {ω | ((regret T fstar (fun t => p t ω) : ℝ≥0∞) : EReal) ≤
        decSup γ F * (T : EReal) + (γ : EReal) * (est : EReal)} := by
    refine le_trans horacle (measure_mono ?_)
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have key := ereal_sum_bound T γ hγ.le (fun t => expectedGap fstar (p t ω))
      (fun t => sqError (p t ω) (fhat t ω) fstar) (fun _ => decSup γ F) est ?_ hω
    · unfold regret
      rw [Finset.sum_const, Finset.card_range, EReal.nsmul_eq_mul, mul_comm] at key
      exact key
    · intro t ht
      have hsym : sqError (p t ω) (fhat t ω) fstar = sqError (p t ω) fstar (fhat t ω) := by
        unfold sqError
        congr 1
        funext x
        rw [sub_sq_comm]
      have h1 : decObjective γ fstar (fhat t ω) (p t ω) ≤ decGame γ F (fhat t ω) (p t ω) :=
        le_iSup₂ (f := fun f (_ : f ∈ F) => decObjective γ f (fhat t ω) (p t ω)) fstar hfstar
      have h2 : dec γ F (fhat t ω) ≤ decSup γ F :=
        le_iSup₂ (f := fun (g : D → ℝ) (_ : Measurable g) => dec γ F g) (fhat t ω) (hfhat t ht ω)
      have h3 := hE2D t ht ω
      unfold IsE2DChoice at h3
      unfold decObjective at h1
      rw [hsym]
      exact h1.trans (h3.trans h2)
  refine ⟨ha, fun hfin => ?_⟩
  have := dec_hull_eq_dec_sup F hF ⟨fstar, hfstar⟩ hfin γ hγ
  rw [← this]
  exact ha
