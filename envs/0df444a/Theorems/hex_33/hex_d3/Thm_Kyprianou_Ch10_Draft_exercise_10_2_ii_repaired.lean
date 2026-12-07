-- Prove2me | Theorems.hex_33.hex_d3.Thm_Kyprianou_Ch10_Draft_exercise_10_2_ii_repaired
-- name    : Kyprianou.Ch10.Draft.exercise_10_2_ii_repaired
-- status  : Open
-- author  : @pageman
-- created : 2026-12-06T21:04:58.931731+00:00
-- url     : https://prove2.me/theorems/33d3f9bb-e5b9-5844-b01c-5efe0ee54370
-- title:
--   Exercise 10.2(ii) repaired: potential identity under a non-degeneracy hypothesis
-- statement:
--   Repaired restatement of Exercise 10.2(ii) (Kyprianou, Chapter 10): the potential identity for a spectrally positive Levy process conditioned to stay positive. The original card (Kyprianou.Ch10.Draft.exercise_10_2_ii) is Disproved: with the zero mechanism psi = 0 the scale condition IsZeroScaleFunction is vacuous, so W = 0 is admitted while the potential of the whole state space is infinite. The repair inserts exactly one hypothesis after the slope hypothesis, otherwise verbatim: there exists theta > 0 with 0 < psi(theta). This excludes the zero mechanism, and by the Levy-Khintchine trichotomy it forces psi(theta) > 0 for every theta > 0, so the scale function W is pinned at every theta by Laplace uniqueness. Under the hypotheses — Levy law, killed Laplace exponent with no killing, killing = 0, a nonnegative right slope at zero, and the new non-degeneracy hypothesis — for every x > 0, every Levy conditioning C and every zero scale function W, and every measurable set B, the time-integral of the tilted law of X_t in B equals the scale-function integral over B of (y/x)(W(y) - W(y-x) 1_{y>=x}). The repaired statement holds in the genuine Feller model (x = 1, B = [0,2]: both sides equal 11/3).
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.2(ii); repaired twin of the Disproved card Kyprianou.Ch10.Draft.exercise_10_2_ii (c51e4e16), per the repair design in REPAIR_DESIGN.md (ruling-track 3, step 1).

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning IsZeroScaleFunction)

theorem Kyprianou.Ch10.Draft.exercise_10_2_ii_repaired :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
      Levy.HasLevyLaw X →
      HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
      T.killing = 0 →
      (∃ slope : EReal,
        HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
      (∃ θ : Time, 0 < θ ∧ 0 < Mechanism.psi T θ) →
      (∀ x : Time, 0 < x →
      ∀ (C : Conditioning.CandidateLaw Ω) (W : Time → ℝ),
        IsLevyConditioning X x C →
        IsZeroScaleFunction T W →
        ∀ B : Set ℝ, MeasurableSet B →
          (∫⁻ t in Set.Ici (0 : ℝ),
            C.tilted {ω | X.path (Real.toNNReal t) ω ∈ B} ∂
              (volume : Measure ℝ)) =
          (∫⁻ y in B ∩ Set.Ici (0 : ℝ),
            ENNReal.ofReal ((y / (x : ℝ)) *
              (W (Real.toNNReal y) -
                (if y < (x : ℝ) then 0 else W (Real.toNNReal (y - (x : ℝ)))))) ∂
              (volume : Measure ℝ))) := by
  sorry
