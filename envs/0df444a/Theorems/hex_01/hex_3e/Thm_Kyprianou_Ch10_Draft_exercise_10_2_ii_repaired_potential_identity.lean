-- Prove2me | Theorems.hex_01.hex_3e.Thm_Kyprianou_Ch10_Draft_exercise_10_2_ii_repaired_potential_identity
-- name    : Kyprianou.Ch10.Draft.exercise_10_2_ii_repaired_potential_identity
-- status  : Open
-- author  : @pageman
-- created : 2026-12-06T21:05:08.477187+00:00
-- url     : https://prove2.me/theorems/013e6219-eb58-5c18-9b6c-089c18a7f51e
-- title:
--   Potential identity for the conditioned process under pointwise non-degeneracy
-- statement:
--   Potential-identity step for the repaired Exercise 10.2(ii), under pointwise non-degeneracy of the Laplace exponent (psi(theta) > 0 for every theta > 0, as delivered by the trichotomy child). Under the hypotheses — Levy law, killed Laplace exponent with no killing, killing = 0, a nonnegative right slope at zero, and psi > 0 everywhere — for every x > 0, every Levy conditioning C and every zero scale function W, and every measurable set B, the time-integral of the tilted law of X_t in B equals the scale-function integral over B of (y/x)(W(y) - W(y-x) 1_{y>=x}). With psi > 0 everywhere, IsZeroScaleFunction constrains W at every theta, so Laplace uniqueness pins W to the genuine scale function; subcritical mechanisms are vacuous here since IsLevyConditioning is unsatisfiable when psi'(0+) > 0, and in the critical case the h-transform potential is (y/x) times the killed potential. The repaired statement holds in the genuine Feller model (x = 1, B = [0,2]: both sides equal 11/3).
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.2(ii); decomposition child of the repaired twin Kyprianou.Ch10.Draft.exercise_10_2_ii_repaired.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning IsZeroScaleFunction)

/-- Potential-identity step for the repaired Exercise 10.2(ii), under the
pointwise non-degeneracy delivered by the trichotomy child: with psi > 0 at
every positive argument, IsZeroScaleFunction constrains W at every theta, so
Laplace uniqueness pins W to the genuine scale function, and the conditioned
potential identity holds. (Subcritical mechanisms are vacuous here:
IsLevyConditioning is unsatisfiable when psi'(0+) > 0, by optional stopping
of X_t + psi'(0+) * t; the live content is critical, where the h-transform
potential is (y/x) times the killed potential W(y) - W(y-x) 1_{y>=x}.) -/

theorem Kyprianou.Ch10.Draft.exercise_10_2_ii_repaired_potential_identity :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
      Levy.HasLevyLaw X →
      HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
      T.killing = 0 →
      (∃ slope : EReal,
        HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
      (∀ θ : Time, 0 < θ → 0 < Mechanism.psi T θ) →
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
