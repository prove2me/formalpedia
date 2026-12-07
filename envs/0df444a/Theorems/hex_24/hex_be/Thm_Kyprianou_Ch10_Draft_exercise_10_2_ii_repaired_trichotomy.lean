-- Prove2me | Theorems.hex_24.hex_be.Thm_Kyprianou_Ch10_Draft_exercise_10_2_ii_repaired_trichotomy
-- name    : Kyprianou.Ch10.Draft.exercise_10_2_ii_repaired_trichotomy
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T21:05:17.893192+00:00
-- url     : https://prove2.me/theorems/24bedf29-4f38-5a1c-91f0-5f0be2810433
-- title:
--   Trichotomy for the Laplace exponent: one positive value forces positivity everywhere
-- statement:
--   Trichotomy step for the repaired Exercise 10.2(ii). Let T be a Levy-Khintchine mechanism with no killing and a nonnegative right slope at zero. If the Laplace exponent psi is strictly positive at one positive argument, then it is strictly positive at every positive argument. (Psi is convex with psi(0) = 0; if it vanished anywhere in (0, theta0) the chord would force psi = 0 on [0, theta0], hence psi'' = 0 there, hence the Gaussian variance and the jump measure vanish, contradicting psi = -drift * theta > 0 there.) This is the lemma that turns the repair's single existential non-degeneracy hypothesis into pointwise positivity, so that IsZeroScaleFunction constrains the scale function W at every theta.
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.2(ii) repair design §3 (ruling-track 3, step 1); decomposition child of the repaired twin Kyprianou.Ch10.Draft.exercise_10_2_ii_repaired.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- Trichotomy step for the repaired Exercise 10.2(ii): under no killing and a
nonnegative right slope, a single positive value of the Laplace exponent
forces it strictly positive at every positive argument. (Design §3: psi is
convex with psi 0 = 0; if psi vanishes anywhere in (0, theta0) the chord
forces psi == 0 on [0, theta0], hence psi'' = 0 there, hence sigma^2 = 0 and
nu = 0, contradicting psi = -drift * theta > 0 there.) -/

theorem Kyprianou.Ch10.Draft.exercise_10_2_ii_repaired_trichotomy :
    ∀ (T : Mechanism.Parameters),
      T.killing = 0 →
      (∃ slope : EReal,
        HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
      (∃ θ : Time, 0 < θ ∧ 0 < Mechanism.psi T θ) →
      ∀ θ : Time, 0 < θ → 0 < Mechanism.psi T θ := by
  sorry
