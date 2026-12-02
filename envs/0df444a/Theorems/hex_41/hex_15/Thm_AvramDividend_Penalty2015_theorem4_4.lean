-- Prove2me | Theorems.hex_41.hex_15.Thm_AvramDividend_Penalty2015_theorem4_4
-- name    : AvramDividend.Penalty2015.theorem4_4
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:15:55.686398+00:00
-- url     : https://prove2.me/theorems/41151cc9-ac0d-5091-aa23-f97b42c548e3
-- title:
--   Theorem 4.4 (Local and global verification)
-- statement:
--   A global stochastic supersolution that agrees on a reserve interval with the expected payoff of an admissible policy stopped below the interval, with optimal continuation value, verifies that policy locally. If it agrees globally with the full policy value, it is the optimal value and the policy is optimal.
--
--   Use the corrected inclusive ruin-clock convention and the prescribed terminal penalty at actual ruin.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Theorem 4.4.

import Definitions.hex_f6.hex_5e.Def_AvramDividend_Penalty2015_ControlledVerification
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

theorem theorem4_4 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
 :
    let v := optimalValue L .through q K w
    (∀ a b : ℝ, 0 ≤ a → a < b →
      ∀ (D : ℝ → ℝ≥0 → Ω → ℝ) (g : ℝ → ℝ),
        IsLocalSupersolution L q K w g (Ici 0) →
        (∀ x ∈ Icc a b, IsPolicy L q K x (D x)) →
        (∀ x ∈ Icc a b, g x = ∫ ω,
          continuationCash L .through q K x w v (D x)
            (entranceTime (controlledSurplus L x (D x)) (Iio a)) ω ∂P) →
        ∀ x ∈ Icc a b, v x = ∫ ω,
          continuationCash L .through q K x w v (D x)
            (entranceTime (controlledSurplus L x (D x)) (Iio a)) ω ∂P) ∧
    ∀ (D : ℝ → ℝ≥0 → Ω → ℝ) (g : ℝ → ℝ),
      IsLocalSupersolution L q K w g (Ici 0) →
      (∀ x ≥ 0, IsPolicy L q K x (D x) ∧
        g x = policyValue L .through q K x w (D x)) →
      g = v ∧ ∀ x ≥ 0, policyValue L .through q K x w (D x) = v x := by
  sorry

end AvramDividend.Penalty2015
