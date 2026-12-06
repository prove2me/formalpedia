-- Prove2me | Theorems.hex_01.hex_8a.Thm_Kyprianou_Ch09_McKean_weakLowerHorizonRewardSplit
-- name    : Kyprianou.Ch09.McKean.weakLowerHorizonRewardSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T03:58:00.163282+00:00
-- url     : https://prove2.me/theorems/018a3aad-27b6-5118-980e-15a7f1c23548
-- title:
--   Payoff decomposition at weak lower contact
-- statement:
--   Split the running infimum at the weak passage and identify the remaining payoff from the shifted path.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- At the first weak lower contact, the path infimum through a surviving
extended horizon is the contact value plus the future-path infimum.
The statement uses an arbitrary exact measurable representative of the
finite or infinite future-path infimum. -/

theorem Kyprianou.Ch09.McKean.weakLowerHorizonRewardSplit {A : Type*} [Zero A]
    (J : (ℝ≥0 → ℝ) × WithTop ℝ≥0 → ℝ)
    (hJ : ∀ f : ℝ≥0 → ℝ, f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ T : ℝ≥0, BddBelow {y : ℝ | ∃ t : ℝ≥0, t ≤ T ∧ y = f t}) →
      ∀ R : WithTop ℝ≥0, BddBelow (f '' {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ R}) →
      J (f,R) = sInf (f '' {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ R}))
    (f : ℝ≥0 → ℝ) (b : ℝ)
    (R : WithTop ℝ≥0) (g : ℝ → A)
    (hR : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hF : ∀ T : ℝ≥0, BddBelow {y : ℝ | ∃ t : ℝ≥0, t ≤ T ∧ y = f t})
    (hB : BddBelow (f '' {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ R})) :
    let τ := sInf {u : WithTop ℝ≥0 | ∃ t : ℝ≥0, f t ≤ b ∧ u = (t : WithTop ℝ≥0)}
    let t := τ.untopD (0 : ℝ≥0)
    let I := sInf (f '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ R})
    (I ≤ b ↔ τ < R) →
    (if I ≤ b then g I else 0) = if τ < R then
      g (f t + J ((fun u => f (t+u)-f t),R-(t : WithTop ℝ≥0))) else 0 := by sorry
