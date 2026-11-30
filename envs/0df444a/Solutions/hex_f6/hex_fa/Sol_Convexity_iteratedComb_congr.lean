-- Prove2me | solution 1 for Convexity.iteratedComb_congr
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:17:11.57334+00:00
-- url     : https://prove2.me/submissions/f6b50291-9c41-410d-8730-63190f7d0cf7

import Definitions.hex_e5.hex_81.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F000


/-
# Lemmas on StdSimplex
-/


variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {M N P : Type*}

open Convexity

open StdSimplex

theorem solution {cw1 cw2 : ℕ → ℕ → StdSimplex R ℕ} {k : ℕ}
    (h : ∀ i ≤ k, cw1 i = cw2 i) :
    iteratedComb cw1 k = iteratedComb cw2 k := by
  induction k with
  | zero => simp [iteratedComb, h]
  | succ k ih => simp [iteratedComb, h, ih (fun i hi => h i (Nat.le_succ_of_le hi))]
