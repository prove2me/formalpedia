-- Prove2me | Theorems.hex_0a.hex_89.Thm_Kyprianou_Ch08_StageB_akpWeakDrawdownClocks_inf_eq_reflectedSupExit
-- name    : Kyprianou.Ch08.StageB.akpWeakDrawdownClocks_inf_eq_reflectedSupExit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T10:49:24.312545+00:00
-- url     : https://prove2.me/theorems/0a891f45-22a9-5a5a-8f2b-98a818c5d0a2
-- title:
--   Strict drawdown exit via weak AKP exit clocks
-- statement:
--   The strict Chapter 8 drawdown exit clock equals the infimum of the weak Avram–Kyprianou–Pistorius exit clocks at any sequence of strictly larger barriers that approaches the original barrier from above.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes with Applications (2006), Chapter 8, Theorem 8.10(i) (supporting lemma).

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_e7.hex_2c.Def_Avram2004_Exit_reflected

open Set
open scoped NNReal

open Kyprianou.Ch08

/-- The Chapter 8 strict drawdown clock is the infimum of AKP's weak clocks
    over any countable set of thresholds strictly above the barrier and cofinal
    at it from the right. In particular the thresholds need not be monotone. -/

theorem Kyprianou.Ch08.StageB.akpWeakDrawdownClocks_inf_eq_reflectedSupExit {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (x a : ℝ)
    (hx : 0 ≤ x) (hxa : x ≤ a) (hzero : X 0 ω = 0)
    (hbounded : ∀ t : ℝ≥0, BddAbove {y : ℝ | ∃ u : ℝ≥0, u ≤ t ∧ y = X u ω})
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n)
    (hnear : ∀ b : ℝ, 0 < b → ∃ n, e n < b) :
    (⨅ n : ℕ, Avram2004.Exit.tau x 0 X (a + e n) ω) = reflectedSupExit X x a ω := by sorry
