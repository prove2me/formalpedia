-- Prove2me | Theorems.hex_44.hex_34.Thm_Kyprianou_Ch09_Games_sourceHighPutGameV1
-- name    : Kyprianou.Ch09.Games.sourceHighPutGameV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T21:22:48.58038+00:00
-- url     : https://prove2.me/theorems/44344f11-8540-52f5-8949-cb6a21ffd45f
-- title:
--   High-penalty perpetual put game with terminal zero
-- statement:
--   At or above the critical penalty the game equals the ordinary put. The holder uses the ordinary McKean barrier; the writer never cancels.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.14; Baurdoux and Kyprianou (2008), §10.

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame
import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean

open MeasureTheory Filter Set
open Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- The exact high-penalty branch of 9.14 with the original terminal-zero
contract. No assertion about the inconsistent original low branch is needed. -/

theorem Kyprianou.Ch09.Games.sourceHighPutGameV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X S : ℝ≥0 → Ω → ℝ) (ψ W : ℝ → ℝ) (d : ℝ) (Jm : Measure ℝ) (K δ : ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S Jm)
    (hMean : Integrable (S 1) P)
    (hDrift : 0 < (∫ w, S 1 w ∂P) ∧ (∫ w, S 1 w ∂P) < d)
    (hψ : 0 < ψ 1) (hK : 0 < K) (hδ : 0 < δ) (hW : IsScale ψ 0 W) :
    let p := d - ∫ w, S 1 w ∂P
    let z := gameLowerBarrier K p (ψ 1)
    let critical := gameCriticalPenalty K p (ψ 1) W
    0 ≤ critical ∧ (critical ≤ δ →
      ∀ x : ℝ,
        penalisedPutGame P F X K δ x = putGameCandidate K (ψ 1) z x W ∧
        PutGameSaddle P F X K δ x
          (fun w => firstStrictBelow (fun t ξ => x + X t ξ) z w) (fun _ => ⊤)) := by sorry
