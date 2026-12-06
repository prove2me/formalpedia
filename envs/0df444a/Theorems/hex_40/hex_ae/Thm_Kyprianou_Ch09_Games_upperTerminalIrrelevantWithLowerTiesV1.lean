-- Prove2me | Theorems.hex_40.hex_ae.Thm_Kyprianou_Ch09_Games_upperTerminalIrrelevantWithLowerTiesV1
-- name    : Kyprianou.Ch09.Games.upperTerminalIrrelevantWithLowerTiesV1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-05T19:15:10.884293+00:00
-- url     : https://prove2.me/theorems/40aeb59d-e096-53c9-9d76-79bdd150e462
-- title:
--   The upper terminal slot is unused when ties pay the lower reward
-- statement:
--   When both stops are infinite the lower terminal reward applies. The strict upper-winning branch always occurs at a finite minimizing stop.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore

open Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- The upper terminal slot cannot affect a lower-tie game payoff:
a strictly earlier minimizing stop cannot itself be infinite. -/

theorem Kyprianou.Ch09.Games.upperTerminalIrrelevantWithLowerTiesV1 {Ω : Type}
    (X : ℝ≥0 → Ω → ℝ) (G H : ℝ → ℝ) (q x : ℝ)
    (terminalG upper₁ upper₂ : Ω → ℝ) (τ σ : Ω → WithTop ℝ≥0) (w : Ω) :
    gameGain X G H q x terminalG upper₁ τ σ w =
    gameGain X G H q x terminalG upper₂ τ σ w := by sorry
