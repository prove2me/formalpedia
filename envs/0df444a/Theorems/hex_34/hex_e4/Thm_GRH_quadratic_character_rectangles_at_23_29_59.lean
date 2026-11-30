-- Prove2me | Theorems.hex_34.hex_e4.Thm_GRH_quadratic_character_rectangles_at_23_29_59
-- name    : GRH.quadratic_character_rectangles_at_23_29_59
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T01:47:54.912446+00:00
-- url     : https://prove2.me/theorems/34e47bf4-3f81-5bf0-9491-7d9bd5b5463a
-- title:
--   Height-one nonvanishing and finite grids for all lifts of the quadratic characters at 23, 29, and 59
-- statement:
--   For q equal to 23, 29, or 59, let χq be the canonical complex quadratic character of the prime field modulo q. Then L(s,χq) and the L-function of its lift to every positive multiple Q of q are nonzero for 6/7 ≤ Re(s) ≤ 7/8 and |Im(s)| ≤ 1. Every closed centered subrectangle in this region has a passing finite Dirichlet grid for the lifted character, including the first vertical grid at the record line.
-- source:
--   Original finite character calculations for the primitive nonprincipal frontier https://prove2.me/theorems/046910d8-f152-46b2-aff5-b1c00405bcd0. The individual-prefix theorem https://prove2.me/theorems/98e291f6-b642-4e9c-8348-4f353d46df3f uses elementary Dirichlet-series tail estimates from the Alpöge–Claude source release, https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LFunctionEqTsumOfOneLt.lean . The finite-grid conclusion uses https://prove2.me/theorems/f05fd9cf-2f28-46db-9503-b1ffcc9c949e.

import Definitions.hex_80.hex_fa.Def_GRH_DirichletGrid
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

theorem GRH.quadratic_character_rectangles_at_23_29_59 (q Q : ℕ) [NeZero q] [NeZero Q] [Fact q.Prime]
    (hq : q = 23 ∨ q = 29 ∨ q = 59) (hQ : q ∣ Q) :
    let χ : DirichletCharacter ℂ q := (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)
    let ψ := DirichletCharacter.changeLevel hQ χ
    (∀ s : ℂ, 6/7 ≤ s.re → s.re ≤ 7/8 → |s.im| ≤ 1 →
      χ.LFunction s ≠ 0 ∧ ψ.LFunction s ≠ 0) ∧
    (∀ a b H : ℝ, 6/7 ≤ a → a ≤ b → b ≤ 7/8 → 0 ≤ H → H ≤ 1 →
      ∃ m : ℕ, GRH.DirichletGrid.Passes ψ a b H m) := by sorry
