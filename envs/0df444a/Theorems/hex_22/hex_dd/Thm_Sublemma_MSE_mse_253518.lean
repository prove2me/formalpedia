-- Prove2me | Theorems.hex_22.hex_dd.Thm_Sublemma_MSE_mse_253518
-- name    : Sublemma.MSE.mse_253518
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:14.415977+00:00
-- url     : https://prove2.me/theorems/22dd9920-12e0-5035-be12-79959c6653f0
-- title:
--   Four-piece dissection for the unit square
-- statement:
--   # Four-piece dissection for the unit square
--
--   Source: https://math.stackexchange.com/questions/253518
--   Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.
--
--   We give the area-one case of the bound A+3. Each copy of the unit
--   square splits along its diagonal into two congruent triangles. The four
--   quarter-turn copies of the lower triangle tile the diamond
--   |x| + |y| ≤ 1, a square of side √2 rotated by 45 degrees.
--   The placed pieces overlap only on the coordinate axes.
-- source:
--   https://math.stackexchange.com/questions/253518

import Mathlib
import Definitions.hex_1a.hex_01.Def_Sublemma_Rem_mse_253518

set_option autoImplicit false

open Problem

namespace Sublemma.MSE
theorem mse_253518 :
    lower ∪ upper = square ∧ upper = halfTurn '' lower ∧
    (∀ p : Point, p ∈ diamond ↔ ∃ i : Fin 4, p ∈ rotate i '' lower) ∧
    (∀ (p : Point) (i j : Fin 4), p.1 ≠ 0 → p.2 ≠ 0 →
      p ∈ rotate i '' lower → p ∈ rotate j '' lower → i = j) := by sorry
end Sublemma.MSE
