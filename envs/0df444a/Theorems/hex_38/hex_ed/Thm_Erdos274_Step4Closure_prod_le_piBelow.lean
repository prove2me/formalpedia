-- Prove2me | Theorems.hex_38.hex_ed.Thm_Erdos274_Step4Closure_prod_le_piBelow
-- name    : Erdos274.Step4Closure.prod_le_piBelow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:19.963858+00:00
-- url     : https://prove2.me/theorems/38ed9c2c-f079-415b-a868-702884004da9
-- title:
--   Step4 Closure: prod le pi Below
-- statement:
--   `∏_{q ∈ Q} (1 − 1/q)⁻¹ ≤ Π_p·p/(p−1)` for a set of primes `q ≤ p`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Closure.lean#L110-L139
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Closure.lean#L110-L139

module
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Definitions.hex_91.hex_d3.Def_Erdos274_KnownCases_Solvable_Step4Closure
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Closure
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight SevenJoin PrimeOrder
open scoped ENNReal NNReal
universe u v

theorem Erdos274.Step4Closure.prod_le_piBelow {p : ℕ} (hp : p.Prime) {Q : Finset ℕ}
    (hQ : ∀ x ∈ Q, x.Prime ∧ x ≤ p) :
    ∏ x ∈ Q, (1 - (x : ℝ)⁻¹)⁻¹ ≤ (piBelow p : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) := by sorry
