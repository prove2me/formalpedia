-- Prove2me | Theorems.hex_30.hex_9c.Thm_P06NormPowerExactMultiplications
-- name    : P06NormPowerExactMultiplications
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-16T05:56:54.107793+00:00
-- url     : https://prove2.me/theorems/309cdc26-1d80-5cc0-8658-4bb0408f914f
-- title:
--   Exact shared-DAG multiplication complexity of q^(3·2^k)
-- statement:
--   Let q = a² + ab + b² in the ordinary polynomial ring F₂[a,b], not a Boolean quotient. For every natural number k, the minimum number of binary multiplication gates (with a square counted as one multiplication) in any finite valid shared arithmetic DAG computing q^(3·2^k) is exactly k + 4. Constants, inputs, additions, and scalar multiples are free; the circuit model has no division gate. The theorem includes both a shared-DAG witness and a lower bound for every valid DAG.
-- source:
--   P06-01:20261213T232248Z:01

import Definitions.hex_60.hex_ed.Def_P06NormPowerDAG
open Definitions.Def_P06NormPowerDAG

theorem P06NormPowerExactMultiplications (k : ℕ) :
    (∀ n (gates : ℕ → Gate (Fin 2)) (values : ℕ → Poly) i,
      P06NormPowerDAG n gates values → i < n →
      values i = q ^ (3 * 2 ^ k) →
      k + 4 ≤ multiplicationCount gates n) ∧
    (∃ (n : ℕ) (gates : ℕ → Gate (Fin 2)) (values : ℕ → Poly) (i : ℕ),
      P06NormPowerDAG n gates values ∧ i < n ∧
      values i = q ^ (3 * 2 ^ k) ∧
      multiplicationCount gates n = k + 4) := by sorry
