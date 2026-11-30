-- Prove2me | Theorems.hex_26.hex_82.Thm_OAI_ShortEgyptian_prime_reciprocals_dyadic
-- name    : OAI.ShortEgyptian.prime_reciprocals_dyadic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T23:38:48.593383+00:00
-- url     : https://prove2.me/theorems/26823cfd-44b4-471d-bfbb-50f75e3164f7
-- title:
--   Dyadic bound $\sum_{p\le 2^{K+1}}1/p\le 4(1+H_K)$ for prime reciprocals
-- statement:
--   For an integer $K\ge0$ let $H_K=\sum_{j=1}^{K}\frac1j$ be the $K$-th harmonic number (so $H_0=0$). Then the sum of the reciprocals of the primes up to $2^{K+1}$ satisfies
--
--   $$
--   \sum_{\substack{p\le 2^{K+1}\\ p\ \text{prime}}}\frac1p\;\le\;4\,(1+H_K).
--   $$
--
--   Since $H_K\le1+\log K$, this is an explicit upper bound of the form $\sum_{p\le x}1/p\le4\log\log x+O(1)$, with all constants explicit. It is the dyadic form from which a bound for $\sum_{p\le T}1/p$ at arbitrary $T$ is derived.
--
--   **Formalization Note** The primes up to $n$ form `Nat.primesLE n`; $H_K$ is Mathlib's `harmonic K` (a rational number, cast to the reals).
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/ShortEgyptian/PrimeReciprocals.lean#L37-L82

import Mathlib
import Definitions.hex_3c.hex_31.Def_ShortEgyptianFractions
import Definitions.hex_b3.hex_24.Def_OAI_NumberTheory_ShortEgyptian_Basic
import Definitions.hex_b1.hex_00.Def_OAI_NumberTheory_ShortEgyptian_FirstDerivative
import Definitions.hex_7a.hex_6d.Def_OAI_NumberTheory_ShortEgyptian_ReciprocalDifferences
import Definitions.hex_c6.hex_de.Def_OAI_NumberTheory_ShortEgyptian_IntervalDifferencing
import Definitions.hex_1b.hex_36.Def_OAI_NumberTheory_ShortEgyptian_IteratedDifferencing
import Definitions.hex_e3.hex_5e.Def_OAI_NumberTheory_ShortEgyptian_ParameterBounds
import Definitions.hex_b6.hex_9c.Def_OAI_NumberTheory_ShortEgyptian_FourierDiscrepancy
import Definitions.hex_f4.hex_b3.Def_OAI_NumberTheory_ShortEgyptian_WindowSpectrum
import Definitions.hex_12.hex_12.Def_OAI_NumberTheory_ShortEgyptian_WindowDiscrepancy
import Definitions.hex_f8.hex_ae.Def_OAI_NumberTheory_ShortEgyptian_EmpiricalDiscrepancy

open OAI OAI.ShortEgyptian
open scoped BigOperators
open Finset

theorem OAI.ShortEgyptian.prime_reciprocals_dyadic (K : ℕ) :
    ∑ p ∈ Nat.primesLE (2 ^ (K + 1)), (1 : ℝ) / p ≤ 4 * (1 + (harmonic K : ℝ)) := by sorry
