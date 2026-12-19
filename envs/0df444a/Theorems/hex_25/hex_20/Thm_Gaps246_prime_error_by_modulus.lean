-- Prove2me | Theorems.hex_25.hex_20.Thm_Gaps246_prime_error_by_modulus
-- name    : Gaps246.prime_error_by_modulus
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:47:22.101759+00:00
-- url     : https://prove2.me/theorems/25201aa1-41de-5b46-a2ed-6f8243ce2111
-- title:
--   Prime pair error grouped by modulus with a single divisor weight
-- statement:
--   Given a nonnegative discrepancy envelope $E(q)$ for the short and full pairs, bound their aggregate error by $k$ times the sum of $\tau_{3k}(q)E(q)$ over the allowed moduli. Here the divisor function counts ordered factorizations into $3k$ factors.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Sieve/S2m/Error/Basic, ArithmeticFunction/Tau and Discrete/FinMulAntidiag. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open PG246Weights
open scoped ArithmeticFunction.zeta

theorem Gaps246.prime_error_by_modulus {k N : ℕ} (hk : 0 < k) (h : Fin k → ℕ) (v : ZMod (W N))
    (δ θ ε : ℝ) (E : ℕ → ℝ) (hn : ∀ q, 0 ≤ E q)
    (hm : ∀ m : Fin k, ∀ d ∈ shortDomain N δ θ ε m, ∀ e ∈ primeDomain N δ θ ε m,
      (pairMod N d e : ℝ) ≤ (N:ℝ)^θ)
    (hb : ∀ m : Fin k, ∀ d ∈ shortDomain N δ θ ε m, ∀ e ∈ primeDomain N δ θ ε m,
      |primeHits h N v m d e - expectedHits N d e| ≤ E (pairMod N d e)) :
    primeError h N v δ θ ε ≤ (k:ℝ) *
      ∑ q ∈ Icc 1 ⌊(N:ℝ)^θ⌋₊, (((ζ ^ (3*k) : ArithmeticFunction ℕ) q):ℝ) * E q := by sorry
