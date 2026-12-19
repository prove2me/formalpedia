-- Prove2me | Theorems.hex_15.hex_26.Thm_Gaps246_partial_coeff_bound
-- name    : Gaps246.partial_coeff_bound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:36:55.332734+00:00
-- url     : https://prove2.me/theorems/152671b7-93fe-553b-a61f-bcc40f4d7a6f
-- title:
--   Uniform Selberg coefficient bound under arbitrary support restriction
-- statement:
--   For a profile bounded by $M$, any partial sum defining a Selberg coefficient is bounded in absolute value by $M$ times the $2k$-th power of the coprime reciprocal totient sum. The enlarged cutoff must be at most $N$.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Gap246/Sieve/S2 and Sieve/Transforms/YmFromY, with a direct bilinear comparison. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open PG246Weights

theorem Gaps246.partial_coeff_bound {k N : ℕ} (δ θ ε M : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (hf : ∀ x, |F x| ≤ M) (hr : ⌊radius N δ θ ^ (1+ε)⌋₊ ≤ N)
    (U : Finset (Fin k → ℕ)) (hu : U ⊆ PG246Weights.domain k N δ θ ε)
    (d : Fin k → ℕ) (hd : d ∈ PG246Weights.domain k N δ θ ε) :
    |partialCoeff N δ θ F U d| ≤ M *
      (∑ n ∈ Icc 1 N with n.Coprime (W N), 1 / (n.totient : ℝ)) ^ (2*k) := by sorry
