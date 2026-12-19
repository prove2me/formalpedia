-- Prove2me | Theorems.hex_0b.hex_b4.Thm_Gaps246_short_pair_modulus
-- name    : Gaps246.short_pair_modulus
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:36:55.314097+00:00
-- url     : https://prove2.me/theorems/0bb4617c-73dc-5acd-abaf-e5d08376011e
-- title:
--   Short and full pair moduli fit the distribution exponent
-- statement:
--   Pairing the short and full divisor supports gives a modulus at most $WR^2$, hence at most $N^\theta$ for sufficiently large $N$ when $\delta>0$.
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

theorem Gaps246.short_pair_modulus {k : ℕ} (δ θ ε : ℝ) (hd : 0 < δ) :
    ∃ T : ℝ, ∀ N : ℕ, T ≤ (N:ℝ) → ∀ m : Fin k,
      ∀ d ∈ shortDomain N δ θ ε m, ∀ e ∈ primeDomain N δ θ ε m,
        (pairMod N d e : ℝ) ≤ (N:ℝ)^θ := by sorry
