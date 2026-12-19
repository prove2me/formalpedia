-- Prove2me | Theorems.hex_20.hex_b0.Thm_Gaps246_prime_grid_limit_50
-- name    : Gaps246.prime_grid_limit_50
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:08:24.436966+00:00
-- url     : https://prove2.me/theorems/20b03e9f-c450-5ccf-9acd-5ed0ebd607ef
-- title:
--   Reciprocal totient grid limit on the shrunken slices
-- statement:
--   The grid sum with two independent entries at the prime coordinate, normalized by $(\varphi(W)\log R/W)^{51}$, tends to the sum of the squared slice integrals $J_{m,\varepsilon}$.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Gap246/Sieve/S2. Direct normalized pair and rectangular grid formulation. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_51.hex_d9.Def_PG246_PrimeGrid
import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open PG246Weights
open Filter
open scoped Topology PrimeGaps

theorem Gaps246.prime_grid_limit_50
    (ε θ : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (ht : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hh : θ < 1 / 2) (hr : 1 + ε < 1 / θ)
    (F : EuclideanSpace ℝ (Fin 50) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) F)
    (hs : Function.support F ⊆ enlargedSimplex 50 ε)
    (δ : ℝ) (hd : δ ∈ Set.Ioo (0 : ℝ) (θ / 2))
    : Tendsto (fun N : ℕ => gridPrime 50 N δ θ ε F / gridScale N δ θ ^ 51)
        atTop (𝓝 (∑ m, jEps 50 ε m F)) := by sorry
