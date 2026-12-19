-- Prove2me | Theorems.hex_3e.hex_15.Thm_Gaps246_prime_kernel_expansion
-- name    : Gaps246.prime_kernel_expansion
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:36:07.218002+00:00
-- url     : https://prove2.me/theorems/3e15034e-cc42-504b-b1de-cd6a1317a21d
-- title:
--   Exact prime-by-prime expansion of the retained arithmetic form
-- statement:
--   For any dimension, cutoff parameters and real profile the prime form equals the sum over profile tuples of products of the local Möbius kernels.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Gap246/Sieve/Weight and Sieve/S2m, with a direct prime-by-prime expansion. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_44.hex_f3.Def_PG246_PrimeKernel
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

theorem Gaps246.prime_kernel_expansion (k N : ℕ) (δ θ ε : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ) :
    primeForm k N δ θ ε F = profileForm k N δ θ ε F primeKernel := by sorry
