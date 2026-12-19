-- Prove2me | Theorems.hex_30.hex_a8.Thm_Gaps246_prime_kernel_error
-- name    : Gaps246.prime_kernel_error
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:40:49.399319+00:00
-- url     : https://prove2.me/theorems/30a899c3-4ad9-5c20-b9d6-85c1591315c7
-- title:
--   Uniform local error in the retained prime moment
-- statement:
--   For every prime parameter $p\ge 2$, the normalized kernel differs from the kernel enforcing coordinate agreement away from the distinguished coordinate by at most $3/(p-1)^2$.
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

theorem Gaps246.prime_kernel_error {k : ℕ} (m : Fin k) (p : ℝ) (hp : 2 ≤ p) (x y : Option (Fin k)) :
    |primeKernel m p x y -
      (if stripM m x = stripM m y then
        if stripM m x = none then 1 / (localPhi p x * localPhi p y) else 1 / (p-1)
       else 0)| ≤ 3 / (p-1)^2 := by sorry
