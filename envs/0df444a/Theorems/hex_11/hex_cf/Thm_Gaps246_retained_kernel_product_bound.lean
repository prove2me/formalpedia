-- Prove2me | Theorems.hex_11.hex_cf.Thm_Gaps246_retained_kernel_product_bound
-- name    : Gaps246.retained_kernel_product_bound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:46:12.243656+00:00
-- url     : https://prove2.me/theorems/11cf30d2-4f84-5ffe-bacc-5c014cc7e432
-- title:
--   Total correlation error for the retained prime kernel
-- statement:
--   For a profile bounded by $M$, replacing all local prime kernels by the coordinate agreement kernels costs at most $2k M^2 S^{k+1}(\prod_{p\in P}(1+3(k+1)^2/(p-1)^2)-1)$ in absolute value, where $S$ is the reciprocal totient mass of the grid axis and $P$ consists of its primes.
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

theorem Gaps246.retained_kernel_product_bound (k N : ℕ) (δ θ ε M : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (hm : 0 ≤ M) (hf : ∀ x, |F x| ≤ M) :
    let P := primeSet N δ θ ε
    let S := ∑ a ∈ gridAxis N δ θ ε, 1 / (a.totient : ℝ)
    let I := fun (m : Fin k) (p : ℝ) (x y : Option (Fin k)) =>
      if stripM m x = stripM m y then
        if stripM m x = none then 1 / (localPhi p x * localPhi p y) else 1 / (p-1)
      else 0
    |primeForm k N δ θ ε F - profileForm k N δ θ ε F I| ≤
      k * (2*M^2 * S^(k+1)) *
        ((∏ p : P, (1 + 3*((k:ℝ)+1)^2/((p.val:ℝ)-1)^2))-1) := by sorry
