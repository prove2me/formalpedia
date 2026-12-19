-- Prove2me | Theorems.hex_1a.hex_55.Thm_Gaps246_retained_kernel_error_tendsto_zero
-- name    : Gaps246.retained_kernel_error_tendsto_zero
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:47:20.390339+00:00
-- url     : https://prove2.me/theorems/1a559b27-baf1-5e08-b74c-71af192133b6
-- title:
--   Vanishing normalized prime kernel error in dimension 50
-- statement:
--   After normalization by the 51st power of the grid scale, replacing the arithmetic kernel with the coordinate agreement kernel on the squarefree domain gives an error tending to zero.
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

theorem Gaps246.retained_kernel_error_tendsto_zero
    (ε θ : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (ht : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hh : θ < 1 / 2) (hr : 1 + ε < 1 / θ)
    (F : EuclideanSpace ℝ (Fin 50) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) F)
    (hs : Function.support F ⊆ enlargedSimplex 50 ε)
    (δ : ℝ) (hd : δ ∈ Set.Ioo (0 : ℝ) (θ / 2))
    : let I := fun (m : Fin 50) (p : ℝ) (x y : Option (Fin 50)) =>
        if stripM m x = stripM m y then
          if stripM m x = none then 1 / (localPhi p x * localPhi p y) else 1 / (p-1)
        else 0
      Tendsto (fun N : ℕ =>
        (primeForm 50 N δ θ ε F - profileForm 50 N δ θ ε F I) / gridScale N δ θ ^ 51)
        atTop (𝓝 0) := by sorry
