-- Prove2me | Theorems.hex_1e.hex_62.Thm_Gaps246_squarefree_grid_loss
-- name    : Gaps246.squarefree_grid_loss
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:59:06.319589+00:00
-- url     : https://prove2.me/theorems/1e62a39f-4f4c-5b61-b962-0a5db07a020c
-- title:
--   Reciprocal totient mass of tuples with a repeated prime
-- statement:
--   On the grid of integers up to $X$ coprime to the primorial through $q$, the reciprocal totient mass of tuples whose product is not squarefree is at most $2(k+1)^2/q$ times the total mass in dimension $k+1$.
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

theorem Gaps246.squarefree_grid_loss (k X q : ℕ) (hq : 2 ≤ q) :
    let A := (Icc 1 X).filter (fun n => n.Coprime (primorial q))
    let S := ∑ a ∈ A, 1 / (a.totient : ℝ)
    let G := Fintype.piFinset (fun _ : Fin k => A)
    (∑ r ∈ G, ∑ a ∈ A, if Squarefree (a * ∏ i, r i) then (0:ℝ)
      else 1 / ((a.totient:ℝ) * ∏ i, ((r i).totient:ℝ))) ≤
      S^(k+1) * ((k:ℝ)+1)^2 * (2 / (q:ℝ)) := by sorry
