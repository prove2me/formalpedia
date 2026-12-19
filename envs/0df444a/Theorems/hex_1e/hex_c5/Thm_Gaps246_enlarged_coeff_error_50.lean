-- Prove2me | Theorems.hex_1e.hex_c5.Thm_Gaps246_enlarged_coeff_error_50
-- name    : Gaps246.enlarged_coeff_error_50
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T05:50:31.036017+00:00
-- url     : https://prove2.me/theorems/1ec5d15b-7ade-5f40-aee9-9f6d9f1540b7
-- title:
--   Negligible coefficient error for the enlarged 50-dimensional sieve
-- statement:
--   For a continuous profile supported on the enlarged simplex, the squared sum of the absolute Selberg coefficients is $O(\mathrm{scale}/D_0)$ whenever $(1+\varepsilon)\theta<1$ and $0<\delta<\theta/2$.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Sieve/CRT, Sieve/S1/CRT and Gap246/Sieve/Weight. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_bb.hex_01.Def_PG246_MassForm
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus

theorem Gaps246.enlarged_coeff_error_50 (ε θ δ : ℝ) (he : 0 ≤ ε) (ht : 0 < θ)
    (hr : 1 + ε < 1 / θ) (hd : δ ∈ Set.Ioo (0 : ℝ) (θ / 2))
    (F : EuclideanSpace ℝ (Fin 50) → ℝ) (hf : Continuous F)
    (hs : Function.support F ⊆ enlargedSimplex 50 ε) :
    ∃ B T : ℝ, ∀ N : ℕ, T ≤ (N : ℝ) →
      PG246Weights.coeffNorm 50 N δ θ ε F ^ 2 ≤
        B * PG246Weights.scale 50 N δ θ / D₀ (N : ℝ) := by sorry
