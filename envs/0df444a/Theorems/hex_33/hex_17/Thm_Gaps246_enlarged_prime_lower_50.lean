-- Prove2me | Theorems.hex_33.hex_17.Thm_Gaps246_enlarged_prime_lower_50
-- name    : Gaps246.enlarged_prime_lower_50
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T05:44:13.231894+00:00
-- url     : https://prove2.me/theorems/33175e4d-9d58-56a3-a05b-23511d80c01c
-- title:
--   Lower bound for the enlarged prime sum in dimension 50
-- statement:
--   Given level of distribution $\theta<1/2$, the normalized prime sum for the enlarged weights is at least $L-O(1/D_0)$ uniformly over permissible residue classes. For any $\tau>0$ one may take $L>(\theta/2-\delta)\sum_m J_{m,\varepsilon}(F)-\tau$.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Gap246/Sieve/Weight and Sieve/Common/S2mEvalAssembly. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus

theorem Gaps246.enlarged_prime_lower_50
    (h : Fin 50 → ℕ) (hm : StrictMono h)
    (ha : Finset.Admissible (Finset.image h Finset.univ))
    (ε θ : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (ht : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hh : θ < 1 / 2) (hr : 1 + ε < 1 / θ)
    (F : EuclideanSpace ℝ (Fin 50) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) F)
    (hs : Function.support F ⊆ enlargedSimplex 50 ε)
    (δ : ℝ) (hd : δ ∈ Set.Ioo (0 : ℝ) (θ / 2))
    (hLD : Nat.HasLevelOfDistribution Set.univ θ 1) (τ : ℝ) (hτ : 0 < τ) :
    ∃ L B T : ℝ, (θ / 2 - δ) * (∑ m, jEps 50 ε m F) - τ < L ∧
    ∀ N : ℕ, T ≤ (N : ℝ) → ∀ v : ZMod (W N),
      (∀ i, ((v.val : ℤ) + h i).gcd (W N) = 1) →
      PG246Weights.scale 50 N δ θ * L - B * PG246Weights.scale 50 N δ θ / D₀ (N : ℝ) ≤
        S₂ h (PG246Weights.lambdaEps 50 N δ θ ε F) N v := by sorry
