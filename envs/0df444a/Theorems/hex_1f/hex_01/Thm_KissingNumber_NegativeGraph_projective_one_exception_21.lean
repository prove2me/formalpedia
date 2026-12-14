-- Prove2me | Theorems.hex_1f.hex_01.Thm_KissingNumber_NegativeGraph_projective_one_exception_21
-- name    : KissingNumber.NegativeGraph.projective_one_exception_21
-- status  : Proved
-- author  : @studer
-- created : 2026-12-14T19:33:57.934198+00:00
-- url     : https://prove2.me/theorems/1f01a899-2b6a-5900-a2a4-168688ebbcef
-- title:
--   One exceptional pair among 21 unit vectors in dimension five
-- statement:
--   Let $x_0,\ldots,x_{20}$ be unit vectors in $\mathbb R^5$. Fix distinct indices $p,r$. Assume that every other unordered pair has absolute inner product at most $1/2+1/250000$. The exceptional pair then satisfies
--
--   $$
--   |\langle x_p,x_r\rangle|>\frac{5359}{10000}.
--   $$
--
--   The bound applies to a 21-point subset of a hypothetical 41-point kissing configuration when the subset has just one possible robust negative edge.
-- source:
--   Original supporting lemma for the Prove2Me dimension-five kissing number project. https://prove2.me/theorems/d0c2e77c-119b-44ea-8bc9-e0d35d82b7a1

import Definitions.hex_77.hex_0a.Def_KissingNumber
open scoped BigOperators InnerProductSpace

theorem KissingNumber.NegativeGraph.projective_one_exception_21 (x : Fin 21 → Fin 5 → ℝ)
    (hx : ∀ i, (∑ k, x i k * x i k) = 1) (p r : Fin 21) (hpr : p ≠ r)
    (h : ∀ i j, i ≠ j → (i ≠ p ∨ j ≠ r) → (i ≠ r ∨ j ≠ p) →
      |∑ k, x i k * x j k| ≤ 1/2 + 1/250000) :
    5359/10000 < |∑ k, x p k * x r k| := by sorry
