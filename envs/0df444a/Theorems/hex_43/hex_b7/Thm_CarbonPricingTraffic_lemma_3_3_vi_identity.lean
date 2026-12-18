-- Prove2me | Theorems.hex_43.hex_b7.Thm_CarbonPricingTraffic_lemma_3_3_vi_identity
-- name    : CarbonPricingTraffic.lemma_3_3_vi_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:40:13.283751+00:00
-- url     : https://prove2.me/theorems/43b7d6be-4282-51c7-bd10-963fd3b31b55
-- title:
--   Lemma 3.3 (proof): the VI form equals $(x-x^*)^\top Ay^*+(x^*)^\top B(y-y^*)$
-- statement:
--   Let $A,B\in\mathbb R^{n\times n}$ be the matrices of a Bimatrix instance. In the proof of Lemma 3.3 these define a network with two commodities and $n$ parallel edges each, with linear travel times
--   $$
--   \tau_{1,k}(x,y)=\sum_{l}A_{k,l}\,y_l,\qquad \tau_{2,l}(x,y)=\sum_{k}x_k\,B_{k,l}.
--   $$
--   For all vectors $x,y,x^*,y^*\in\mathbb R^n$, the left-hand side of the variational inequality (VI) at $(x^*,y^*)$ in direction $(x,y)$ satisfies
--   $$
--   \sum_{k}\Bigl(\sum_{l}A_{k,l}y^*_l\Bigr)(x_k-x^*_k)+\sum_{l}\Bigl(\sum_{k}x^*_kB_{k,l}\Bigr)(y_l-y^*_l)=(x-x^*)^{\top}A\,y^*+(x^*)^{\top}B\,(y-y^*).
--   $$
--
--   This identity turns the Wardrop condition into the two separate Nash-equilibrium conditions of the players, which is the core of the reduction from Bimatrix to finding a Wardrop equilibrium.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Lemma 3.3, p. 18 (displayed identity after the rewritten VI)

import Mathlib

namespace CarbonPricingTraffic

/-- **Lemma 3.3, variational-inequality identity** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Lemma 3.3, p. 18). In the network
built from a Bimatrix instance `(A, B)`, with travel times `τ_{1,k}(x,y) = ∑_l A_{k,l} y_l` and
`τ_{2,l}(x,y) = ∑_k x_k B_{k,l}`, the left-hand side of the variational inequality (VI) equals
`(x - x*)ᵀ A y* + (x*)ᵀ B (y - y*)`. -/
theorem lemma_3_3_vi_identity (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (x y xs ys : Fin n → ℝ) :
    (∑ k, (∑ l, A k l * ys l) * (x k - xs k)) + (∑ l, (∑ k, xs k * B k l) * (y l - ys l)) =
      (x - xs) ⬝ᵥ A.mulVec ys + xs ⬝ᵥ B.mulVec (y - ys) := by sorry

end CarbonPricingTraffic
