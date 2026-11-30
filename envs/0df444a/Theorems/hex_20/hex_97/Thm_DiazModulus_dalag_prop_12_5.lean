-- Prove2me | Theorems.hex_20.hex_97.Thm_DiazModulus_dalag_prop_12_5
-- name    : DiazModulus.dalag_prop_12_5
-- status  : Proved
-- author  : @carlok
-- created : 2026-11-29T15:20:23.32845+00:00
-- url     : https://prove2.me/theorems/20979cde-6380-5877-abcf-b083db49c319
-- title:
--   Waldschmidt 2000 (DALAG), Prop. 12.5 (D. Roy): over an infinite field, if θ has maximal rank in a space T of linear maps, then ξ(ker θ) ⊆ Im θ for every ξ ∈ T
-- statement:
--   Let $k$ be an infinite field. Let $U$ be a finite-dimensional $k$-vector space, $V$ a $k$-vector space (not necessarily finite-dimensional) and $T$ a $k$-vector subspace of the space $\operatorname{Hom}_k(U, V)$ of $k$-linear maps $U \to V$. The rank $\operatorname{rk}\varphi$ of $\varphi \in T$ is the dimension of its image $\operatorname{Im}\varphi$. Let $\theta \in T$ have maximal rank in $T$: $\operatorname{rk}\varphi \le \operatorname{rk}\theta$ for every $\varphi \in T$. Then for every $\xi \in T$
--   $$\xi(\ker\theta) \subseteq \operatorname{Im}\theta.$$
-- source:
--   M. Waldschmidt, Diophantine Approximation on Linear Algebraic Groups, Grundlehren der mathematischen Wissenschaften 326, Springer, 2000, Prop. 12.5 (p. 423), Proposition 3 of D. Roy (1990) as DALAG cites it, as printed (k infinite), except that the printed hypothesis that 𝒱 is finite-dimensional is not assumed. Proved from DiazModulus.dalag_prop_12_5_card, whose hypothesis holds because an infinite field has more than rank θ elements. Formal proof: Diaz modulus mission, 29 November 2026 (C. Perassi).

import Definitions.hex_38.hex_06.Def_DiazModulus

open Complex ComplexConjugate

namespace DiazModulus

theorem dalag_prop_12_5 {k U V : Type*} [Field k] [Infinite k] [AddCommGroup U] [Module k U]
    [FiniteDimensional k U] [AddCommGroup V] [Module k V] (T : Submodule k (U →ₗ[k] V))
    (θ : U →ₗ[k] V) (hθ : θ ∈ T)
    (hmax : ∀ φ ∈ T, Module.finrank k (LinearMap.range φ) ≤ Module.finrank k (LinearMap.range θ))
    (ξ : U →ₗ[k] V) (hξ : ξ ∈ T) :
    (LinearMap.ker θ).map ξ ≤ LinearMap.range θ := by
  sorry

end DiazModulus
