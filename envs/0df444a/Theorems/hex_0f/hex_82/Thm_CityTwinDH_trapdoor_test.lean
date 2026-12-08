-- Prove2me | Theorems.hex_0f.hex_82.Thm_CityTwinDH_trapdoor_test
-- name    : CityTwinDH.trapdoor_test
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:16.704231+00:00
-- url     : https://prove2.me/theorems/0f820dc6-72c5-55ea-80bc-7547f025214c
-- title:
--   The trapdoor test
-- statement:
--   Let $G$ be a group of prime order $p$ and $g\ne1$. For $X_1\in G$ and $r,s\in\mathbb Z_p$ put $X_2=g^s/X_1^r$. (1) For all $X_1,r$ the map $s\mapsto X_2$ is a bijection $\mathbb Z_p\to G$. (2) For all $x_1,r,s$ and $\hat Y,\hat Z_1,\hat Z_2$: if $\hat Z_1=\hat Y^{x_1}$ and $\hat Z_2=\hat Y^{s-rx_1}$ then $\hat Z_1^{\,r}\hat Z_2=\hat Y^{s}$. (3) For every $x_1$ and every function $F$ giving $(\hat Y,\hat Z_1,\hat Z_2)=F(X_1,X_2)$ with $X_1=g^{x_1}$,
--   $$\Pr_{r,s}\Big[[\hat Z_1^{\,r}\hat Z_2=\hat Y^{s}]\ne[\hat Z_1=\hat Y^{x_1}\wedge\hat Z_2=\hat Y^{s-rx_1}]\Big]\le\frac1p.$$
-- source:
--   D. Cash, E. Kiltz, V. Shoup, The Twin Diffie-Hellman Problem and Applications, EUROCRYPT 2008 / J. Cryptology 2009, https://eprint.iacr.org/2008/067, Theorem 2

import Mathlib
import Definitions.hex_45.hex_e5.Def_CityTwinDH

namespace CityTwinDH

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- **Trapdoor test** (Cash–Kiltz–Shoup, Theorem 2). Let `G` have prime order `p` and let
`g ≠ 1`. For `X₁ ∈ G` and `r, s` uniform in `Z_p` put `X₂ = g^s / X₁^r`. Then
(i)–(ii) for all `X₁` and `r`, the map `s ↦ X₂` is a bijection `Z_p → G` (so `X₂` is uniform
and independent of `(X₁, r)`);
(iii, "moreover") if `Ẑ₁ = Ŷ^x₁ ∧ Ẑ₂ = Ŷ^x₂` (with `x₂ = s - r x₁`) then the test
`Ẑ₁^r Ẑ₂ = Ŷ^s` certainly passes;
(iii) for all `x₁` and all `(Ŷ, Ẑ₁, Ẑ₂)` given as a function `F` of `(X₁, X₂)`, the
probability over `(r, s)` that the test disagrees with the twin DH predicate is at most
`1/p`. -/
theorem trapdoor_test (g : G) (hp : (Fintype.card G).Prime) (hg : g ≠ 1) :
    (∀ (X1 : G) (r : Zq G), Function.Bijective (fun s : Zq G => tdX2 g X1 r s)) ∧
    (∀ (x1 r s : Zq G) (Y Z1 Z2 : G),
      twinP x1 (s - r * x1) Y Z1 Z2 = true → tdTest r s Y Z1 Z2 = true) ∧
    (∀ (x1 : Zq G) (F : G → G → G × G × G),
      prob (fun rs : Zq G × Zq G =>
        tdTest rs.1 rs.2
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).1
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).2.1
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).2.2 ≠
          twinP x1 (rs.2 - rs.1 * x1)
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).1
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).2.1
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).2.2) ≤
        1 / (Fintype.card G : ℝ)) := by
  sorry

end CityTwinDH
