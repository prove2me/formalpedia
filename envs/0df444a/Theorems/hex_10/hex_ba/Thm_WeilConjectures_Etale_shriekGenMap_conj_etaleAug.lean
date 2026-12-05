-- Prove2me | Theorems.hex_10.hex_ba.Thm_WeilConjectures_Etale_shriekGenMap_conj_etaleAug
-- name    : WeilConjectures.Etale.shriekGenMap_conj_etaleAug
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:53:02.386884+00:00
-- url     : https://prove2.me/theorems/10bad495-dff1-5727-b917-7b845c692c9f
-- title:
--   The generator map is conjugate to the augmentation
-- statement:
--   Let $g:V_1\to X$ and $h:W\to V_1$ be étale, $\ell$ a prime and $\Lambda=\mathbb Z/\ell^{\nu+1}$. There are isomorphisms $\alpha:(g\circ h)_!(g\circ h)^*\Lambda\cong g_!h_!\Lambda_W$ and $\beta:g_!\Lambda_{V_1}\cong g_!g^*\Lambda$ such that the map $(g\circ h)_!(g\circ h)^*\Lambda\to g_!g^*\Lambda$ induced by $h$ equals $\beta\circ g_!(\mathrm{aug}_h)\circ\alpha$, where $\mathrm{aug}_h:h_!\Lambda_W\to\Lambda_{V_1}$ is the augmentation (counit).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK (etaleAug)

theorem WeilConjectures.Etale.shriekGenMap_conj_etaleAug (ℓ : ℕ) [Fact ℓ.Prime] {X V₁ W : Scheme.{0}}
    (g : V₁ ⟶ X) [AlgebraicGeometry.Etale g] (h : W ⟶ V₁) [AlgebraicGeometry.Etale h] (ν : ℕ) :
    ∃ (α : shriekGen ℓ (h ≫ g) ν ≅
        (shriek g).obj ((shriek h).obj (const W (zmodAb (ℓ ^ (ν + 1))))))
      (β : (shriek g).obj (const V₁ (zmodAb (ℓ ^ (ν + 1)))) ≅ shriekGen ℓ g ν),
      shriekGenMap ℓ g h ν = α.hom ≫ (shriek g).map (etaleAug h (zmodAb (ℓ ^ (ν + 1)))) ≫ β.hom := by sorry
