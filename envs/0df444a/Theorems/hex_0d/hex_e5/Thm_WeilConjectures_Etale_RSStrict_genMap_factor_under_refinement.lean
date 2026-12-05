-- Prove2me | Theorems.hex_0d.hex_e5.Thm_WeilConjectures_Etale_RSStrict_genMap_factor_under_refinement
-- name    : WeilConjectures.Etale.RSStrict.genMap_factor_under_refinement
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:05.642662+00:00
-- url     : https://prove2.me/theorems/0de548e2-2c7c-5bef-b40a-b46fd04c8195
-- title:
--   Generator maps factor through refinements
-- statement:
--   For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). Let $J:X\to W$, $j:U\to X$, $j':V\to X$ be étale and $k:V\to U$ with $j\circ k=j'$. There is $f:\Lambda_{J\circ j'}\to\Lambda_{J\circ j}$ with $(\Lambda_{J\circ j}\to\Lambda_J)\circ f=(\Lambda_{J\circ j'}\to\Lambda_J)$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

open WeilConjectures WeilConjectures.Etale WeilConjectures.P1Proper
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality
open WeilConjectures.P1Proper.ElemFib

theorem WeilConjectures.Etale.RSStrict.genMap_factor_under_refinement (ℓ : ℕ) [Fact ℓ.Prime]
    {W X U V : Scheme.{0}} (J : X ⟶ W) [Etale J]
    (j : U ⟶ X) [Etale j] (j' : V ⟶ X) [Etale j']
    (k : V ⟶ U) (hk : k ≫ j = j') (ν : ℕ) :
    ∃ f : shriekGen ℓ (j' ≫ J) ν ⟶ shriekGen ℓ (j ≫ J) ν,
      f ≫ shriekGenMap ℓ J j ν = shriekGenMap ℓ J j' ν := by sorry
