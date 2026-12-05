-- Prove2me | Theorems.hex_1a.hex_c8.Thm_WeilConjectures_Etale_higher_map_epi_of_epi_bounded
-- name    : WeilConjectures.Etale.higher_map_epi_of_epi_bounded
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:24.011859+00:00
-- url     : https://prove2.me/theorems/1ac80d82-69c4-51a8-a74c-b22a75afbf29
-- title:
--   Right exactness of the top-degree compactly supported direct image on torsion sheaves
-- statement:
--   Let $j:U\to P$ be an open immersion and $p:P\to S$ proper and locally projective over a perfect field $K$, $S$ locally Noetherian, the fibres of $p\circ j$ of dimension $\le d$, and $\ell$ invertible on $S$. If $u:F\to G$ is an epimorphism of abelian étale sheaves on $U$ with $\ell^N F=0$ for some $N$, then $R^{2d}(j,p)_!(u)$ is an epimorphism.
--   $R^n(j,p)_! = R^np_*\circ j_!$ (`RfShriek.higher j p n`) is the $n$-th higher direct image with compact support computed through the factorization $(j,p)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.2.8.1, pp. 224–225; Exp. XVIII, 2.2, p. 355 (right exactness of $R^{2d}f_!$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_10.hex_73.Def_WeilConjectures_Etale_RfShriek

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.higher_map_epi_of_epi_bounded {U P S : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    [IsLocallyNoetherian S] [IsProper p] (K : Type) [Field K] [PerfectField K]
    (hp : WeilConjectures.TraceFormula.Additivity.LocallyProjective K p) (d : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ d)
    (ℓ : ℕ) (hℓ : IsUnit (ℓ : Γ(S, ⊤))) {F G : SmallEtaleAbelianSheaf U} (u : F ⟶ G) [Epi u]
    (N : ℕ) (hN : ℓ ^ N • 𝟙 F = 0) :
    Epi ((RfShriek.higher j p (2 * d)).map u) := by sorry
