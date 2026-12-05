-- Prove2me | Theorems.hex_30.hex_e2.Thm_WeilConjectures_Etale_RfShriek_subsingleton_H_shriek_of_ell
-- name    : WeilConjectures.Etale.RfShriek.subsingleton_H_shriek_of_ell
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:46.244677+00:00
-- url     : https://prove2.me/theorems/30e2f0d3-d607-5788-8ada-8f1fe5f472ec
-- title:
--   Vanishing for $\ell$-torsion implies vanishing for $\ell^N$-torsion
-- statement:
--   Let $j:U\to P$ be étale (universe $u$). If $H^r(P,j_!G)=0$ for all $r>2d$ and every constructible sheaf $G$ killed by $\ell$, then the same holds for every constructible sheaf killed by $\ell^N$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
universe u
open WeilConjectures.Etale
variable {U P : Scheme.{u}} (j : U ⟶ P) [Etale j]

theorem WeilConjectures.Etale.RfShriek.subsingleton_H_shriek_of_ell (ℓ d : ℕ)
    (h1 : ∀ G : SmallEtaleAbelianSheaf U, IsConstructibleTorsion G → ℓ • 𝟙 G = 0 →
      ∀ r : ℕ, 2 * d < r → Subsingleton (((shriek j).obj G).H r))
    (N : ℕ) : ∀ F : SmallEtaleAbelianSheaf U, IsConstructibleTorsion F → (ℓ ^ N) • 𝟙 F = 0 →
      ∀ r : ℕ, 2 * d < r → Subsingleton (((shriek j).obj F).H r) := by sorry
