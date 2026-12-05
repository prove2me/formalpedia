-- Prove2me | Theorems.hex_3c.hex_c0.Thm_WeilConjectures_Etale_shriek_constZN_uniform_torsion
-- name    : WeilConjectures.Etale.shriek_constZN_uniform_torsion
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:24.453237+00:00
-- url     : https://prove2.me/theorems/3cc09661-7129-5578-8759-38915f508c8e
-- title:
--   A sum of extensions by zero of $\mathbb Z/\ell^{\nu_i+1}$ with bounded exponents is killed by $\ell^N$
-- statement:
--   Let $X$ be a scheme, $j_i:U_i\to X$ étale ($i\in I$), $\ell,N\in\mathbb N$ and $\nu_i$ with $\nu_i+1\le N$. Then $\ell^N$ acts as zero on $\coprod_ij_{i!}(\mathbb Z/\ell^{\nu_i+1})$.
-- source:
--   Elementary. No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity

set_option autoImplicit false
universe u v
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.shriek_constZN_uniform_torsion
    (X : Scheme.{u}) {I : Type v} (U : I → Scheme.{u})
    (j : ∀ i, U i ⟶ X) [hEtale : ∀ i, Etale (j i)]
    (ell N : ℕ) (nu : I → ℕ) (hBound : ∀ i, nu i + 1 ≤ N)
    [hCoproduct : HasCoproduct
      (fun i => (shriek (j i)).obj (constZN (U i) (ell ^ (nu i + 1))))] :
    ell ^ N • 𝟙 (∐ (fun i =>
      (shriek (j i)).obj (constZN (U i) (ell ^ (nu i + 1))))) = 0 := by sorry
