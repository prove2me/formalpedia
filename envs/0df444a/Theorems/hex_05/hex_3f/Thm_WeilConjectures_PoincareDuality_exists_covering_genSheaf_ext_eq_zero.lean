-- Prove2me | Theorems.hex_05.hex_3f.Thm_WeilConjectures_PoincareDuality_exists_covering_genSheaf_ext_eq_zero
-- name    : WeilConjectures.PoincareDuality.exists_covering_genSheaf_ext_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:55:14.581273+00:00
-- url     : https://prove2.me/theorems/053f9ece-249c-50ff-b639-675ade7ea2e7
-- title:
--   Higher Ext classes from a generator sheaf die locally
-- statement:
--   For $N\neq0$, $G$ on which multiplication by $N$ is an epimorphism, and $x\in\mathrm{Ext}^{q+1}((\mathbb Z/N)_T,G)$, there is a covering sieve of $T$ on whose members $x$ restricts to zero.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} (N : ℕ)

theorem WeilConjectures.PoincareDuality.exists_covering_genSheaf_ext_eq_zero (hN : N ≠ 0) (G : SmallEtaleAbelianSheaf X)
    (hdiv : Epi (N • 𝟙 G)) (q : ℕ) {T : X.Etale} (x : Ext (genSheaf T N) G (q + 1)) :
    ∃ R ∈ smallEtaleSiteTopology X T, ∀ {T' : X.Etale} (a : T' ⟶ T), R a →
      (Ext.mk₀ (genHomOf N a)).comp x (zero_add _) = 0 := by sorry
