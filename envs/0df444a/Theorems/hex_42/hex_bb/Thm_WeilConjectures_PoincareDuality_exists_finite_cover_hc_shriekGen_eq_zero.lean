-- Prove2me | Theorems.hex_42.hex_bb.Thm_WeilConjectures_PoincareDuality_exists_finite_cover_hc_shriekGen_eq_zero
-- name    : WeilConjectures.PoincareDuality.exists_finite_cover_hc_shriekGen_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:10:43.589867+00:00
-- url     : https://prove2.me/theorems/42bb9d5b-1f70-5733-a36d-437043c4a6cb
-- title:
--   A finite étale cover on which compactly supported cohomology below the top degree dies
-- statement:
--   Let $U=\bar X\setminus Z$ be smooth of dimension $d$ over $K$, with $\bar X$ locally projective, and assume the fundamental lemma (FK II 1.14). For $j:V\to U$ étale with $V$ quasi-compact, there are finitely many affine étale $W_k\to V$ jointly surjective such that $H^q_c(W_k,\Lambda_\nu)\to H^q_c(V,\Lambda_\nu)$ vanishes for $q\neq2d$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, Lemma 1.14 and p. 145. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_de.hex_9c.Def_WeilConjectures_PoincareDuality_RelDuality

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
attribute [local instance] WeilConjectures.PoincareDuality.hasFiniteBiproducts_sheafGen
variable {K : Type} [Field K] [IsAlgClosed K] (g : Xb ⟶ Spec (.of K)) [IsProper g]
include g

theorem WeilConjectures.PoincareDuality.exists_finite_cover_hc_shriekGen_eq_zero (hℓ : (ℓ : K) ≠ 0)
    (hproj : TraceFormula.Additivity.LocallyProjective K g) (d : ℕ)
    [SmoothOfRelativeDimension d (jCompl i ≫ g)] (hfund : FundamentalLemma ℓ d) {V : Scheme.{0}}
    (j : V ⟶ (openCompl i).toScheme) [Etale j] [CompactSpace V] (ν : ℕ) :
    ∃ (n : ℕ) (Wk : Fin n → Scheme.{0}) (hk : ∀ k, Wk k ⟶ V) (_ : ∀ k, Etale (hk k)),
      (∀ k, IsAffine (Wk k)) ∧ ⋃ k, Set.range (hk k) = Set.univ ∧
        ∀ k q, q ≠ 2 * d → hcMap i (shriekGenMap ℓ j (hk k) ν) q = 0 := by sorry
