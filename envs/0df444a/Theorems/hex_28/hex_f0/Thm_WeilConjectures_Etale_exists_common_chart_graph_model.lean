-- Prove2me | Theorems.hex_28.hex_f0.Thm_WeilConjectures_Etale_exists_common_chart_graph_model
-- name    : WeilConjectures.Etale.exists_common_chart_graph_model
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:33.747451+00:00
-- url     : https://prove2.me/theorems/28f05035-9915-53f4-b0a8-ee60f1c70ca4
-- title:
--   Two line charts have a common graph model
-- statement:
--   Let $K$ be algebraically closed, $X$ Noetherian, $u,v:X\to\mathbb A^1_K$ flat quasi-finite charts of finite presentation over $x:X\to\operatorname{Spec}K$, and $c$ a locally projective model of $x$. There are a scheme $\Gamma$, an open immersion $j_\Gamma:X\to\Gamma$ of dense image, finite $p_u,p_v:\Gamma\to\mathbb P^1_K$ and a proper $b:\Gamma\to c.P$ with $p_uj_\Gamma=\iota u$, $p_vj_\Gamma=\iota v$, the square $b\,j_\Gamma=c.j$ over $1_X$ cartesian, $\pi p_u=\pi p_v=c.p\,b$, and $c.p\,b$ locally projective over $K$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.6.3 (tag 01R8), p. 10; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.45.16 (tag 0B3I, a finite morphism is projective), p. 108; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.7, p. 310. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.exists_common_chart_graph_model {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u v : X ⟶ Spec (.of (Polynomial K))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    {x : X ⟶ Spec (.of K)} (hu : u ≫ (P1.ιU K ≫ P1.π K) = x) (hv : v ≫ (P1.ιU K ≫ P1.π K) = x)
    (c : Model x) (hc : LocallyProjective K c.p) :
    ∃ (Γ : Scheme.{0}) (jΓ : X ⟶ Γ) (pu pv : Γ ⟶ P1 K) (b : Γ ⟶ c.P)
      (_ : IsOpenImmersion jΓ) (_ : IsFinite pu) (_ : IsFinite pv) (_ : IsProper b),
      jΓ ≫ pu = u ≫ P1.ιU K ∧ jΓ ≫ pv = v ≫ P1.ιU K ∧ IsPullback (𝟙 X) jΓ c.j b ∧ DenseRange jΓ ∧
        pu ≫ P1.π K = b ≫ c.p ∧ pv ≫ P1.π K = b ≫ c.p ∧ LocallyProjective K (b ≫ c.p) := by sorry
