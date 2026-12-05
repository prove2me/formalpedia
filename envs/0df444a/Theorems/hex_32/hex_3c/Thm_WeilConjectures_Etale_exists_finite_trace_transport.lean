-- Prove2me | Theorems.hex_32.hex_3c.Thm_WeilConjectures_Etale_exists_finite_trace_transport
-- name    : WeilConjectures.Etale.exists_finite_trace_transport
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:09:20.218152+00:00
-- url     : https://prove2.me/theorems/323c0808-0d10-576d-ac2f-da1f9e325e43
-- title:
--   Transport of the finite trace along an étale refinement
-- statement:
--   Let $j:W\to P$, $a:V\to Q$ be open immersions, $p:P\to Y$, $r:Q\to Y$ finite with $p\circ j$, $r\circ a$ étale, and $b:V\to U$, $g:U\to W$ étale with $r\circ a=p\circ j\circ g\circ b$; let $A$ be an abelian group. Write $\operatorname{tr}_{j,p}:p_*j_!A\to A$ for the trace of the finite model on constant coefficients. There is $T:r_*a_!A\to p_*j_!g_!A$ with $\operatorname{tr}_{j,p}\circ p_*j_!(\mathrm{aug}_g)\circ T=\operatorname{tr}_{a,r}$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, §8, trace maps for finite flat morphisms, p. 80 (PDF p. 96). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_a4.hex_9e.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceConstZeroReadbackHeavy
import Mathlib

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality.TraceFK WeilConjectures.ProjLine

theorem WeilConjectures.Etale.exists_finite_trace_transport {V U W P Q Y : Scheme.{0}}
    (j : W ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y) [IsFinite p] [Etale (j ≫ p)]
    (a : V ⟶ Q) [IsOpenImmersion a] (r : Q ⟶ Y) [IsFinite r] [Etale (a ≫ r)]
    (b : V ⟶ U) [Etale b] (g : U ⟶ W) [Etale g]
    (h : a ≫ r = (b ≫ g) ≫ (j ≫ p)) (A : Ab.{1}) :
    ∃ T : (smallEtalePushforward r).obj ((shriek a).obj (const V A)) ⟶
        (smallEtalePushforward p).obj ((shriek j).obj ((shriek g).obj (const U A))),
      T ≫ (smallEtalePushforward p).map ((shriek j).map (etaleAug g A)) ≫
        openFiniteConstTrace j p A = openFiniteConstTrace a r A := by sorry
