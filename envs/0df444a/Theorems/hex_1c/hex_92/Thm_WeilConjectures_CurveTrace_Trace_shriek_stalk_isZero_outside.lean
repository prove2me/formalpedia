-- Prove2me | Theorems.hex_1c.hex_92.Thm_WeilConjectures_CurveTrace_Trace_shriek_stalk_isZero_outside
-- name    : WeilConjectures.CurveTrace.Trace.shriek_stalk_isZero_outside
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:12.488044+00:00
-- url     : https://prove2.me/theorems/1c92f1c6-fce4-548d-bd7b-333b1d1469bf
-- title:
--   Stalks of an extension by zero vanish off the open
-- statement:
--   Let $i:V\to Y$ be an open immersion (universe $0$) and $s$ a geometric point of $Y$ with separably closed field not in the image of $i$. For every abelian sheaf $G$ on $V_{ét}$, the stalk of $i_!G$ at $s$ is zero.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $(j_!F)_{\bar x}=\bigoplus_{j(\bar u)=\bar x}F_{\bar u}$, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale CategoryTheory.Abelian
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) {V Y W : Scheme.{0}} (i : V ⟶ Y) [IsOpenImmersion i] (π : V ⟶ W)

theorem WeilConjectures.CurveTrace.Trace.shriek_stalk_isZero_outside {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)
    (hs : ∀ v, i v ≠ s default) (G : SmallEtaleAbelianSheaf V) :
    IsZero ((sf (Scheme.pointSmallEtale s)).obj ((shriek i).obj G)) := by sorry
