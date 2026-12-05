-- Prove2me | Theorems.hex_09.hex_18.Thm_WeilConjectures_Etale_isIso_psi_tc
-- name    : WeilConjectures.Etale.isIso_psi_tc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:48.259022+00:00
-- url     : https://prove2.me/theorems/09184d50-c3b2-54d6-a50c-a98e7623a899
-- title:
--   Strict henselizations of a strict henselization
-- statement:
--   Let $V$ be affine, $v$ a geometric point of $V$, $g:\operatorname{Spec}\mathcal O^{sh}_{V,v}\to V$ the canonical map and $s'$ a geometric point of $\operatorname{Spec}\mathcal O^{sh}_{V,v}$. The induced map $\operatorname{Spec}\mathcal O^{sh}_{s'}\to\operatorname{Spec}\mathcal O^{sh}_{V,g(s')}$ is an isomorphism.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 33.2 (tag 03PS), the strict henselization as a colimit over étale neighbourhoods, p. 45. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 153.11 (tag 08HQ), p. 416. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk ProLim
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u

theorem WeilConjectures.Etale.isIso_psi_tc {V : Scheme.{u}} [IsAffine V] {Ω₀ : Type u} [Field Ω₀]
    [IsSepClosed Ω₀] (v : Spec (.of Ω₀) ⟶ V) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s' : Spec (.of Ω) ⟶ Spec (OSh v)) : IsIso (psi (tc v) s') := by sorry
