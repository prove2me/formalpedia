-- Prove2me | Theorems.hex_25.hex_ef.Thm_WeilConjectures_HigherDirectImage_Curve_res_mvGmExt
-- name    : WeilConjectures.HigherDirectImage.Curve.res_mvGmExt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:21:30.660797+00:00
-- url     : https://prove2.me/theorems/25eff69f-557a-5014-afc0-5326cddfb723
-- title:
--   Restriction of $\delta_{MV}(t)$ in $H^1(\mathbb G_m)$
-- statement:
--   For a Zariski cover $X=U\cup V$, the Mayer–Vietoris sequence $0\to\mathbb Z[U\cap V]\to\mathbb Z[U]\oplus\mathbb Z[V]\to\mathbb Z[X]\to0$ of free sheaves on $X_{\text{ét}}$ gives a boundary $\delta_{MV}$; for a unit $t$ on $U\cap V$, $\delta_{MV}(t)\in H^1(X,\mathbb G_m)$ (Lean `mvGmExt`, `mvGmClass`). For $g:Y\to X$, the restriction of $\delta_{MV}(t)$ to $Y$, composed with $g^*\mathbb G_{m,X}\to\mathbb G_{m,Y}$, is $\delta_{MV}(g^*t)$ for the cover $g^{-1}U,g^{-1}V$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 50.1 (tag 0A50), Mayer–Vietoris, p. 73. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4c.hex_7f.Def_WeilConjectures_HigherDirectImage_CurveMVRes

open WeilConjectures WeilConjectures.HigherDirectImage
open WeilConjectures.HigherDirectImage.Curve
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{0}} (g : Y ⟶ X)
variable (U V : X.Opens)

theorem WeilConjectures.HigherDirectImage.Curve.res_mvGmExt (hUV : U ⊔ V = ⊤) (t : Γ(mvInter U V, ⊤)ˣ) :
    (res g (Gm X) 1 (mvGmExt U V hUV t)).comp (Ext.mk₀ (flat g (betaGm g))) (add_zero 1) =
      mvGmExt (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) (preimage_sup_eq_top g hUV)
        (Units.map (mvInterMap g U V).appTop.hom.toMonoidHom t) := by sorry
