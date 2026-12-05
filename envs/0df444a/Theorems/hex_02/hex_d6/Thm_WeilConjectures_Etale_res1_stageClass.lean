-- Prove2me | Theorems.hex_02.hex_d6.Thm_WeilConjectures_Etale_res1_stageClass
-- name    : WeilConjectures.Etale.res1_stageClass
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:30:03.217364+00:00
-- url     : https://prove2.me/theorems/02d61ee5-146d-52fb-85ce-13e7e209e12b
-- title:
--   Restriction of a stage class
-- statement:
--   For an étale $Y$-scheme $W$, $\pi:T\to W$ and $x\in\operatorname{Ext}^1(\mathbb Z[W],M_Y)$, the restriction of `stageClass W M x` along $\pi$ equals the class obtained from the pullback of $x$ along $T\to Y$ composed with `stageSec W π` and the identification of constant sheaves.
--
--   Here $H^1(X,M)=\operatorname{Ext}^1(\mathbb Z_X,M_X)$ on the small étale site (Lean `H1`), and `res1` is the restriction map along a morphism.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b9.hex_bb.Def_WeilConjectures_Etale_SubsingletonH1OfIsLimitDefs

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.P1Proper.Torsor0A5G
open WeilConjectures.Etale.CohPb
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u

theorem WeilConjectures.Etale.res1_stageClass {Y : Scheme.{u}} (W : Y.Etale) {T : Scheme.{u}} (π : T ⟶ W.left)
    (M : Ab.{u + 1}) (x : Ext (freeSheaf (smallEtaleSiteTopology Y) W) (const Y M) 1) :
    res1 π M (stageClass W M x) =
      ((Ext.mk₀ ((freeSheafFunctor _).map (stageSec W π))).comp
        (pbExt (π ≫ W.hom) 1 (const Y M) W x) (zero_add 1)).comp
        (Ext.mk₀ (constIso (π ≫ W.hom) M).hom) (add_zero 1) := by sorry
