-- Prove2me | Theorems.hex_37.hex_c8.Thm_WeilConjectures_Etale_stage_aug_natural
-- name    : WeilConjectures.Etale.stage_aug_natural
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:09:39.568152+00:00
-- url     : https://prove2.me/theorems/37c8d32e-7aa9-5c16-993b-34b24b0d314f
-- title:
--   Naturality of the étale augmentation in the constant coefficient
-- statement:
--   For an étale $j:U\to X$ and a homomorphism of abelian groups $u:A\to L$, the augmentation $j_!A_U\to A_X$ followed by $u$ equals $j_!(u)$ followed by the augmentation $j_!L_U\to L_X$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “Surjectivity of the chart trace at a stage, on stalks over the closed point”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

open WeilConjectures WeilConjectures.CurveTrace WeilConjectures.HigherDirectImage
open WeilConjectures.Etale
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.ShStalk
open WeilConjectures.HigherDirectImage.Curve

theorem WeilConjectures.Etale.stage_aug_natural {U X : Scheme.{0}} (j : U ⟶ X) [Etale j]
    {A L : Ab.{1}} (u : A ⟶ L) :
    etaleAug j A ≫ (Const X).map u =
      (shriek j).map ((Const U).map u) ≫ etaleAug j L := by sorry
