-- Prove2me | Theorems.hex_15.hex_c6.Thm_WeilConjectures_Etale_subsingleton_smallEtaleCohomology_of_H1
-- name    : WeilConjectures.Etale.subsingleton_smallEtaleCohomology_of_H1
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:55:52.957417+00:00
-- url     : https://prove2.me/theorems/15c66aa7-ff20-5818-98e9-587a787068e6
-- title:
--   Vanishing of $H^1$ as Ext gives vanishing of étale $H^1$
-- statement:
--   If $\operatorname{Ext}^1(\mathbb Z_X,M_X)$ (Lean `H1`) has at most one element, then $H^1(X_{\mathrm{et}},M)$ (Lean `SmallEtaleCohomology`) has at most one element.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 7.1 (tag 03F3), p. 7. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_84.Def_WeilConjectures_P1Proper_Torsor0A5G

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale

theorem WeilConjectures.Etale.subsingleton_smallEtaleCohomology_of_H1 (X : Scheme.{0}) (M : Ab.{1})
    (h : Subsingleton (WeilConjectures.P1Proper.Torsor0A5G.H1 X M)) :
    Subsingleton (SmallEtaleCohomology X (WeilConjectures.Etale.const X M) 1) := by sorry
