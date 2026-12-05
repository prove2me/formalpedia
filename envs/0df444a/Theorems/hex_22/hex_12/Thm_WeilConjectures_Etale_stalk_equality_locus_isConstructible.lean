-- Prove2me | Theorems.hex_22.hex_12.Thm_WeilConjectures_Etale_stalk_equality_locus_isConstructible
-- name    : WeilConjectures.Etale.stalk_equality_locus_isConstructible
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:03.96238+00:00
-- url     : https://prove2.me/theorems/2212104f-40fc-586e-9980-370345057c51
-- title:
--   The locus where two maps of constructible sheaves agree on stalks is constructible
-- statement:
--   Let $S$ be a scheme with noetherian underlying space and $a,b:F\to G$ morphisms between constructible torsion abelian sheaves on $S_{\mathrm{et}}$. The set of points $x\in S$ such that $a$ and $b$ induce the same map on stalks at the geometric point $\operatorname{Spec}\kappa(x)^{\mathrm{sep}}$ is constructible.
-- source:
--   Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemma 4.10 (tag 05F4), p. 6. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Section 71 (Constructible sheaves), p. 116–120. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open Topology TopologicalSpace

theorem WeilConjectures.Etale.stalk_equality_locus_isConstructible
    {S : Scheme.{0}} [TopologicalSpace.NoetherianSpace S]
    {F G : SmallEtaleAbelianSheaf S} (a b : F ⟶ G)
    (hF : IsConstructibleTorsion F) (hG : IsConstructibleTorsion G) :
    Topology.IsConstructible
      {x : S | (sf (Scheme.pointSmallEtale (geomPt S x))).map a =
        (sf (Scheme.pointSmallEtale (geomPt S x))).map b} := by sorry
