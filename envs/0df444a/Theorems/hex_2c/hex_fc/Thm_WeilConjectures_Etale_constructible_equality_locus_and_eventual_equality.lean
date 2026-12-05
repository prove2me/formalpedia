-- Prove2me | Theorems.hex_2c.hex_fc.Thm_WeilConjectures_Etale_constructible_equality_locus_and_eventual_equality
-- name    : WeilConjectures.Etale.constructible_equality_locus_and_eventual_equality
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:46.790156+00:00
-- url     : https://prove2.me/theorems/2cfcc7d3-2b04-5e9a-9683-50f0d7d6dff2
-- title:
--   Equality locus of two maps of constructible sheaves, and equality at a stage
-- statement:
--   Let $(D_i)_{i\in I}$ be a cofiltered diagram of schemes with affine transition maps and limit cone $c$ (limit $D=\lim_iD_i$), the $D_i$ quasi-compact and quasi-separated, $i\in I$, $F$, $G$ constructible torsion abelian sheaves on $D_i$, $D_i$ noetherian, and $a,b:F\to G$. If the pullbacks of $a$ and $b$ to $D$ agree, then the set of $x\in D_i$ where $a$ and $b$ induce the same map on stalks at the geometric point $\operatorname{Spec}\kappa(x)^{\mathrm{sep}}$ is constructible, and there is $g:j\to i$ with $(D_j\to D_i)^*a=(D_j\to D_i)^*b$.
-- source:
--   Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemma 4.10 (tag 05F4), p. 6. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 73.10 (tag 09YU), p. 125. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.constructible_equality_locus_and_eventual_equality
    {I : Type} [Category.{0} I] [IsCofilteredOrEmpty I]
    (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j} (h : i ⟶ j), IsAffineHom (D.map h)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (i : I) [TopologicalSpace.NoetherianSpace (D.obj i)]
    {F G : SmallEtaleAbelianSheaf (D.obj i)} (a b : F ⟶ G)
    (hF : IsConstructibleTorsion F) (hG : IsConstructibleTorsion G)
    (heq : (smallEtalePullback (c.π.app i)).map a =
      (smallEtalePullback (c.π.app i)).map b) :
    Topology.IsConstructible
      {x : D.obj i | (sf (Scheme.pointSmallEtale (geomPt (D.obj i) x))).map a =
        (sf (Scheme.pointSmallEtale (geomPt (D.obj i) x))).map b} ∧
    ∃ (j : I) (g : j ⟶ i), (smallEtalePullback (D.map g)).map a =
      (smallEtalePullback (D.map g)).map b := by sorry
