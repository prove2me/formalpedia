-- Prove2me | Theorems.hex_28.hex_b0.Thm_WeilConjectures_Etale_ProLim_cmp_bijective
-- name    : WeilConjectures.Etale.ProLim.cmp_bijective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:11:06.800162+00:00
-- url     : https://prove2.me/theorems/28b012a2-2dbf-5a14-826f-43ea1fc9eb5f
-- title:
--   Ext on a descended object over a limit is the colimit of Ext on the stages
-- statement:
--   Let $Y$ be a scheme (universe $u$), $E:I\to Y_{ét}$ a cofiltered diagram of étale $Y$-schemes with affine transition maps and quasi-compact quasi-separated members, $c$ a limit cone of the underlying schemes with vertex $X_\infty$, and $p:X_\infty\to Y$ the induced map. For a quasi-compact quasi-separated étale $E_i$-object $V$ whose base change $V_\infty$ to $X_\infty$ is descended, every $q$ and every abelian sheaf $G$ on $Y_{ét}$: every class of $\operatorname{Ext}^q(\mathbb Z[V_\infty],p^{*}G)$ comes from some stage, and a class on a stage mapping to $0$ dies at a later stage.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_46.hex_85.Def_WeilConjectures_Etale_ProLimitCompare

open WeilConjectures
open WeilConjectures.Etale
open ProLim
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
universe u
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
  [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
  (i : I) (V : (E.obj i).left.Etale)
variable [CompactSpace V.left] [QuasiSeparatedSpace V.left]
include hc

theorem WeilConjectures.Etale.ProLim.cmp_bijective (hU : limObj (c := c) i V ∈ descB c) (q : ℕ) :
    ∀ G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1},
      (∀ z, ∃ (l : Over i) (x : Ext (freeSheaf (Scheme.smallEtaleTopology Y) (stageObj i V l)) G q),
        cmp p hp i V q G l x = z) ∧
      (∀ (l : Over i) (x : Ext (freeSheaf (Scheme.smallEtaleTopology Y) (stageObj i V l)) G q),
        cmp p hp i V q G l x = 0 →
          ∃ (l₂ : Over i) (b : l₂ ⟶ l), (zeta i V b).comp x (zero_add q) = 0) := by sorry
