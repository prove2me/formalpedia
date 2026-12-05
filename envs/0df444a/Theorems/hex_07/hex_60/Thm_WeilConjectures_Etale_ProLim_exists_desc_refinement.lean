-- Prove2me | Theorems.hex_07.hex_60.Thm_WeilConjectures_Etale_ProLim_exists_desc_refinement
-- name    : WeilConjectures.Etale.ProLim.exists_desc_refinement
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:15.184615+00:00
-- url     : https://prove2.me/theorems/076096ba-013b-52d1-8211-aefc81c0c41d
-- title:
--   Covering sieves over a descended object are refined by finitely many descended morphisms
-- statement:
--   Let $Y$ be a scheme (universe $u$), $E:I\to Y_{ét}$ a cofiltered diagram of étale $Y$-schemes with affine transition maps and quasi-compact quasi-separated members, $c$ a limit cone of the underlying schemes with vertex $X_\infty$, and $p:X_\infty\to Y$ the induced map. For a quasi-compact quasi-separated étale $E_i$-object $V$ and a covering sieve $S$ of $V_\infty$, there are finitely many affine descended objects with descended morphisms $d_\alpha$ to $V$, all in $S$ after base change, whose images cover $V_\infty$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1f.hex_3e.Def_WeilConjectures_Etale_ProEtaleLimitMorphisms

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.ProLim
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c)
variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
variable [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
include hc

theorem WeilConjectures.Etale.ProLim.exists_desc_refinement (i : I) (V : (E.obj i).left.Etale) [CompactSpace V.left]
    [QuasiSeparatedSpace V.left] {S : Sieve (limObj (c := c) i V)}
    (hS : S ∈ Scheme.smallEtaleTopology c.pt (limObj (c := c) i V)) :
    ∃ (ι : Type u) (_ : Finite ι) (k : ι → I) (a : ∀ α, k α ⟶ i)
      (V' : ∀ α, (E.obj (k α)).left.Etale) (_ : ∀ α, IsAffine (V' α).left)
      (d : ∀ α, DescHom (a α) (V' α) V), (∀ α, S.arrows (descLim (c := c) (d α))) ∧
        ∀ x, ∃ α, x ∈ Set.range (descLim (c := c) (d α)).left := by sorry
