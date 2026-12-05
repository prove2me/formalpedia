-- Prove2me | Theorems.hex_41.hex_3e.Thm_WeilConjectures_TraceFormula_Proj_exists_limNbhd
-- name    : WeilConjectures.TraceFormula.Proj.exists_limNbhd
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:26:58.194368+00:00
-- url     : https://prove2.me/theorems/413ef20b-610d-58bd-bc58-7f7b69497120
-- title:
--   Étale neighbourhoods of a limit come from a stage
-- statement:
--   In a cofiltered limit of affine schemes étale over $Y$, every étale neighbourhood of a geometric point of the limit is refined by the base change of an affine étale neighbourhood at some stage.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8c.hex_d5.Def_WeilConjectures_TraceFormula_ProjOShLimit

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ProLim
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I] {E : I ⥤ Y.Etale}
  [∀ i, IsAffine (E.obj i).left] {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ c.pt)
include hc

theorem WeilConjectures.TraceFormula.Proj.exists_limNbhd (N : Nbhd s') :
    ∃ (l : I) (W : (E.obj l).left.Etale) (_ : IsAffine W.left)
      (lz : Spec (.of Ω) ⟶ (limObj (c := c) l W).left)
      (hlz : lz ≫ (limObj (c := c) l W).hom = s'),
      Nonempty (mkN (limObj (c := c) l W) lz hlz ⟶ N) := by sorry
