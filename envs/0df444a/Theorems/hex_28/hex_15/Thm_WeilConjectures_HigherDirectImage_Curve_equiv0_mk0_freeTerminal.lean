-- Prove2me | Theorems.hex_28.hex_15.Thm_WeilConjectures_HigherDirectImage_Curve_equiv0_mk0_freeTerminal
-- name    : WeilConjectures.HigherDirectImage.Curve.equiv0_mk0_freeTerminal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:15.149035+00:00
-- url     : https://prove2.me/theorems/28150ac1-93f2-57fb-a02c-ad65701ad5e4
-- title:
--   Degree-zero cohomology and maps from the free sheaf
-- statement:
--   For an abelian sheaf $F$ on $X_{\text{ét}}$ and $\alpha:\mathbb Z[X]\to F$, the identification $H^0(X,F)\cong F(X)$ sends the class of $\alpha$ to $\alpha$ applied to the tautological section, i.e. the image of $\alpha$ under $\operatorname{Hom}(\mathbb Z[X],F)\cong F(X)$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_fc.Def_WeilConjectures_Etale_FreeSheafComplement
import Definitions.hex_59.hex_ed.Def_WeilConjectures_Etale_FreeTerminal
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed

open WeilConjectures
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}}

theorem WeilConjectures.HigherDirectImage.Curve.equiv0_mk0_freeTerminal (F : SmallEtaleAbelianSheaf X)
    (α : freeSheaf (smallEtaleSiteTopology X) (termObj X) ⟶ F) :
    Sheaf.H.equiv₀ F (termIsTerminal X)
        (Ext.mk₀ ((freeSheafTerminalIso _ (termIsTerminal X)).inv ≫ α)) =
      homFreeSheafEquiv _ _ F α := by sorry
