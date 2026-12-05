-- Prove2me | Theorems.hex_44.hex_49.Thm_WeilConjectures_TraceFormula_ModEll_PNCd_subsingleton_H_of_push
-- name    : WeilConjectures.TraceFormula.ModEll.PNCd.subsingleton_H_of_push
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:30.133066+00:00
-- url     : https://prove2.me/theorems/444902be-34d7-55ed-971e-cfefbb1f4dca
-- title:
--   Cohomological vanishing through the Leray spectral sequence
-- statement:
--   Let $f:Y\to X$ be a morphism of schemes and $F$ an abelian étale sheaf on $Y$. Suppose $R^bf_*F=0$ for $b>B$, and $H^a(X,R^bf_*F)=0$ whenever $a+b>D$. Then $H^q(Y,F)=0$ for every $q>D$.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 14.6 (tag 0733), p. 23 (if $R^qf_*F=0$ for $q>0$ then $H^p(C,F)=H^p(D,f_*F)$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances

open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Pretriangulated AlgebraicGeometry Opposite FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {X Y : Scheme.{0}} (f : Y ⟶ X)

theorem WeilConjectures.TraceFormula.ModEll.PNCd.subsingleton_H_of_push (F : SmallEtaleAbelianSheaf Y) (B : ℕ)
    (hz : ∀ b : ℕ, B < b → IsZero ((higherDirectImage f b).obj F)) (D : ℕ)
    (hv : ∀ b a : ℕ, D < a + b → Subsingleton (((higherDirectImage f b).obj F).H a)) (q : ℕ)
    (hq : D < q) : Subsingleton (F.H q) := by sorry
