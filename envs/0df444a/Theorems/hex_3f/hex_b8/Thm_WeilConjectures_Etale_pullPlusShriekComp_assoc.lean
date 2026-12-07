-- Prove2me | Theorems.hex_3f.hex_b8.Thm_WeilConjectures_Etale_pullPlusShriekComp_assoc
-- name    : WeilConjectures.Etale.pullPlusShriekComp_assoc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:53:18.896764+00:00
-- url     : https://prove2.me/theorems/3fb86ec6-ed05-5280-859b-8c052ff283a2
-- title:
--   Associativity of the composition isomorphisms of extensions by zero on $D^+$
-- statement:
--   For composable open immersions $a$, $b$, $c$ and $K\in D^+$, $(a(bc))_!^+\cong(bc)_!^+a_!^+$ followed by $(bc)_!^+\cong c_!^+b_!^+$ equals, up to transport along associativity, $((ab)c)_!^+\cong c_!^+(ab)_!^+$ followed by $(ab)_!^+\cong b_!^+a_!^+$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8, pp. 216–217; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 3.3.2, p. 195, and 3.3.3, p. 199 (pseudofunctors and their cocycle conditions); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5) and axiom (3.6.5.1), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2e.hex_79.Def_WeilConjectures_Etale_PullPlusShriekCompAssocDefs

attribute [local instance] WeilConjectures.Etale.sq1fShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp

theorem WeilConjectures.Etale.pullPlusShriekComp_assoc {U V W Z : Scheme.{0}} (a : U ⟶ V) (b : V ⟶ W) (c : W ⟶ Z)
    [IsOpenImmersion a] [IsOpenImmersion b] [IsOpenImmersion c]
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    (pPSC a (b ≫ c)).hom.app K ≫ (pPSC b c).hom.app ((pullPlus (shriek a)).obj K) =
      eqToHom (by rw [pullPlus_shriek_congr (Category.assoc a b c).symm]) ≫ (pPSC (a ≫ b) c).hom.app K ≫
        (pullPlus (shriek c)).map ((pPSC a b).hom.app K) := by sorry
