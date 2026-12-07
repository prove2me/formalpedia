-- Prove2me | Theorems.hex_41.hex_5d.Thm_WeilConjectures_Etale_shriekHigherNatIso_id_zero_app
-- name    : WeilConjectures.Etale.shriekHigherNatIso_id_zero_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T11:32:28.357181+00:00
-- url     : https://prove2.me/theorems/415da37b-05f2-5839-a1fe-a9241e44ccea
-- title:
--   Degree-zero reading of compactly supported direct image along $(\iota,1_Y)$
-- statement:
--   Let $\iota:X\to Y$ be an open immersion and $F$ an abelian étale sheaf on $X$. The identification $R^0(\iota,1_Y)_!F\cong H^0(R(1_Y)_*\iota_!F[0])$ (`shriekHigherNatIso ι (𝟙 Y) 0`) followed by $R^0(1_Y)_*\cong(1_Y)_*\cong\mathrm{id}$ equals $H^0$ of the identification $R(1_Y)_*\cong\mathrm{id}$ (`pushIdPlus`) and of $\iota_!(F[0])\cong(\iota_!F)[0]$, followed by $H^0(\,(-)[0])\cong\mathrm{id}$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$, p. 110, and (3.6.10), p. 115 (the derived functors form $\Delta$-pseudofunctors). Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (the derived functor of an exact functor is computed termwise). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_66.hex_33.Def_WeilConjectures_Etale_ShriekHigherNatIsoIdZeroAppDefs

attribute [local instance] WeilConjectures.Etale.r2czShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)

open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso shriekHigherNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.shriekHigherNatIso_id_zero_app {X Y : Scheme.{0}} (ι : X ⟶ Y) [IsOpenImmersion ι]
    (F : SmallEtaleAbelianSheaf X) :
    (shriekHigherNatIso ι (𝟙 Y) 0).hom.app F ≫
        (higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).hom.app ((shriek ι).obj F) =
      (DerivedCategory.Plus.homologyFunctor _ ((0 : ℕ) : ℤ)).map
          ((pushIdPlus Y).hom.app ((pullPlus (shriek ι)).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≫
            (exactPlusSingleNatIso (shriek ι) 0).hom.app F) ≫
        (sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app ((shriek ι).obj F) := by sorry
