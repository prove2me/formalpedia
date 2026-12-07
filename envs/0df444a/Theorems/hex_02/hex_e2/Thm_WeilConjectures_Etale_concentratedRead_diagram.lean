-- Prove2me | Theorems.hex_02.hex_e2.Thm_WeilConjectures_Etale_concentratedRead_diagram
-- name    : WeilConjectures.Etale.concentratedRead_diagram
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T11:31:48.287471+00:00
-- url     : https://prove2.me/theorems/02e24266-6dee-5037-8bb5-121e9fc3fcae
-- title:
--   Concentrated reading in degree zero of $k_!R(i,r)_!$ for a finite $r$
-- statement:
--   Let $i:U\to M$, $k:Y\to Q$ be open immersions, $r:M\to Y$ finite and $G$ a diagram of sheaves on $U$. For each object, $k_!^+R(i,r)_!(G_\nu[0])$ is concentrated in degree $0$, and its reading in degree $0$, followed by $H^0k_!^+\cong k_!H^0$ and $k_!$ of $R^0(i,r)_!\cong r_*i_!$, equals $k_!^+$ of the exact comparisons of $r_*$, followed by $(k_!-)[0]\cong k_!^+(-[0])$ and $k_!$ of $R^0r_*\cong r_*$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.5, p. 215; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 59.55.2 (tag 03QP), p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_f3.hex_af.Def_WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZeroHeavy
import Mathlib
import Definitions.hex_a4.hex_1b.Def_WeilConjectures_Etale_ConcentratedReadDiagramDefs

attribute [local instance] WeilConjectures.Etale.gsqrShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
local notation "Sp" => DerivedCategory.Plus.singleFunctor
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.concentratedRead_diagram {U M Y Q : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (r : M ⟶ Y) [IsFinite r] (k : Y ⟶ Q) [IsOpenImmersion k] {D : Type*} [Category* D]
    (G : D ⥤ SmallEtaleAbelianSheaf U) (ν : D) :
    let E' := (G ⋙ Sp (SmallEtaleAbelianSheaf U) 0) ⋙ lerayShriekAb i r
    let L := E' ⋙ pullPlus (shriek k)
    letI : ∀ ν : D, (L.obj ν).IsLE 0 := fun y => finiteLerayInput_isLE i r k (G.obj y)
    letI : ∀ ν : D, (L.obj ν).IsGE 0 := fun y => finiteLerayInput_isGE i r k (G.obj y)
    let Λ := G.obj ν
    (concentratedDiagramIso L 0).hom.app ν ≫
      (Sp (SmallEtaleAbelianSheaf Q) 0).map ((exactPlusHomologyNatIso (shriek k) 0).hom.app (E'.obj ν) ≫
        (shriek k).map ((shriekHigherNatIso i r (2 * 0)).hom.app Λ)) =
    (pullPlus (shriek k)).map ((derivedPush r).map ((exactPlusSingleNatIso (shriek i) 0).hom.app Λ) ≫
        (rightDerivedExactNatIso (smallEtalePushforward r)).hom.app ((Sp _ 0).obj ((shriek i).obj Λ)) ≫
        (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.app ((shriek i).obj Λ)) ≫
      (exactPlusSingleNatIso (shriek k) 0).hom.app ((smallEtalePushforward r).obj ((shriek i).obj Λ)) ≫
      (Sp _ 0).map ((shriek k).map ((higherDirectImageZeroIso r).inv.app ((shriek i).obj Λ))) := by sorry
