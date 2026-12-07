-- Prove2me | Theorems.hex_2a.hex_54.Thm_WeilConjectures_Etale_lerayShriekTopRead_finite_zero_app_of_objIso
-- name    : WeilConjectures.Etale.lerayShriekTopRead_finite_zero_app_of_objIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T07:38:41.221093+00:00
-- url     : https://prove2.me/theorems/2a54bcd8-d5c9-5e23-8010-8018d8d6a0e2
-- title:
--   Reading of the top-degree Leray edge in degrees $(0,0)$ with a finite first step
-- statement:
--   Auxiliary identity for the Leray corner of degrees $(0,0)$ when the first step is $(i,r)$ with $r$ finite and the second a model $(k,q)$ ($q$ proper, locally projective over a perfect field $K$, fibres of dimension $0$, $\ell$ invertible on $S$). For a diagram $G$ on $X$ satisfying the boundedness and torsion hypotheses, an object $x$ and any map $u$ out of $R^0(k,q)_!R^0(i,r)_!G_x$: the top-degree reading isomorphism (`lerayShriekTopReadNatIso k q hq 0`) at $x$, followed by $Rq_*$ of the inverse single-complex identification for $k_!$ and the identification $R^0(i,r)_!\cong H^0$, then $u$, equals the explicit composite of derived-category identifications listed in the statement (`crsFI`, the single-complex and shift identifications, $R^0r_*\cong r_*$) followed by $u$.
--
--   **Formalization Note.** Same assertion as `lerayShriekTopRead_finite_zero_app`; the degree $0+2\cdot0$ on the right-hand side is read as $2\cdot0$ through `eqToHom`, and the source of $u$ is read through the identity isomorphism `rfShriekObjIso`, so that both sides have literally the same types.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.3, 5.1.4 and 5.1.8 (a), pp. 214–219, and Definition 6.1.2, p. 259. J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$, p. 110, and (3.6.10), p. 115 (the derived functors form $\Delta$-pseudofunctors). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_5e.hex_94.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructibleHeavy
import Definitions.hex_74.hex_89.Def_WeilConjectures_Etale_CohColimEtaleHeavy2
import Definitions.hex_3f.hex_b6.Def_WeilConjectures_Etale_CrsF2Heavy
import Definitions.hex_8d.hex_41.Def_WeilConjectures_Etale_DimClosureHeavy
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_82.hex_ec.Def_WeilConjectures_Etale_RfShriekAbsoluteHeavy
import Definitions.hex_5c.hex_50.Def_WeilConjectures_Etale_RfShriekProjHeavy
import Definitions.hex_b9.hex_c0.Def_WeilConjectures_Etale_RfShriekStalkHeavy
import Definitions.hex_93.hex_ab.Def_WeilConjectures_Etale_StalkBaseChangeSecHeavy1
import Definitions.hex_c3.hex_f6.Def_WeilConjectures_Etale_StalkBaseChangeThmHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Definitions.hex_e9.hex_fd.Def_WeilConjectures_HigherDirectImage_CurveAlgHeavy
import Definitions.hex_53.hex_15.Def_WeilConjectures_HigherDirectImage_CurveClosedHeavy4
import Definitions.hex_2e.hex_3f.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy10
import Mathlib
import Definitions.hex_ff.hex_53.Def_WeilConjectures_HigherDirectImage_CurveExtSecHeavy
import Definitions.hex_ad.hex_1d.Def_WeilConjectures_HigherDirectImage_CurveGenusHeavy
import Definitions.hex_57.hex_28.Def_WeilConjectures_HigherDirectImage_CurveH2GenHeavy
import Definitions.hex_ef.hex_21.Def_WeilConjectures_HigherDirectImage_CurveRadIntHeavy
import Definitions.hex_a6.hex_1f.Def_WeilConjectures_HigherDirectImage_SpLiftHeavy
import Definitions.hex_d0.hex_6f.Def_WeilConjectures_HigherDirectImage_SpStalkHeavy2
import Definitions.hex_81.hex_f0.Def_WeilConjectures_PoincareDuality_TraceFKLerayTopReadNatHeavy
import Definitions.hex_04.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeRightDerivedHeavy
import Definitions.hex_c1.hex_34.Def_WeilConjectures_TraceFormula_CorollaryPNHcConstrHeavy
import Definitions.hex_8f.hex_f6.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy1
import Definitions.hex_2b.hex_47.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy2
import Definitions.hex_44.hex_c7.Def_WeilConjectures_TraceFormula_CorollaryPNHcHyperHeavy
import Definitions.hex_17.hex_5d.Def_WeilConjectures_TraceFormula_CorollaryPNHcReduceHeavy2
import Definitions.hex_89.hex_44.Def_WeilConjectures_TraceFormula_CorollaryRqMainHeavy3
import Definitions.hex_f4.hex_d1.Def_WeilConjectures_TraceFormula_FinitenessCdCurveColimHeavy
import Definitions.hex_a6.hex_55.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy1
import Definitions.hex_19.hex_91.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy4
import Definitions.hex_81.hex_cf.Def_WeilConjectures_TraceFormula_FinitenessCdCurveTorsionHeavy
import Definitions.hex_d8.hex_f0.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue2Heavy3
import Definitions.hex_de.hex_24.Def_WeilConjectures_TraceFormula_FinitenessCoverIsomHeavy1
import Definitions.hex_6a.hex_64.Def_WeilConjectures_TraceFormula_FinitenessDevissageMainHeavy1
import Definitions.hex_3a.hex_1d.Def_WeilConjectures_TraceFormula_FinitenessDevissageMainHeavy2
import Definitions.hex_0f.hex_e7.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeffHeavy
import Definitions.hex_fc.hex_e4.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidHeavy2
import Definitions.hex_39.hex_99.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidIsoHeavy1
import Definitions.hex_0e.hex_a9.Def_WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy2
import Definitions.hex_ac.hex_94.Def_WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy4
import Definitions.hex_38.hex_cb.Def_WeilConjectures_TraceFormula_FinitenessFiniteGenericHeavy1
import Definitions.hex_2d.hex_31.Def_WeilConjectures_TraceFormula_FinitenessFiniteGenericHeavy2
import Definitions.hex_d2.hex_c2.Def_WeilConjectures_TraceFormula_FinitenessFiniteIsoHeavy1
import Definitions.hex_d7.hex_d7.Def_WeilConjectures_TraceFormula_FinitenessFiniteNoethHeavy2
import Definitions.hex_1e.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy1
import Definitions.hex_e1.hex_aa.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy2
import Definitions.hex_cb.hex_77.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedResHeavy
import Definitions.hex_cb.hex_fc.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy2
import Definitions.hex_74.hex_05.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy3
import Definitions.hex_f0.hex_39.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy4
import Definitions.hex_b7.hex_06.Def_WeilConjectures_TraceFormula_FinitenessNormalNagataRingHeavy
import Definitions.hex_3c.hex_f3.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy1
import Definitions.hex_6e.hex_fa.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy3
import Definitions.hex_2c.hex_d5.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy4
import Definitions.hex_f4.hex_fb.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy5
import Definitions.hex_2b.hex_8c.Def_WeilConjectures_TraceFormula_FinitenessRadGenChartHeavy
import Definitions.hex_18.hex_43.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy1
import Definitions.hex_a0.hex_8b.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy2
import Definitions.hex_8e.hex_f9.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy3
import Definitions.hex_c0.hex_46.Def_WeilConjectures_TraceFormula_FinitenessRadPushMainHeavy1
import Definitions.hex_9f.hex_40.Def_WeilConjectures_TraceFormula_FinitenessRadPushMainHeavy3
import Definitions.hex_96.hex_65.Def_WeilConjectures_TraceFormula_FinitenessRadicialBCHeavy
import Definitions.hex_79.hex_d4.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrobHeavy2
import Definitions.hex_42.hex_a9.Def_WeilConjectures_TraceFormula_FinitenessSteinGenAssemblyHeavy
import Definitions.hex_71.hex_c4.Def_WeilConjectures_TraceFormula_FinitenessSteinGenShrinkHeavy
import Definitions.hex_65.hex_ba.Def_WeilConjectures_TraceFormula_ProjBCHomologyHeavy
import Definitions.hex_fe.hex_9d.Def_WeilConjectures_TraceFormula_ProjBCQuasiIsoHeavy1
import Definitions.hex_a8.hex_3b.Def_WeilConjectures_TraceFormula_ProjBCQuasiIsoHeavy3
import Definitions.hex_63.hex_ea.Def_WeilConjectures_TraceFormula_ProjDevissageGEHeavy
import Definitions.hex_02.hex_ac.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy4
import Definitions.hex_70.hex_f5.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy6
import Definitions.hex_50.hex_c6.Def_WeilConjectures_TraceFormula_ProjP1BaseChangeHeavy
import Definitions.hex_ff.hex_c3.Def_WeilConjectures_TraceFormula_ProjP1PointsHeavy
import Definitions.hex_3d.hex_d9.Def_WeilConjectures_TraceFormula_ProjPNGoodHeavy3
import Definitions.hex_11.hex_8b.Def_WeilConjectures_TraceFormula_ProjResGlueHeavy
import Definitions.hex_01.hex_7e.Def_WeilConjectures_TraceFormula_ProjTorsionRqHeavy
import Definitions.hex_4f.hex_53.Def_WeilConjectures_Etale_LerayShriekTopReadFiniteZeroAppOfObjIsoDefs
import Definitions.hex_db.hex_42.Def_WeilConjectures_Etale_RfShriekObjIso

attribute [local instance] WeilConjectures.Etale.c13rsShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayShriekTopReadNatIso exactPlusSingleNatIso shriekHigherNatIso derivedShriekHigher)
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.lerayShriekTopRead_finite_zero_app_of_objIso {K : Type} [Field K] [PerfectField K] {X M Y S Q : Scheme.{0}}
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsFinite r] (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [IsLocallyNoetherian S] (hq : LocallyProjective K q) (ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ (0 : ℕ)) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    [∀ x, (((G ⋙ Sp _ 0) ⋙ lerayShriekAb i r).obj x).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x))) = 0) (x : D) {Z : SmallEtaleAbelianSheaf S}
    (u : (derivedShriekHigher k q ((2 * 0 : ℕ) : ℤ)).obj ((RfShriek.higher i r (2 * 0)).obj (G.obj x)) ⟶ Z) :
    (lerayShriekTopReadNatIso k q hq 0 ℓ hd hS ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i r)
        (2 * 0) ht).hom.app x ≫
      (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * ((0 : ℕ) : ℤ))).map
        ((exactPlusSingleNatIso (shriek k) 0).inv.app ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj
          ((lerayShriekAb i r).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)))) ≫
      (derivedShriekHigher k q ((2 * 0 : ℕ) : ℤ)).map ((shriekHigherNatIso i r (2 * 0)).hom.app (G.obj x)) ≫ u =
    (Hp (SmallEtaleAbelianSheaf S) (((2 * 0 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ))).map ((lerayShriekAb k q).map (crsFI i r G x).hom) ≫
      (Hp (SmallEtaleAbelianSheaf S) (((0 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ))).map ((derivedPush q).map
        ((exactPlusSingleNatIso (shriek k) ((0 : ℕ) : ℤ)).hom.app ((G ⋙ (shriek i ⋙ smallEtalePushforward r)).obj x) ≫
          (Sp (SmallEtaleAbelianSheaf Q) ((0 : ℕ) : ℤ)).map ((shriek k).map
            ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).inv.app ((G ⋙ (shriek i ⋙ smallEtalePushforward r)).obj x))))) ≫
      eqToHom (congrArg (fun n => (Hp (SmallEtaleAbelianSheaf S) n).obj _)
        (by simp : ((0 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ) = 2 * ((0 : ℕ) : ℤ))) ≫
      (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * ((0 : ℕ) : ℤ))).map
        ((exactPlusSingleNatIso (shriek k) 0).inv.app ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj
          ((crsF₂ i r G).obj x))) ≫
      (derivedShriekHigher k q ((2 * 0 : ℕ) : ℤ)).map
        ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app
          ((smallEtalePushforward r).obj ((shriek i).obj (G.obj x)))) ≫
      (derivedShriekHigher k q ((2 * 0 : ℕ) : ℤ)).map
        ((higherDirectImageZeroIso r).inv.app ((shriek i).obj (G.obj x))) ≫
      (derivedShriekHigher k q ((2 * 0 : ℕ) : ℤ)).map ((rfShriekObjIso i r (2 * 0) (G.obj x)).inv) ≫
      u := by sorry
