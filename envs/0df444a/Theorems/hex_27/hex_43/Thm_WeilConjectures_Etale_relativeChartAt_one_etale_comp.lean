-- Prove2me | Theorems.hex_27.hex_43.Thm_WeilConjectures_Etale_relativeChartAt_one_etale_comp
-- name    : WeilConjectures.Etale.relativeChartAt_one_etale_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T07:42:06.098541+00:00
-- url     : https://prove2.me/theorems/27432dca-034f-5b0c-9503-a88ba8478e30
-- title:
--   The square (2.9.3) in isomorphism form, for a line over an étale base change
-- statement:
--   Let $K$ be algebraically closed, $\ell$ invertible, $\psi:E\to B$ étale ($v=\operatorname{Spec}\psi$ with finite model $m_v$, $v'=\mathbb A^1v$ with finite model $m'$), models $C_E$, $C_B$ of the projections related by cartesian squares, a model of $\mathbb A^1_B\to\operatorname{Spec}E$ and a chart $c_h:U\to\mathbb A^1_B$. At each level $\nu$, there is an isomorphism $\alpha$ such that the chart trace of $U\to\mathbb A^1_E$ over $E$ equals $\alpha$ followed by $R^0(m_v)_!$ of the chart trace over $B$ and the degree-zero trace of $m_v$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.8, p. 358, and 2.9 e), p. 361; Exp. XVII, Theorem 6.2.3 (Var 3), p. 263. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_5e.hex_94.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructibleHeavy
import Definitions.hex_74.hex_89.Def_WeilConjectures_Etale_CohColimEtaleHeavy2
import Definitions.hex_8d.hex_41.Def_WeilConjectures_Etale_DimClosureHeavy
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_56.hex_f5.Def_WeilConjectures_Etale_RelativeChartAtHeavy
import Definitions.hex_82.hex_ec.Def_WeilConjectures_Etale_RfShriekAbsoluteHeavy
import Definitions.hex_5c.hex_50.Def_WeilConjectures_Etale_RfShriekProjHeavy
import Definitions.hex_b9.hex_c0.Def_WeilConjectures_Etale_RfShriekStalkHeavy
import Definitions.hex_93.hex_ab.Def_WeilConjectures_Etale_StalkBaseChangeSecHeavy1
import Definitions.hex_c3.hex_f6.Def_WeilConjectures_Etale_StalkBaseChangeThmHeavy
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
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
import Definitions.hex_eb.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGermHeavy
import Definitions.hex_19.hex_c2.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineConstFieldChangeHeavy
import Definitions.hex_6a.hex_20.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerFibreHeavy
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
import Definitions.hex_c7.hex_6f.Def_WeilConjectures_TraceFormula_GlueFibrationRfHeavy1
import Definitions.hex_e2.hex_01.Def_WeilConjectures_TraceFormula_GlueFibrationRfHeavy2
import Definitions.hex_c6.hex_5f.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanishHeavy1
import Definitions.hex_6d.hex_46.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanishHeavy2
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

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.relativeChartAt_one_etale_comp (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {E B : Type} [CommRing E] [Algebra K E] [Algebra.FiniteType K E]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (ψ : E →ₐ[K] B)
    (v : Spec (.of B) ⟶ Spec (.of E)) (hψ : Spec.map (CommRingCat.ofHom ψ.toRingHom) = v) (hve : Etale v)
    [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    (v' : Spec (.of (MvPolynomial (Fin 1) B)) ⟶ Spec (.of (MvPolynomial (Fin 1) E)))
    (hψ' : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 1) ψ.toRingHom)) = v')
    [Flat v'] [LocallyOfFinitePresentation v'] [LocallyQuasiFinite v']
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin 1) B)))]
    (m' : Model v') [IsFinite m'.p] (hm' : LocallyProjective K m'.p)
    (CE : Model (Spec.map (CommRingCat.ofHom (algebraMap E (MvPolynomial (Fin 1) E)))))
    (hCE : LocallyProjective K CE.p)
    (mv : Model v) [IsFinite mv.p] (hmv : LocallyProjective K mv.p)
    (CB : Model (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin 1) B)))))
    (hCB : LocallyProjective K CB.p)
    {vPC : CB.P ⟶ CE.P} (hJC : IsPullback v' CB.j CE.j vPC) (hPC : IsPullback vPC CB.p CE.p v)
    {f₁ : Spec (.of (MvPolynomial (Fin 1) B)) ⟶ Spec (.of E)}
    (hf₁ : v' ≫ Spec.map (CommRingCat.ofHom (algebraMap E (MvPolynomial (Fin 1) E))) = f₁)
    (hf₁' : Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin 1) B))) ≫ v = f₁)
    (c₁ : Model f₁) (hc₁ : LocallyProjective K c₁.p)
    {U : Scheme.{0}} [TopologicalSpace.NoetherianSpace U]
    (ch : U ⟶ Spec (.of (MvPolynomial (Fin 1) B))) [Flat ch] [LocallyOfFinitePresentation ch]
    [LocallyQuasiFinite ch] (ah : Model ch) [IsFinite ah.p] (hah : LocallyProjective K ah.p)
    {h : U ⟶ Spec (.of B)} (hh : ch ≫ Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin 1) B))) = h)
    (chm : Model h) (hchm : LocallyProjective K chm.p)
    (cE : U ⟶ Spec (.of (MvPolynomial (Fin 1) E))) [Flat cE] [LocallyOfFinitePresentation cE]
    [LocallyQuasiFinite cE] (hcE : ch ≫ v' = cE) (aE : Model cE) [IsFinite aE.p] (haE : LocallyProjective K aE.p)
    {fE : U ⟶ Spec (.of E)} (hfE : cE ≫ Spec.map (CommRingCat.ofHom (algebraMap E (MvPolynomial (Fin 1) E))) = fE)
    (cEm : Model fE) (hcEm : LocallyProjective K cEm.p) (ν : ℕ) :
    ∃ α : (CurveTr.Dsh ℓ U ⋙ higher cEm (2 * 1)).obj ν ⟶
        (RfShriek.higher mv.j mv.p (2 * 0)).obj ((CurveTr.Dsh ℓ U ⋙ higher chm (2 * 1)).obj ν),
      IsIso α ∧
        (relativeChartAt ℓ hℓ E 1 cE aE haE CE hCE hfE cEm hcEm).app ν =
          α ≫ (RfShriek.higher mv.j mv.p (2 * 0)).map
              ((relativeChartAt ℓ hℓ B 1 ch ah hah CB hCB hh chm hchm).app ν) ≫
            ((qfTraceConst mv).app ((CurveTr.Lseq ℓ).obj ν) :
              (RfShriek.higher mv.j mv.p (2 * 0)).obj ((CurveTr.Dsh ℓ (Spec (.of B))).obj ν) ⟶
                (CurveTr.Dsh ℓ (Spec (.of E))).obj ν) := by sorry
