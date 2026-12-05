-- Prove2me | Theorems.hex_39.hex_e7.Thm_WeilConjectures_Etale_relativeChartAt_succ_isIso_of_etale_comp
-- name    : WeilConjectures.Etale.relativeChartAt_succ_isIso_of_etale_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T07:42:02.264043+00:00
-- url     : https://prove2.me/theorems/39e74d27-1526-5c9b-bb88-d0dd0a9a1144
-- title:
--   (Var 3) for composites with charts: the trace of a composite is an isomorphism
-- statement:
--   Let $K$ be algebraically closed, $\ell$ invertible, $g:V\to W$ with an étale chart $V\to\mathbb A^{n}_W$ and $h:U\to V$ with a chart $U\to\mathbb A^1_V$, both over finitely generated $K$-algebras with finite locally projective models. If the chart traces of $g$ and $h$ are isomorphisms at every level, then so is the chart trace of $f=gh$ for the composite chart $U\to\mathbb A^{n+1}$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.8, p. 358, and 2.9 e), p. 361; Exp. XVII, Theorem 6.2.3 (Var 3), p. 263; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Theorem 2.14 and its proof, pp. 363–367. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.relativeChartAt_succ_isIso_of_etale_comp (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (n : ℕ)
    {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (ψ : MvPolynomial (Fin n) A →ₐ[K] B)
    [TopologicalSpace.NoetherianSpace (Spec (.of B))]
    (v : Spec (.of B) ⟶ Spec (.of (MvPolynomial (Fin n) A))) (hψ : Spec.map (CommRingCat.ofHom ψ.toRingHom) = v) (hve : Etale v)
    [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    (v' : Spec (.of (MvPolynomial (Fin 1) B)) ⟶ Spec (.of (MvPolynomial (Fin 1) (MvPolynomial (Fin n) A))))
    (hψ' : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 1) ψ.toRingHom)) = v')
    [Flat v'] [LocallyOfFinitePresentation v'] [LocallyQuasiFinite v']
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin 1) B)))]
    (m' : Model v') [IsFinite m'.p] (hm' : LocallyProjective K m'.p)
    (CE : Model (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin n) A) (MvPolynomial (Fin 1) (MvPolynomial (Fin n) A))))))
    (hCE : LocallyProjective K CE.p)
    (mv : Model v) [IsFinite mv.p] (hmv : LocallyProjective K mv.p)
    (CB : Model (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin 1) B)))))
    (hCB : LocallyProjective K CB.p)
    {vPC : CB.P ⟶ CE.P} (hJC : IsPullback v' CB.j CE.j vPC) (hPC : IsPullback vPC CB.p CE.p v)
    {f₁ : Spec (.of (MvPolynomial (Fin 1) B)) ⟶ Spec (.of (MvPolynomial (Fin n) A))}
    (hf₁ : v' ≫ Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin n) A) (MvPolynomial (Fin 1) (MvPolynomial (Fin n) A)))) = f₁)
    (hf₁' : Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin 1) B))) ≫ v = f₁)
    (c₁ : Model f₁) (hc₁ : LocallyProjective K c₁.p)
    {U : Scheme.{0}} [TopologicalSpace.NoetherianSpace U]
    (ch : U ⟶ Spec (.of (MvPolynomial (Fin 1) B))) [Flat ch] [LocallyOfFinitePresentation ch]
    [LocallyQuasiFinite ch] (ah : Model ch) [IsFinite ah.p] (hah : LocallyProjective K ah.p)
    {h : U ⟶ Spec (.of B)} (hh : ch ≫ Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin 1) B))) = h)
    (chm : Model h) (hchm : LocallyProjective K chm.p)
    (cE : U ⟶ Spec (.of (MvPolynomial (Fin 1) (MvPolynomial (Fin n) A)))) [Flat cE] [LocallyOfFinitePresentation cE]
    [LocallyQuasiFinite cE] (hcE : ch ≫ v' = cE) (aE : Model cE) [IsFinite aE.p] (haE : LocallyProjective K aE.p)
    {fE : U ⟶ Spec (.of (MvPolynomial (Fin n) A))}
    (hfE : cE ≫ Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin n) A) (MvPolynomial (Fin 1) (MvPolynomial (Fin n) A)))) = fE)
    (cEm : Model fE) (hcEm : LocallyProjective K cEm.p)
    {g : Spec (.of B) ⟶ Spec (.of A)}
    (hg : v ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin n) A))) = g) (cg : Model g) (hcg : LocallyProjective K cg.p)
    (uf : U ⟶ Spec (.of (MvPolynomial (Fin (n + 1)) A))) [Flat uf] [LocallyOfFinitePresentation uf]
    [LocallyQuasiFinite uf] (af : Model uf) [IsFinite af.p] (haf : LocallyProjective K af.p)
    (Cf : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (n + 1)) A)))))
    (hCf : LocallyProjective K Cf.p)
    {f : U ⟶ Spec (.of A)}
    (hf : uf ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (n + 1)) A))) = f)
    (cf : Model f) (hcf : LocallyProjective K cf.p)
    (hw : (uf ≫ (relativePolynomialSuccIso A n).inv) ≫ (P1.ιU (MvPolynomial (Fin n) A) ≫ P1.π (MvPolynomial (Fin n) A)) = fE)
    (hcE₁ : cE = (uf ≫ (relativePolynomialSuccIso A n).inv) ≫ Spec.map (CommRingCat.ofHom
      (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv (MvPolynomial (Fin n) A) (Fin 0)).toRingHom)) ≫
        (relativePolynomialSuccIso (MvPolynomial (Fin n) A) 0).hom)
    (hfEf : fE ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin n) A))) = f) (ν : ℕ)
    (hTh : IsIso ((relativeChartAt ℓ hℓ B 1 ch ah hah CB hCB hh chm hchm).app ν))
    (hTg : IsIso ((relativeChartAt ℓ hℓ A n v mv hmv (relativePolynomialModel K A n)
      (relativePolynomialModel_locallyProjective K A n) hg cg hcg).app ν)) :
    IsIso ((relativeChartAt ℓ hℓ A (n + 1) uf af haf Cf hCf hf cf hcf).app ν) := by sorry
