-- Prove2me | Theorems.hex_1f.hex_0a.Thm_WeilConjectures_Etale_RSts_chartTrace_stalk_baseChange_core
-- name    : WeilConjectures.Etale.RSts.chartTrace_stalk_baseChange_core
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T00:35:48.225932+00:00
-- url     : https://prove2.me/theorems/1f0a25fd-f56e-5c2e-81aa-000900098d96
-- title:
--   Core of part (1) of the stalk base change of the chart trace
-- statement:
--   With $K$ algebraically closed, $\ell$ invertible and finitely generated $K$-algebras $A,B$ related by $\varphi:A\to B$, and variable models, the germ at the geometric point of $\operatorname{Spec}B$ of $R^2(c_p)_*$ of the class $x$ is the constant germ $c_0$ of $\mathbb Z/\ell^{\nu+1}$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The chart trace commutes with étale base change on stalks”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_5e.hex_94.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructibleHeavy
import Definitions.hex_68.hex_1e.Def_WeilConjectures_Etale_AffineLineChartLerayIsoHeavy3
import Definitions.hex_74.hex_89.Def_WeilConjectures_Etale_CohColimEtaleHeavy2
import Definitions.hex_8d.hex_41.Def_WeilConjectures_Etale_DimClosureHeavy
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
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
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass
import Definitions.hex_44.hex_93.Def_WeilConjectures_Etale_RSts_GermGlobalClass

open WeilConjectures WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.HigherDirectImage
open WeilConjectures.Etale.RSts
set_option autoImplicit false
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

open WeilConjectures.CurveTrace.Nonreduced
open WeilConjectures.HigherDirectImage.Sp (constGerm)
open WeilConjectures.HigherDirectImage.Curve

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Sp
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.RSts.chartTrace_stalk_baseChange_core (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    {A B : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (φ : A →+* B)
    [AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom φ))]
    {X X' : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    (u : X ⟶ Spec (.of (Polynomial A))) [Flat u] [LocallyOfFinitePresentation u] (c : Model u) [IsFinite c.p]
    (cf : Model (u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))))
    (hf : LocallyProjective K cf.p)
    (u' : X' ⟶ Spec (.of (Polynomial B))) [Flat u'] [LocallyOfFinitePresentation u'] (c' : Model u')
    [IsFinite c'.p] (cf' : Model (u' ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B))))
    (hf' : LocallyProjective K cf'.p)
    {vX : X' ⟶ X} {vPc : c'.P ⟶ c.P} {vPf : cf'.P ⟶ cf.P}
    {g' : P1 B ⟶ P1 A} {uA : Spec (.of (Polynomial B)) ⟶ Spec (.of (Polynomial A))}
    (hJc : IsPullback vX c'.j c.j vPc) (hPc : IsPullback vPc c'.p c.p uA)
    (hJ : IsPullback uA (P1.ιU B) (P1.ιU A) g')
    (hP : IsPullback g' (P1.π B) (P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (hJf : IsPullback vX cf'.j cf.j vPf)
    (hPf : IsPullback vPf cf'.p cf.p (Spec.map (CommRingCat.ofHom φ)))
    [QuasiCompact cf.p] [QuasiSeparated cf.p] (hqB : QuasiCompact cf'.p) (hsB : QuasiSeparated cf'.p)
    (ν : ℕ) [NeZero (ℓ ^ (ν + 1))] {ζ : A} (hζ : ζ ^ (ℓ ^ (ν + 1)) = 1)
    (hu : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ ^ k - 1))
    (hζ' : φ ζ ^ (ℓ ^ (ν + 1)) = 1) (hu' : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (φ ζ ^ k - 1))
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (ρ' : B →+* Ω)
    (x : ToType ((relHPre cf.p 2 ((shriek cf.j).obj ((CurveTr.Dsh ℓ X).obj ν))).obj
      (op (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom φ))))))
    (c0 : ToType (ZN.{0} (ℓ ^ (ν + 1))))
    (hc0 : (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ'))).sheafFiber.map
        (WeilConjectures.Etale.affineLineChartTrace ℓ K hℓ B u' c' cf' hf' ν hζ' hu')
        (higherFibreClass cf'.p (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) 2 _
          (tsZ ℓ (Spec.map (CommRingCat.ofHom φ)) hJf hPf ν x)) =
      constGerm (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) (ZN.{0} (ℓ ^ (ν + 1))) c0) :
    (Scheme.pointSmallEtale ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
        Spec.map (CommRingCat.ofHom φ))).sheafFiber.map
        (WeilConjectures.Etale.affineLineChartTrace ℓ K hℓ A u c cf hf ν hζ hu)
        ((Scheme.pointSmallEtale ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
            Spec.map (CommRingCat.ofHom φ))).toPresheafFiber
          (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom φ)))
          (Over.homMk (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) rfl)
          ((higherDirectImage cf.p 2).obj ((shriek cf.j).obj ((CurveTr.Dsh ℓ X).obj ν))).obj
          ((toHigherDirectImage cf.p 2 ((shriek cf.j).obj ((CurveTr.Dsh ℓ X).obj ν))).app _ x)) =
      constGerm ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ))
        (ZN.{0} (ℓ ^ (ν + 1))) c0 := by sorry
