-- Prove2me | Theorems.hex_0a.hex_18.Thm_WeilConjectures_Etale_chartLineAt_fibre_transfer_literal
-- name    : WeilConjectures.Etale.chartLineAt_fibre_transfer_literal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T04:21:04.768839+00:00
-- url     : https://prove2.me/theorems/0a18398c-c434-5f07-9320-8d682d8214df
-- title:
--   Fibre reading of the line chart trace for the literal model
-- statement:
--   For $K$ algebraically closed, $X$ noetherian over $K$, $p_\Gamma:P\to\mathbb P^1_K$ finite, $i:X\to M$, $t:M\to P$ open immersions and $r:M\to\mathbb A^1_K$ finite with $M=P\times_{\mathbb P^1}\mathbb A^1$, the line chart trace for the literal model $(i\circ t,p_\Gamma\circ\pi)$ is, on the fibre over $\operatorname{Spec}K$, the transfer with supports followed by the trace of the line.
-- source:
--   Auxiliary step, of this formalization, in the proof of “On the fibre over $\operatorname{Spec}K$, the line chart trace is the transfer followed by the trace of the line”, which follows SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.4–5.1.8, pp. 215–219, and 6.2.3, pp. 263–264; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.5–1.1.7, pp. 307–310. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_8a.hex_3b.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransferHeavy
import Definitions.hex_5e.hex_94.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructibleHeavy
import Definitions.hex_6b.hex_98.Def_WeilConjectures_Etale_ChartLineAtHeavy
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
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

open WeilConjectures.CurveTrace.Nonreduced
local notation "𝔸¹[" K "]" => Spec (CommRingCat.of (@Polynomial K (@CommSemiring.toSemiring K (CommRing.toCommSemiring (α := K)))))
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.chartLineAt_fibre_transfer_literal (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] {x : X ⟶ Spec (.of K)}
    {P M : Scheme.{0}} (pΓ : P ⟶ P1 K) [IsFinite pΓ]
    (i : X ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t] (r : M ⟶ 𝔸¹[K]) [IsFinite r]
    (hA : IsPullback t r pΓ (P1.ιU K)) (fac : (i ≫ t) ≫ (pΓ ≫ P1.π K) = x)
    (hj : IsOpenImmersion (i ≫ t)) (hq : IsProper (pΓ ≫ P1.π K))
    (hc : LocallyProjective K ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π K, open_j := hj, proper_p := hq, fac := fac } : Model x).p)
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)] [LocallyQuasiFinite (i ≫ r)]
    (hu : (i ≫ r) ≫ (P1.ιU K ≫ P1.π K) = x)
    (hΓ : ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π K, open_j := hj, proper_p := hq, fac := fac } : Model x).j ≫ pΓ = (i ≫ r : X ⟶ Spec (.of (Polynomial K))) ≫ P1.ιU K)
    [Flat (({ P := P, j := i ≫ t, p := pΓ ≫ P1.π K, open_j := hj, proper_p := hq, fac := fac } : Model x).j ≫ pΓ)] [LocallyOfFinitePresentation (({ P := P, j := i ≫ t, p := pΓ ≫ P1.π K, open_j := hj, proper_p := hq, fac := fac } : Model x).j ≫ pΓ)]
    (hr : LocallyProjective K r) (ν : ℕ) (z : (compactH ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π K, open_j := hj, proper_p := hq, fac := fac } : Model x).j 2).obj ((CurveTr.Dsh ℓ X).obj ν)) :
    (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map
        ((chartLineAt ℓ hℓ K (i ≫ r : X ⟶ Spec (.of (Polynomial K))) (openFiniteModel (Y := Spec (.of (Polynomial K))) i r) hr hu ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π K, open_j := hj, proper_p := hq, fac := fac } : Model x) hc).app ν)
        (higherFibreClass ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π K, open_j := hj, proper_p := hq, fac := fac } : Model x).p (𝟙 (Spec (.of K))) 2 _ z) =
      (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map
        ((affineLineTop ℓ hℓ K).hom.app ν)
        (higherFibreClass (P1.π K) (𝟙 (Spec (.of K))) 2 _
          (compactTransfer ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π K, open_j := hj, proper_p := hq, fac := fac } : Model x).j pΓ
            ((shriek (P1.ιU K)).obj ((CurveTr.Dsh ℓ (Spec (.of (Polynomial K)))).obj ν))
            ((compactH ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π K, open_j := hj, proper_p := hq, fac := fac } : Model x).j 2).map
              (chartCoeff (A := Spec (.of (Polynomial K))) (i ≫ r) (P1.ιU K) ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π K, open_j := hj, proper_p := hq, fac := fac } : Model x).j pΓ hΓ
                ((CurveTr.Lseq ℓ).obj ν)) z))) := by sorry
