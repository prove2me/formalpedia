-- Prove2me | solution 1 for WeilConjectures.Etale.RSts.fibreRestriction_tsZ_eq_stalkBaseChange_germ
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T19:40:25.558257+00:00
-- url     : https://prove2.me/submissions/38d0cdd9-c563-4ea0-8ed6-874a18cabc1c

import Mathlib
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp
import Theorems.hex_c0.hex_3e.Thm_WeilConjectures_Etale_RSts_shriekCartesianIso_targetFiberIso_coeff
import Theorems.hex_8c.hex_4d.Thm_WeilConjectures_Etale_RSts_res_fibre_changed_coeff
import Theorems.hex_ba.hex_eb.Thm_WeilConjectures_Etale_RSts_stalkBaseChange_germ_eq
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
import Definitions.hex_a1.hex_23.Def_WeilConjectures_CompactTrace_CompactTraceGeometricFiberComparison
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass
import Definitions.hex_44.hex_93.Def_WeilConjectures_Etale_RSts_GermGlobalClass

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RSts.fibreRestriction_tsZ_eq_stalkBaseChange_germ`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.Nonreduced
open WeilConjectures.HigherDirectImage.Sp (constGerm)
open WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

local notation "𝔸¹[" A "]" => Spec (CommRingCat.of (Polynomial A))

open WeilConjectures.CompactTrace

namespace WeilConjectures.Etale.RSts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Sp

set_option backward.isDefEq.respectTransparency.types false in

theorem ts_coef (ℓ : ℕ) [Fact ℓ.Prime] {X P X' P' Ps : Scheme.{0}} (a : X ⟶ P) [IsOpenImmersion a] (a' : X' ⟶ P')
    [IsOpenImmersion a'] {vX : X' ⟶ X} {vP : P' ⟶ P} (hJf : IsPullback vX a' a vP) (iF : Ps ⟶ P') {k : Ps ⟶ P}
    (hk : iF ≫ vP = k) {uF : pullback a k ⟶ X'} (hJ' : IsPullback uF (pullback.snd a k) a' iF) (ν : ℕ) :
    (smallEtalePullback iF).map ((shriekCartesianIso a vP vX a' hJf).hom.app ((CurveTr.Dsh ℓ X).obj ν) ≫
        (shriek a').map ((smallEtalePullbackConstantIso vX).hom.app ((CurveTr.Lseq ℓ).obj ν))) ≫
      ((shriekCartesianIso a' iF uF _ hJ').hom.app (constZN X' (ℓ ^ (ν + 1))) ≫
        (shriek _).map (constIso uF (ZN.{0} (ℓ ^ (ν + 1)))).hom) ≫ (targetFiberIso a k ((CurveTr.Lseq ℓ).obj ν)).inv =
    (smallEtalePullbackComp iF vP).inv.app (targetCoefficient a ((CurveTr.Lseq ℓ).obj ν)) ≫
      eqToHom (congrArg (fun m : Ps ⟶ P =>
        (smallEtalePullback m).obj (targetCoefficient a ((CurveTr.Lseq ℓ).obj ν))) hk) :=
  WeilConjectures.Etale.RSts.shriekCartesianIso_targetFiberIso_coeff a a' hJf iF hk hJ' ((CurveTr.Lseq ℓ).obj ν)

set_option backward.isDefEq.respectTransparency.types false in

theorem ts_core2 {S P P' : Scheme.{0}} (W : S.Etale) {f : P ⟶ S} {f' : P' ⟶ W.left} {vP : P' ⟶ P}
    (hPf : IsPullback vP f' f W.hom) [QuasiCompact f] [QuasiSeparated f] (hqc : QuasiCompact f')
    (hqs : QuasiSeparated f')
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s' : Spec (.of Ω) ⟶ W.left) (G : SmallEtaleAbelianSheaf P)
    (x : Abelian.Ext (freeSheaf (smallEtaleSiteTopology P) ((smallEtaleBaseChange f).obj W)) G 2)
    {iF : pullback f (s' ≫ W.hom) ⟶ P'} (hfst : iF ≫ vP = pullback.fst f (s' ≫ W.hom))
    (hsnd : iF ≫ f' = pullback.snd f (s' ≫ W.hom) ≫ s')
    {G' : SmallEtaleAbelianSheaf P'} {Fib : SmallEtaleAbelianSheaf (pullback f (s' ≫ W.hom))}
    (κ : (smallEtalePullback vP).obj G ⟶ G') (C : (smallEtalePullback iF).obj G' ⟶ Fib)
    (Tinv : Fib ⟶ (smallEtalePullback (pullback.fst f (s' ≫ W.hom))).obj G)
    (c : (smallEtalePullback iF).obj ((smallEtalePullback vP).obj G) ⟶
      (smallEtalePullback (pullback.fst f (s' ≫ W.hom))).obj G)
    (hc : c = (smallEtalePullbackComp iF vP).inv.app G ≫
      eqToHom (congrArg (fun m : pullback f (s' ≫ W.hom) ⟶ P => (smallEtalePullback m).obj G) hfst))
    (hcoef : (smallEtalePullback iF).map κ ≫ C ≫ Tinv = c) (z' : G'.H 2)
    (hz : z' = WeilConjectures.P1Proper.ElemFib.extTopEquiv G' 2
      (((Abelian.Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology P')).map (GabberAffine.tZ f'))).comp
        ((relHPre f' 2 ((smallEtalePullback vP).obj G)).map (diagSec W : topEtale W.left ⟶ _).op
          (relHBaseChange hPf 2 G W x)) (zero_add 2)).comp (Abelian.Ext.mk₀ κ) (add_zero 2))) :
    cohomologyToStalk (pullback.snd f (s' ≫ W.hom)) 2 _
        (Sheaf.H.map Tinv 2 (Sheaf.H.map C 2
          (pullbackCoeff iF ((smallEtalePullbackPushforwardAdjunction iF).unit.app G') 2 z'))) =
      stalkBaseChange f (s' ≫ W.hom) 2 G
        ((Scheme.pointSmallEtale (s' ≫ W.hom)).toPresheafFiber W (Over.homMk s' rfl)
          ((higherDirectImage f 2).obj G).obj ((toHigherDirectImage f 2 G).app (op W) x)) := by
  rw [WeilConjectures.Etale.RSts.stalkBaseChange_germ_eq W hPf hqc hqs s' G x hfst hsnd c hc, hz, WeilConjectures.Etale.RSts.res_fibre_changed_coeff, hcoef]

set_option backward.isDefEq.respectTransparency.types false in

/-- The fibre restriction of the global class of a germ computes its stalk base change -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {X P X' P' S S' : Scheme.{0}} (a : X ⟶ P) (a' : X' ⟶ P')
    [IsOpenImmersion a] [IsOpenImmersion a'] (σ : S' ⟶ S) [AlgebraicGeometry.Etale σ]
    {f : P ⟶ S} {f' : P' ⟶ S'} [QuasiCompact f] [QuasiSeparated f] {vX : X' ⟶ X} {vP : P' ⟶ P}
    (hJf : IsPullback vX a' a vP) (hPf : IsPullback vP f' f σ) (hqc : QuasiCompact f') (hqs : QuasiSeparated f')
    (ν : ℕ) [NeZero (ℓ ^ (ν + 1))] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s' : Spec (.of Ω) ⟶ S')
    (x : ToType ((relHPre f 2 (targetCoefficient a ((CurveTr.Lseq ℓ).obj ν))).obj
      (Opposite.op (Scheme.Etale.mk σ)))) :
    ∀ {iF : pullback f (s' ≫ σ) ⟶ P'} {uF : pullback a (pullback.fst f (s' ≫ σ)) ⟶ X'}
        (hJ' : IsPullback uF (pullback.snd a (pullback.fst f (s' ≫ σ))) a' iF)
        (_ : iF ≫ vP = pullback.fst f (s' ≫ σ)) (_ : iF ≫ f' = pullback.snd f (s' ≫ σ) ≫ s'),
      cohomologyToStalk (pullback.snd f (s' ≫ σ)) 2 _
        (Sheaf.H.map (targetFiberIso a (pullback.fst f (s' ≫ σ)) ((CurveTr.Lseq ℓ).obj ν)).inv 2
          (Sheaf.H.map ((shriekCartesianIso a' iF uF _ hJ').hom.app (constZN X' (ℓ ^ (ν + 1))) ≫
              (shriek _).map (constIso uF (ZN.{0} (ℓ ^ (ν + 1)))).hom) 2
            (pullbackCoeff iF ((smallEtalePullbackPushforwardAdjunction iF).unit.app
              ((shriek a').obj (constZN X' (ℓ ^ (ν + 1))))) 2 (tsZ ℓ σ hJf hPf ν x)))) =
        stalkBaseChange f (s' ≫ σ) 2 (targetCoefficient a ((CurveTr.Lseq ℓ).obj ν))
          ((Scheme.pointSmallEtale (s' ≫ σ)).toPresheafFiber (Scheme.Etale.mk σ) (Over.homMk s' rfl)
            ((higherDirectImage f 2).obj (targetCoefficient a ((CurveTr.Lseq ℓ).obj ν))).obj
            ((toHigherDirectImage f 2 (targetCoefficient a ((CurveTr.Lseq ℓ).obj ν))).app _ x)) := by
  intro iF uF hJ' hfst hsnd
  exact ts_core2 (Scheme.Etale.mk σ) hPf hqc hqs s' _ x hfst hsnd
    ((shriekCartesianIso a vP vX a' hJf).hom.app ((CurveTr.Dsh ℓ X).obj ν) ≫
      (shriek a').map ((smallEtalePullbackConstantIso vX).hom.app ((CurveTr.Lseq ℓ).obj ν)))
    ((shriekCartesianIso a' iF uF _ hJ').hom.app (constZN X' (ℓ ^ (ν + 1))) ≫
      (shriek _).map (constIso uF (ZN.{0} (ℓ ^ (ν + 1)))).hom)
    (targetFiberIso a (pullback.fst f (s' ≫ σ)) ((CurveTr.Lseq ℓ).obj ν)).inv
    _ rfl (ts_coef ℓ a a' hJf iF hfst hJ' ν) (tsZ ℓ σ hJf hPf ν x) rfl

end WeilConjectures.Etale.RSts

end

end
