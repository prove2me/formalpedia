-- Prove2me | Theorems.hex_00.hex_34.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_clopen_degreeZero_diagram
-- name    : WeilConjectures.Etale.lerayProjectiveCompositionNatIso_clopen_degreeZero_diagram
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:59:51.331573+00:00
-- url     : https://prove2.me/theorems/0034baf3-8854-568b-8bbd-4ba80095dcef
-- title:
--   The Leray composition isomorphism for clopen finite steps in degree zero
-- statement:
--   Let $K$ be perfect, $i:U\to M$ open and quasi-compact, $r:M\to Y$ finite, $k:Y\to Q$ open and closed, $q:Q\to S$ finite, $U$ Noetherian, with locally projective proper parts, and $G$ a diagram with $G[0]$ a Leray level diagram. In degree $0$, the Leray composition isomorphism for $(i,(rk)q)$, $(i,r)$, $(k,q)$ is $((rk)q)_*i_!\cong q_*(rk)_*i_!\cong q_*k_*r_*i_!\cong q_*k_!r_*i_!$.
--   Here a model $(j,p)$ is *clopen* when $j$ is both an open and a closed immersion, so that $j_!=j_*$ (`ShriekFin.clopenIso`) and $R^0(j,p)_!\cong(pj)_*$.
--   All identities are stated after reading the derived functors through the exact comparisons $R^+f_*\cong f_*$, $j^+_!\cong j_!$ on complexes concentrated in degree $0$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.3, p. 214; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8 (a), p. 216; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Definition 6.1.2, p. 259. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_68.hex_c1.Def_FiniteFields_Etale_HenselianEtaleEquivalence_IntegralClosureComponentHeavy
import Definitions.hex_93.hex_b6.Def_WeilConjectures_ArtinApprox_AlgPSHeavy6
import Definitions.hex_c7.hex_44.Def_WeilConjectures_ArtinApprox_ApproximationPropertyHeavy2
import Definitions.hex_a4.hex_75.Def_WeilConjectures_ArtinApprox_ChainRuleHeavy2
import Definitions.hex_02.hex_9e.Def_WeilConjectures_ArtinApprox_FormalOrderSubstitution
import Definitions.hex_0e.hex_73.Def_WeilConjectures_ArtinApprox_FormalRegularHeavy
import Definitions.hex_c2.hex_f9.Def_WeilConjectures_ArtinApprox_JacobianFormallySmooth
import Definitions.hex_9f.hex_a0.Def_WeilConjectures_ArtinApprox_Lemma512GenericHeavy
import Definitions.hex_6e.hex_2e.Def_WeilConjectures_ArtinApprox_Lemma512Heavy
import Definitions.hex_0a.hex_83.Def_WeilConjectures_ArtinApprox_Lemma512RestrictHeavy
import Definitions.hex_9d.hex_8d.Def_WeilConjectures_ArtinApprox_PolyCoeffsHeavy2
import Definitions.hex_32.hex_9a.Def_WeilConjectures_ArtinApprox_ReductionCauchyHeavy2
import Definitions.hex_20.hex_f1.Def_WeilConjectures_ArtinApprox_SepReductionHeavy2
import Definitions.hex_20.hex_3f.Def_WeilConjectures_ArtinApprox_TougeronHeavy
import Definitions.hex_9c.hex_a6.Def_WeilConjectures_Etale_AbsoluteIntegralClosureKillingHeavy1
import Definitions.hex_4c.hex_01.Def_WeilConjectures_Etale_ConstructibleGeneratorsHeavy
import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_55.hex_f3.Def_WeilConjectures_Etale_FiniteApproximationEmbeddingHeavy3
import Definitions.hex_eb.hex_3e.Def_WeilConjectures_Etale_FiniteEtaleSplittingHeavy1
import Definitions.hex_66.hex_3c.Def_WeilConjectures_Etale_FinitePushforwardEmbeddingHeavy1
import Definitions.hex_f7.hex_32.Def_WeilConjectures_Etale_FinitePushforwardExactHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_64.hex_00.Def_WeilConjectures_Etale_FiniteStrataStratificationHeavy1
import Definitions.hex_f2.hex_26.Def_WeilConjectures_Etale_HenselNoethPairHeavy
import Definitions.hex_e7.hex_d1.Def_WeilConjectures_Etale_HenselNoethStrictHeavy
import Definitions.hex_44.hex_50.Def_WeilConjectures_Etale_HenselianIdemFiniteHeavy
import Definitions.hex_39.hex_c1.Def_WeilConjectures_Etale_HenselianLocallyConstantSectionsHeavy1
import Definitions.hex_fa.hex_1f.Def_WeilConjectures_Etale_LambdaInjKillHeavy1
import Definitions.hex_75.hex_e9.Def_WeilConjectures_Etale_P1VanishChartHeavy1
import Definitions.hex_bf.hex_cb.Def_WeilConjectures_Etale_PreimmersionPointLiftHeavy
import Definitions.hex_06.hex_52.Def_WeilConjectures_Etale_QuotientDomainVanishingHeavy
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1
import Definitions.hex_de.hex_e6.Def_WeilConjectures_Etale_SmallGeneratorsHeavy
import Definitions.hex_59.hex_90.Def_WeilConjectures_Etale_SplitCoversHeavy
import Definitions.hex_93.hex_ab.Def_WeilConjectures_Etale_StalkBaseChangeSecHeavy1
import Definitions.hex_d4.hex_42.Def_WeilConjectures_Etale_StalkBaseChangeSecHeavy2
import Definitions.hex_c3.hex_f6.Def_WeilConjectures_Etale_StalkBaseChangeThmHeavy
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_StalkInjectivitySpreadHeavy2
import Definitions.hex_c2.hex_91.Def_WeilConjectures_Etale_StalkwiseInjectivityHeavy
import Definitions.hex_13.hex_bb.Def_WeilConjectures_Etale_SubalgebraPushforwardEmbeddingHeavy3
import Definitions.hex_45.hex_89.Def_WeilConjectures_Etale_TorsionClassKillingHeavy1
import Definitions.hex_cc.hex_4d.Def_WeilConjectures_Etale_TorsionClassKillingHeavy2
import Definitions.hex_35.hex_c1.Def_WeilConjectures_Etale_TorsorH1Heavy
import Definitions.hex_ef.hex_21.Def_WeilConjectures_HigherDirectImage_CurveRadIntHeavy
import Definitions.hex_3a.hex_39.Def_WeilConjectures_P1Proper_ApproxE6StrictHeavy1
import Definitions.hex_34.hex_94.Def_WeilConjectures_P1Proper_AssemblyVanishHeavy
import Definitions.hex_10.hex_d8.Def_WeilConjectures_P1Proper_EtalenessModuloPowers1
import Definitions.hex_e7.hex_25.Def_WeilConjectures_P1Proper_EtalenessModuloPowers2
import Definitions.hex_c0.hex_30.Def_WeilConjectures_P1Proper_LimitDescentGlobalHeavy
import Definitions.hex_a4.hex_b5.Def_WeilConjectures_P1Proper_StalkClosedHeavy1
import Definitions.hex_ef.hex_8f.Def_WeilConjectures_P1Proper_StrictDescentHeavy2
import Definitions.hex_0c.hex_95.Def_WeilConjectures_P1Proper_StrictDescentLevelHeavy2
import Definitions.hex_33.hex_e2.Def_WeilConjectures_P1Proper_TensorBaseChangeLimitHeavy1
import Definitions.hex_71.hex_eb.Def_WeilConjectures_P1Proper_TensorBaseChangeLimitHeavy2
import Definitions.hex_ea.hex_33.Def_WeilConjectures_P1Proper_TorsorClassHeavy2
import Definitions.hex_6f.hex_5f.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNatHeavy
import Definitions.hex_12.hex_59.Def_WeilConjectures_TraceFormula_AdditivityProjStalkHeavy
import Definitions.hex_1e.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy1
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
import Mathlib
import Definitions.hex_63.hex_04.Def_WeilConjectures_Etale_LerayProjectiveCompositionNatIsoClopenDegreeZeroDiagramDefs

attribute [local instance] WeilConjectures.Etale.gtShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
local notation "Sp" => DerivedCategory.Plus.singleFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.lerayProjectiveCompositionNatIso_clopen_degreeZero_diagram {K : Type} [Field K] [PerfectField K] {U M Y Q S : Scheme.{0}} (w : S ⟶ Spec (.of K)) (i : U ⟶ M) [IsOpenImmersion i]
    [QuasiCompact i] (r : M ⟶ Y) [IsFinite r] (k : Y ⟶ Q) [IsOpenImmersion k] [IsClosedImmersion k]
    (q : Q ⟶ S) [IsFinite q] [LocallyOfFiniteType (((r ≫ k) ≫ q) ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace U] (hp : LocallyProjective K ((r ≫ k) ≫ q))
    (hq : LocallyProjective K q) (hr : LocallyProjective K r) (h1 : LocallyProjective K (𝟙 M))
    (hrk : LocallyProjective K (r ≫ k)) (h : i ≫ (r ≫ k) ≫ q = ((i ≫ r) ≫ k) ≫ q) {D : Type*} [Category* D]
    (G : D ⥤ SmallEtaleAbelianSheaf U) (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf U) 0)) (ν : D) :
    let Λ := G.obj ν
    let Z := (smallEtalePushforward r).obj ((shriek i).obj Λ)
    (lerayProjectiveCompositionNatIso w i ((r ≫ k) ≫ q) k q i r hp hq hr h (G ⋙ Sp (SmallEtaleAbelianSheaf U) 0)
        hG).hom.app ν ≫
      (derivedPush q).map ((pullPlus (shriek k)).map ((derivedPush r).map
          ((exactPlusSingleNatIso (shriek i) 0).hom.app Λ) ≫
          (rightDerivedExactNatIso (smallEtalePushforward r)).hom.app ((Sp _ 0).obj ((shriek i).obj Λ)) ≫
          (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.app ((shriek i).obj Λ)) ≫
        (exactPlusSingleNatIso (shriek k) 0).hom.app Z) ≫
      (rightDerivedExactNatIso (smallEtalePushforward q)).hom.app ((Sp _ 0).obj ((shriek k).obj Z)) ≫
      (exactPlusSingleNatIso (smallEtalePushforward q) 0).hom.app ((shriek k).obj Z) =
    (derivedPush ((r ≫ k) ≫ q)).map ((exactPlusSingleNatIso (shriek i) 0).hom.app Λ) ≫
      (rightDerivedExactNatIso (smallEtalePushforward ((r ≫ k) ≫ q))).hom.app ((Sp _ 0).obj ((shriek i).obj Λ)) ≫
      (exactPlusSingleNatIso (smallEtalePushforward ((r ≫ k) ≫ q)) 0).hom.app ((shriek i).obj Λ) ≫
      (Sp _ 0).map ((smallEtalePushforwardComp (r ≫ k) q).inv.app ((shriek i).obj Λ) ≫
        (smallEtalePushforward q).map ((smallEtalePushforwardComp r k).inv.app ((shriek i).obj Λ)) ≫
        (smallEtalePushforward q).map ((ShriekFin.clopenIso k).inv.app Z)) := by sorry
