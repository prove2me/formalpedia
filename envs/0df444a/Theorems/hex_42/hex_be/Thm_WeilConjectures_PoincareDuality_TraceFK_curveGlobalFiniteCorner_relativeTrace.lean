-- Prove2me | Theorems.hex_42.hex_be.Thm_WeilConjectures_PoincareDuality_TraceFK_curveGlobalFiniteCorner_relativeTrace
-- name    : WeilConjectures.PoincareDuality.TraceFK.curveGlobalFiniteCorner_relativeTrace
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:11:02.557209+00:00
-- url     : https://prove2.me/theorems/42be79a3-8270-571a-8646-9ba4bffff373
-- title:
--   The germ of the global finite corner is read by the curve trace of the restricted class
-- statement:
--   Let $K$ be perfect, $A$ a finitely generated $K$-algebra, $\rho:A\to\Omega$ with $\Omega$ algebraically closed, $v:\mathbb P^1_\Omega\to\mathbb P^1_A$ the base change, $(j,p)$ a finite model over $\mathbb P^1_A$ and $(j',p')$ its base change, $m>0$ invertible with a primitive $m$-th root of unity $\zeta\in A$. For $z\in H^2(P,j_!\mathbb Z/m)$, the stalk at the geometric point $\operatorname{Spec}\Omega$ of the relative trace isomorphism of the affine line, applied to the germ of $z$, is the constant germ given by the curve trace value of the restricted class $z'\in H^2(P',j'_!\mathbb Z/m)$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The chart trace on a fibre class is the curve trace of the restricted class”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_24.hex_19.Def_WeilConjectures_Etale_CohColimEtaleHeavy1
import Definitions.hex_4c.hex_01.Def_WeilConjectures_Etale_ConstructibleGeneratorsHeavy
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_55.hex_f3.Def_WeilConjectures_Etale_FiniteApproximationEmbeddingHeavy3
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_eb.hex_3e.Def_WeilConjectures_Etale_FiniteEtaleSplittingHeavy1
import Definitions.hex_66.hex_3c.Def_WeilConjectures_Etale_FinitePushforwardEmbeddingHeavy1
import Definitions.hex_64.hex_00.Def_WeilConjectures_Etale_FiniteStrataStratificationHeavy1
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_f2.hex_26.Def_WeilConjectures_Etale_HenselNoethPairHeavy
import Definitions.hex_e7.hex_d1.Def_WeilConjectures_Etale_HenselNoethStrictHeavy
import Definitions.hex_44.hex_50.Def_WeilConjectures_Etale_HenselianIdemFiniteHeavy
import Definitions.hex_39.hex_c1.Def_WeilConjectures_Etale_HenselianLocallyConstantSectionsHeavy1
import Definitions.hex_fa.hex_1f.Def_WeilConjectures_Etale_LambdaInjKillHeavy1
import Definitions.hex_75.hex_e9.Def_WeilConjectures_Etale_P1VanishChartHeavy1
import Definitions.hex_bf.hex_cb.Def_WeilConjectures_Etale_PreimmersionPointLiftHeavy
import Definitions.hex_06.hex_52.Def_WeilConjectures_Etale_QuotientDomainVanishingHeavy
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
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Definitions.hex_2e.hex_3f.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy10
import Mathlib
import Definitions.hex_57.hex_28.Def_WeilConjectures_HigherDirectImage_CurveH2GenHeavy
import Definitions.hex_ef.hex_21.Def_WeilConjectures_HigherDirectImage_CurveRadIntHeavy
import Definitions.hex_46.hex_d8.Def_WeilConjectures_HigherDirectImage_CurveSecBCHeavy4
import Definitions.hex_3a.hex_39.Def_WeilConjectures_P1Proper_ApproxE6StrictHeavy1
import Definitions.hex_34.hex_94.Def_WeilConjectures_P1Proper_AssemblyVanishHeavy
import Definitions.hex_10.hex_d8.Def_WeilConjectures_P1Proper_EtalenessModuloPowers1
import Definitions.hex_e7.hex_25.Def_WeilConjectures_P1Proper_EtalenessModuloPowers2
import Definitions.hex_c0.hex_30.Def_WeilConjectures_P1Proper_LimitDescentGlobalHeavy
import Definitions.hex_a4.hex_b5.Def_WeilConjectures_P1Proper_StalkClosedHeavy1
import Definitions.hex_52.hex_88.Def_WeilConjectures_P1Proper_StrictDescentAllHeavy3
import Definitions.hex_ef.hex_8f.Def_WeilConjectures_P1Proper_StrictDescentHeavy2
import Definitions.hex_0c.hex_95.Def_WeilConjectures_P1Proper_StrictDescentLevelHeavy2
import Definitions.hex_33.hex_e2.Def_WeilConjectures_P1Proper_TensorBaseChangeLimitHeavy1
import Definitions.hex_71.hex_eb.Def_WeilConjectures_P1Proper_TensorBaseChangeLimitHeavy2
import Definitions.hex_ea.hex_33.Def_WeilConjectures_P1Proper_TorsorClassHeavy2
import Definitions.hex_d1.hex_38.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineRelativeTraceHeavy
import Definitions.hex_4b.hex_78.Def_WeilConjectures_PoincareDuality_TraceFKChartCurveCoordinateChangeHeavy
import Definitions.hex_1c.hex_e2.Def_WeilConjectures_PoincareDuality_TraceFKCurveLineFibreCornerHeavy
import Definitions.hex_eb.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGermHeavy
import Definitions.hex_19.hex_c2.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineConstFieldChangeHeavy
import Definitions.hex_6a.hex_20.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerFibreHeavy
import Definitions.hex_1e.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy1

open WeilConjectures WeilConjectures.PoincareDuality WeilConjectures.HigherDirectImage
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.Etale.TraceFlat WeilConjectures.Etale.GabberAffine
open WeilConjectures.HigherDirectImage.Sp (constGerm)
open WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

theorem WeilConjectures.PoincareDuality.TraceFK.curveGlobalFiniteCorner_relativeTrace
    (K : Type) [Field K] [PerfectField K]
    {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (ρ : A →+* Ω) {v : P1 Ω ⟶ P1 A}
    (h : IsPullback v (P1.π Ω) (P1.π A) (Spec.map (CommRingCat.ofHom ρ)))
    {U P U' P' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ P1 A) (j' : U' ⟶ P') (p' : P' ⟶ P1 Ω)
    [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
    {i : P' ⟶ P} {u : U' ⟶ U}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]
    (m : ℕ) [NeZero m] {ζ : A} (hζ : ζ ^ m = 1)
    (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
    (hm : IsUnit (m : Γ(P1 A, ⊤))) (hmA : IsUnit (m : A)) (hmΩ : (m : Ω) ≠ 0)
    [IsIntegral (P1 Ω)] [IsProper (P1.π Ω)] [SmoothOfRelativeDimension 1 (P1.π Ω)]
    (z : ((shriek j).obj (constZN U m)).H 2) :
    let C := (shriek j).obj (constZN U m)
    let e := (shriekCartesianIso j i u j' hJ).hom.app (constZN U m) ≫
      (shriek j').map (constIso u (ZN.{0} m)).hom
    let z' := Sheaf.H.map e 2
      (pullbackCoeff i ((smallEtalePullbackPushforwardAdjunction i).unit.app C) 2 z)
    (Scheme.pointSmallEtale
      (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))).sheafFiber.map
        (affineLineRelativeTraceIso K m hζ hu hm hmA).hom
        (curveGlobalFiniteCornerToAffineStalk ρ m j p z) =
      constGerm (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) (ZN.{0} m)
        ⟨chartCurveTraceValue j' p' (P1.π Ω) m hmΩ (isPrimitiveRoot_map m hζ hu ρ) z'⟩ := by sorry
