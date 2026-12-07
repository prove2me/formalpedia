-- Prove2me | Theorems.hex_0d.hex_cd.Thm_WeilConjectures_CurveTrace_Trace_ambient_frobenius_transport
-- name    : WeilConjectures.CurveTrace.Trace.ambient_frobenius_transport
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:53:45.483713+00:00
-- url     : https://prove2.me/theorems/0dcde81c-8f1c-55df-8dd2-0432b7445791
-- title:
--   Under the hypotheses stated below, the actions on derived global sections of two objects of $D^+$ of $\mathbb Z/n$-sheaves on two schemes correspond under the isomorphism `ambientIso`
-- statement:
--   Let $n$ be a natural number, $Y$ and $Y'$ schemes, $\sigma\colon Y\to Y$ and $\sigma'\colon Y'\to Y'$ isomorphisms. Let $A$ and $B$ be objects of the bounded-below derived categories of sheaves of $\mathbb Z/n$-modules on the small étale sites of $Y$ and $Y'$ (`Coefficients.Sheaves`), $K$ and $K'$ bounded-below complexes of such sheaves on $Y$ and $Y'$, and $r$, $r'$ isomorphisms between $A$ and the image of $K$, and between $B$ and the image of $K'$. Write $\sigma^*$, $\sigma'^*$ for `coefficientPullback n` applied termwise and $\Gamma_Y$, $\Gamma_{Y'}$ for the global sections functors `nativeSections`. Suppose that the unit `rightDerivedFunctorPlusUnit` of the right derived functor of $\Gamma_Y$ is an isomorphism at the images of $K$ and of $\sigma^*K$ in the homotopy category, and that the unit for $\Gamma_{Y'}$ is an isomorphism at the images of $K'$ and of $\sigma'^*K'$. Let $\theta\colon\sigma^*K\to K$ and $\theta'\colon\sigma'^*K'\to K'$ be morphisms of complexes, and $b$, $b'$ morphisms from the derived pullbacks of $A$, $B$ (`exactDerivedPlusFunctor`) to $A$, $B$, such that `AmbientFrobeniusCompat n σ r θ b` ($h_b$) and `AmbientFrobeniusCompat n σ' r' θ' b'` ($h_{b'}$) hold. Let $\Psi$ be an isomorphism between $\Gamma_Y(K)$ and $\Gamma_{Y'}(K')$ such that `AmbientSectionsCompat n σ σ' θ θ' Ψ` holds ($h_\Psi$).
--
--   Then the component at $A$ of `(nativeDerivedSectionsPullbackIso n σ).hom` followed by `nativeDerivedGlobalSections Y n` applied to $b$, and then by `(ambientIso n r r' Ψ).hom`, equals `(ambientIso n r r' Ψ).hom` followed by the component at $B$ of `(nativeDerivedSectionsPullbackIso n σ').hom` and by `nativeDerivedGlobalSections Y' n` applied to $b'$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Localization.Equivalence
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Minimal
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_53.hex_03.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeInjectives
import Definitions.hex_85.hex_1d.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSections
import Definitions.hex_7b.hex_da.Def_WeilConjectures_CurveTrace_PerfectHomotopyPullbackFactors
import Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus
import Definitions.hex_79.hex_9f.Def_WeilConjectures_CurveTrace_TraceClosed
import Definitions.hex_5a.hex_84.Def_WeilConjectures_CurveTrace_TraceClosedAmbientCompat
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_b0.hex_5e.Def_WeilConjectures_CurveTrace_TraceDerivedSectionsPullback
import Definitions.hex_db.hex_52.Def_WeilConjectures_CurveTrace_TracePullbackHomotopyPlus
import Definitions.hex_0d.hex_fc.Def_WeilConjectures_CurveTrace_TraceSectionsPullback
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian
open WeilConjectures.CurveTrace.Trace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) {Y Y' : Scheme.{0}} (σ : Y ⟶ Y) [IsIso σ] (σ' : Y' ⟶ Y') [IsIso σ']
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat
set_option maxHeartbeats 400000

theorem WeilConjectures.CurveTrace.Trace.ambient_frobenius_transport {A : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n)}
    {B : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y' n)}
    {K : CochainComplex.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n)} {K' : CochainComplex.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y' n)}
    (r : A ≅ DerivedCategory.Plus.Q.obj K) (r' : B ≅ DerivedCategory.Plus.Q.obj K')
    [IsIso ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj K))]
    [IsIso ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n σ).mapCochainComplexPlus.obj K)))]
    [IsIso ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y' n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj K'))]
    [IsIso ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y' n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj
        ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n σ').mapCochainComplexPlus.obj K')))]
    (θ : (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n σ).mapCochainComplexPlus.obj K ⟶ K)
    (θ' : (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n σ').mapCochainComplexPlus.obj K' ⟶ K')
    (b : (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n σ)).obj A ⟶ A)
    (b' : (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n σ')).obj B ⟶ B)
    (hb : WeilConjectures.CurveTrace.Trace.AmbientFrobeniusCompat n σ r θ b)
    (hb' : WeilConjectures.CurveTrace.Trace.AmbientFrobeniusCompat n σ' r' θ' b')
    (Ψ : (WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n).mapCochainComplexPlus.obj K ≅
      (WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y' n).mapCochainComplexPlus.obj K')
    (hΨ : WeilConjectures.CurveTrace.Trace.AmbientSectionsCompat n σ σ' θ θ' Ψ) :
    ((WeilConjectures.CurveTrace.CompactFrobenius.nativeDerivedSectionsPullbackIso n σ).hom.app A ≫ (WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedGlobalSections Y n).map b) ≫
        (WeilConjectures.CurveTrace.Trace.ambientIso n r r' Ψ).hom =
      (WeilConjectures.CurveTrace.Trace.ambientIso n r r' Ψ).hom ≫
        ((WeilConjectures.CurveTrace.CompactFrobenius.nativeDerivedSectionsPullbackIso n σ').hom.app B ≫ (WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedGlobalSections Y' n).map b') := by sorry
