-- Prove2me | Theorems.hex_3e.hex_57.Thm_WeilConjectures_CurveTrace_Twist_rootCurve_altTrace_eq_pic
-- name    : WeilConjectures.CurveTrace.Twist.rootCurve_altTrace_eq_pic
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T15:10:56.283221+00:00
-- url     : https://prove2.me/theorems/3e5745e1-e669-5233-9565-a1a12ca486e1
-- title:
--   Under the hypotheses stated below, the alternating trace of a semilinear automorphism on the perfect complex of a smooth proper curve is $1+p^{er}$ minus a trace on $\operatorname{Pic}^0$ torsion
-- statement:
--   Let $k$ be a finite field, $p$ a prime number such that $k$ has characteristic $p$, $e$ a natural number, $C$ an integral scheme, $d\colon C\to\operatorname{Spec}\bar k$ a proper morphism, smooth of relative dimension $1$, to the spectrum of the algebraic closure of $k$, $r$ a natural number, and $b$ an automorphism of $C$ such that $d\circ b$ equals `(rootBaseAut p e r).hom` composed with $d$ ($h_b$), where `rootBaseAut p e r` is the $r$-th power of the automorphism `descendedPointFieldIso p e` of $\operatorname{Spec}\bar k$. Suppose that the function field of $C$ has characteristic $p$, and regard it as an extension of $\bar k$ (`Etale.ffAlg d`). Let $\ell$ be a prime number with $\ell\neq p$, $\nu$ a natural number, $N=\ell^{\nu+1}$, and $T$ a $\mathbb Z/N$-linear endomorphism of the $N$-torsion `Pic0.torsion` of the degree-zero divisor class group of the function field of $C$, which sends the class of every divisor $D$ of degree zero (with torsion class) to the class of the pushforward `Divisor.pushforwardAlong (rootCurveLin p e d r b hb)` of $D$ ($h_T$).
--
--   Then the image under `CurveTrace.traceQuotAddEquiv` of the alternating trace of `constantCurvePerfectAction d N _ (coefficientModule ℓ ν) b.hom`, an endomorphism of the complex `constantCurvePerfectComplex d N _ (coefficientModule ℓ ν)` (whose terms are finite and projective), equals $1+p^{er}-\operatorname{tr}(T)$ in $\mathbb Z/N$.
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
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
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
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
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
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import Mathlib.CategoryTheory.Shift.ShiftedHom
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
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.FunctionField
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
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.Kaehler.Basic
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
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_49.hex_37.Def_AlgebraicCurve_BaseChangeGalois
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_e8.hex_8e.Def_WeilConjectures_CurveTrace_PerfectConstantCurveActionModel
import Definitions.hex_0e.hex_29.Def_WeilConjectures_CurveTrace_PerfectConstantCurveNativeAction
import Definitions.hex_f3.hex_d6.Def_WeilConjectures_CurveTrace_PerfectProperCurveConstantModel
import Definitions.hex_74.hex_65.Def_WeilConjectures_CurveTrace_TwistRootCurveTrace
import Definitions.hex_e0.hex_f2.Def_WeilConjectures_CurveTrace_TwistRootCurveTraceComplement
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_b9.hex_ea.Def_WeilConjectures_Etale_CurvePic
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FiniteFields.Etale
open HomologicalComplex
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.Twist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (e : ℕ) (he : Nat.card k = p ^ e)
variable
  {C : Scheme.{0}} [IsIntegral C] (d : C ⟶ Spec (.of (AlgebraicClosure k)))
  [IsProper d] [SmoothOfRelativeDimension 1 d]
  (r : ℕ) (hr : 0 < r) (b : Aut C)
  (hb : b.hom ≫ d = d ≫ (WeilConjectures.CurveTrace.Twist.rootBaseAut (k := k) p e r).hom)
variable [CharP C.functionField p]
variable (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p) (ν : ℕ)
include hb

theorem WeilConjectures.CurveTrace.Twist.rootCurve_altTrace_eq_pic
    (T : letI := WeilConjectures.Etale.ffAlg d
      Pic0.torsion (AlgebraicClosure k) C.functionField (ℓ ^ (ν + 1)) →ₗ[ZMod (ℓ ^ (ν + 1))]
        Pic0.torsion (AlgebraicClosure k) C.functionField (ℓ ^ (ν + 1)))
    (hT : letI := WeilConjectures.Etale.ffAlg d
       ∀ (D : Divisor.degZero (K := AlgebraicClosure k) (F := C.functionField))
        (hD : Pic0.mk D ∈ Pic0.torsion (AlgebraicClosure k) C.functionField (ℓ ^ (ν + 1))),
        ((T ⟨Pic0.mk D, hD⟩ : Pic0.torsion _ _ (ℓ ^ (ν + 1))) : Pic0 _ _) =
          Pic0.mk ⟨Divisor.pushforwardAlong (WeilConjectures.CurveTrace.Twist.rootCurveLin p e d r b hb)
            (WeilConjectures.CurveTrace.Twist.rootCurve_lin_isIntegral p e d r b hb) D,
            Divisor.pushforwardAlong_mem_degZero _ _ D.2⟩) :
    letI := WeilConjectures.Etale.ffAlg d
    letI : ∀ q : ℤ, Module.Finite (ZMod (ℓ ^ (ν + 1))) ((WeilConjectures.CurveTrace.constantCurvePerfectComplex d (ℓ ^ (ν + 1))
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν)
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)).X q) := fun q =>
      haveI := WeilConjectures.CurveTrace.constantCurvePerfect_finite d (ℓ ^ (ν + 1))
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν)
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν) q
      Module.Finite.of_finite
    letI : ∀ q : ℤ, Module.Projective (ZMod (ℓ ^ (ν + 1))) ((WeilConjectures.CurveTrace.constantCurvePerfectComplex d (ℓ ^ (ν + 1))
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν)
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)).X q) := fun q =>
      WeilConjectures.CurveTrace.constantCurvePerfect_projective d _ _ _ q
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.constantCurvePerfectAction d (ℓ ^ (ν + 1))
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν)
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν) b.hom)) =
      1 + ((p ^ (e * r) : ℕ) : ZMod (ℓ ^ (ν + 1))) -
        LinearMap.trace (ZMod (ℓ ^ (ν + 1))) _ T := by sorry
