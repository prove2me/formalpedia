-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.Curve.monodromy_frame_hasDerivedTrace_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T18:04:49.064993+00:00
-- url     : https://prove2.me/submissions/04801e13-3fa1-44fc-80cc-26f1bea3c4f4

import Mathlib
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Algebra.Tower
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
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Subgroup.Basic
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
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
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
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Opposite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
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
import Mathlib.AlgebraicGeometry.Morphisms.Separated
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
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Iso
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
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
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
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.FunctionField
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Minimal
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.QuotSMulTop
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
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_a8.hex_8d.Def_WeilConjectures_CurveTrace_LccFrameCanonicalCoefficient
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_b8.hex_30.Def_WeilConjectures_CurveTrace_LccFrameDualFunctionals
import Definitions.hex_e6.hex_d7.Def_WeilConjectures_CurveTrace_LccFrameFiniteMonodromy
import Definitions.hex_8d.hex_b5.Def_WeilConjectures_CurveTrace_LccFrameMonodromyCoefficient
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_e4.hex_6f.Def_WeilConjectures_CurveTrace_PerfectBalancedCoefficientChange
import Definitions.hex_48.hex_c5.Def_WeilConjectures_CurveTrace_PerfectBalancedComplex
import Definitions.hex_df.hex_7f.Def_WeilConjectures_CurveTrace_PerfectBalancedTrace
import Definitions.hex_30.hex_6a.Def_WeilConjectures_CurveTrace_PerfectCanonicalDual
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_72.hex_e2.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameDerivedHeavy
import Definitions.hex_82.hex_67.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameModel
import Definitions.hex_b5.hex_7e.Def_WeilConjectures_CurveTrace_PerfectDescendedFrobeniusPowers
import Definitions.hex_05.hex_42.Def_WeilConjectures_CurveTrace_PerfectDescendedLccTensor
import Definitions.hex_2f.hex_22.Def_WeilConjectures_CurveTrace_PerfectDescendedPowerTrace
import Definitions.hex_5b.hex_32.Def_WeilConjectures_CurveTrace_PerfectDescendedTensor
import Definitions.hex_48.hex_d8.Def_WeilConjectures_CurveTrace_PerfectFlatStalks
import Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules
import Definitions.hex_81.hex_38.Def_WeilConjectures_CurveTrace_PerfectGroupRingOpposite
import Definitions.hex_4d.hex_e7.Def_WeilConjectures_CurveTrace_PerfectLccMonodromyTensor
import Definitions.hex_52.hex_a3.Def_WeilConjectures_CurveTrace_PerfectScalarQuotientCoordinate
import Definitions.hex_f7.hex_e6.Def_WeilConjectures_CurveTrace_PerfectScalarQuotientDualBasis
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
import Definitions.hex_e0.hex_c4.Def_WeilConjectures_CurveTrace_PerfectTraceQuotMap
import Definitions.hex_ce.hex_9e.Def_WeilConjectures_CurveTrace_TraceCurveRegular
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_6d.hex_62.Thm_Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_9d.hex_b0.Thm_AlgebraicCurve_CurveModel_eq_genusFF_of_forall_ell_sub_ell_eq
import Theorems.hex_c1.hex_2a.Thm_AlgebraicCurve_CurveModel_nonempty_of_perfectField
import Theorems.hex_05.hex_7a.Thm_AlgebraicCurve_DivisorialWeilPairingData_pair_semilinearSmul
import Theorems.hex_38.hex_74.Thm_AlgebraicCurve_DivisorialWeilPairingData_perfect_of_divisible_coprime_of_isAlgClosed
import Theorems.hex_94.hex_1a.Thm_AlgebraicCurve_Pic0_exists_jacobianPack_of_isAlgClosed
import Theorems.hex_f5.hex_76.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq_of_charP
import Theorems.hex_6f.hex_ce.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq_of_jacobianPack_of_natCast_ne_zero
import Theorems.hex_f1.hex_1c.Thm_AlgebraicCurve_Pic0_finite_and_card_torsion_le_of_natCast_ne_zero
import Theorems.hex_27.hex_22.Thm_AlgebraicCurve_Pic0_natCard_torsion_pow_eq_pow_two_mul_genusFF_mul_of_forall_pow_eq_self
import Theorems.hex_b8.hex_20.Thm_AlgebraicCurve_Pic0_natCard_torsion_prime_eq_pow_two_mul_genusFF_of_natCast_ne_zero
import Theorems.hex_55.hex_b8.Thm_AlgebraicCurve_Pic0_nonempty_divisorialWeilPairingData_of_isAlgClosed
import Theorems.hex_cf.hex_36.Thm_AlgebraicCurve_Pic0_trace_pow_torsion_eq_of_pushforwardAlong
import Theorems.hex_af.hex_8b.Thm_AlgebraicCurve_eq_of_range_stalk_eq
import Theorems.hex_ce.hex_2e.Thm_AlgebraicCurve_essFiniteType_functionField
import Theorems.hex_6f.hex_b6.Thm_AlgebraicCurve_exists_closedPoint_range_stalk_eq
import Theorems.hex_3a.hex_95.Thm_AlgebraicCurve_exists_finiteDimensional_isSeparable_adjoin_of_constantFieldExtension_of_isAlgClosed
import Theorems.hex_b8.hex_eb.Thm_AlgebraicCurve_exists_isCurveOver_adjoin_range_eq_top_apply_algEquiv_eq_pow_of_pow_eq_one
import Theorems.hex_6d.hex_ac.Thm_AlgebraicCurve_exists_place_range_stalk_eq
import Theorems.hex_9a.hex_04.Thm_AlgebraicCurve_exists_transcendental_isSeparable_of_finrank_kaehlerDifferential_eq_one
import Theorems.hex_0c.hex_be.Thm_AlgebraicCurve_finite_compl_of_isOpen
import Theorems.hex_af.hex_36.Thm_AlgebraicCurve_finite_fixedPoints_restrictAlong_iterate_and_natCard_eq_sum_divisors
import Theorems.hex_99.hex_ca.Thm_AlgebraicCurve_genusFF_eq_of_algEquiv
import Theorems.hex_d5.hex_b5.Thm_AlgebraicCurve_isCurveOver_iff_exists_transcendental_finiteDimensional
import Theorems.hex_2a.hex_07.Thm_AlgebraicCurve_isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
import Theorems.hex_ce.hex_10.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_isSeparable
import Theorems.hex_88.hex_38.Thm_AlgebraicGeometry_Etale_exists_opens_etale_isPullback_of_isClosedImmersion
import Theorems.hex_90.hex_96.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import Theorems.hex_dd.hex_24.Thm_AlgebraicGeometry_IsProper_descendsAlong_surjective_inf_flat_inf_quasiCompact
import Theorems.hex_16.hex_2e.Thm_AlgebraicGeometry_Scheme_Hom_exists_comp_eq_of_isIntegralHom_of_surjective
import Theorems.hex_d4.hex_8c.Thm_AlgebraicGeometry_Scheme_Pullback_isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
import Theorems.hex_3c.hex_4d.Thm_AlgebraicGeometry_SmoothProperCurve_exists_curveModel_iso_pullback_germToFunctionField_eq_of_isAlgClosed
import Theorems.hex_09.hex_e5.Thm_AlgebraicGeometry_SmoothProperCurve_exists_curveModel_riemannRoch_of_isAlgClosed
import Theorems.hex_e9.hex_79.Thm_AlgebraicGeometry_SmoothProperCurve_exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover
import Theorems.hex_51.hex_8a.Thm_AlgebraicGeometry_Smooth_isDomain_and_isIntegrallyClosed_stalk
import Theorems.hex_bc.hex_c7.Thm_AlgebraicGeometry_UniversallyInjective_of_forall_isAlgClosed_points_eq
import Theorems.hex_7f.hex_12.Thm_AlgebraicGeometry_exists_algHom_tensorProduct_functionField_pullback_injective_isFractionRing
import Theorems.hex_f9.hex_0b.Thm_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk
import Theorems.hex_e8.hex_cc.Thm_AlgebraicGeometry_exists_etale_isPullback_forall_existsUnique_comp_eq_of_isNilpotent
import Theorems.hex_08.hex_e2.Thm_AlgebraicGeometry_exists_fg_subalgebra_forall_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
import Theorems.hex_7f.hex_0a.Thm_AlgebraicGeometry_exists_fg_subalgebra_isAffine_pullback_of_isAffine_pullback
import Theorems.hex_f8.hex_f0.Thm_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_locallyOfFinitePresentation
import Theorems.hex_0d.hex_0e.Thm_AlgebraicGeometry_exists_frobenius_over_zmodp
import Theorems.hex_6f.hex_95.Thm_AlgebraicGeometry_exists_isClopen_preimage_eq_of_isProper_of_henselianLocalRing
import Theorems.hex_90.hex_09.Thm_AlgebraicGeometry_exists_isFinite_of_forall_isFinite_isPullback_of_isProper_of_isAdicComplete
import Theorems.hex_fd.hex_9e.Thm_AlgebraicGeometry_exists_ker_stalkMap_eq_span_and_maximalIdeal_eq_of_section_of_smoothOfRelativeDimension_one
import Theorems.hex_5e.hex_6b.Thm_AlgebraicGeometry_exists_section_comp_eq_of_smooth_of_henselianLocalRing
import Theorems.hex_8d.hex_c5.Thm_AlgebraicGeometry_exists_section_of_isFinite_of_etale_of_isProper_of_henselianLocalRing_of_isNoetherianRing
import Theorems.hex_0e.hex_c3.Thm_AlgebraicGeometry_finite_appTop_of_isProper_of_isNoetherianRing
import Theorems.hex_11.hex_18.Thm_AlgebraicGeometry_geometricallyConnected_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected_pullback_snd
import Theorems.hex_c1.hex_9d.Thm_AlgebraicGeometry_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_7c.hex_dc.Thm_AlgebraicGeometry_geometricallyIrreducible_iff_bijective_appTop_of_isProper_of_smooth
import Theorems.hex_38.hex_a3.Thm_AlgebraicGeometry_isAffine_of_isClosedImmersion_of_isNilpotent_ker
import Theorems.hex_ed.hex_3f.Thm_AlgebraicGeometry_isClosedImmersion_and_isProper_and_smooth_of_isPullback_specMap_of_surjective_of_isNilpotent_ker
import Theorems.hex_49.hex_44.Thm_AlgebraicGeometry_isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk
import Theorems.hex_9b.hex_20.Thm_AlgebraicGeometry_isIntegral_of_smoothOfRelativeDimension_one_of_geometricallyIntegral
import Theorems.hex_17.hex_c4.Thm_AlgebraicGeometry_isIso_of_isIso_pullback_closedFibre_of_isFinite_of_etale_of_isProper
import Theorems.hex_07.hex_d1.Thm_AlgebraicGeometry_isOpenImmersion_and_isClosedImmersion_of_comp_eq_id
import Theorems.hex_2d.hex_a5.Thm_AlgebraicGeometry_isOpenImmersion_of_etale_of_universallyInjective
import Theorems.hex_77.hex_46.Thm_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat
import Theorems.hex_a6.hex_0d.Thm_AlgebraicGeometry_isReduced_of_smooth_of_field
import Theorems.hex_4d.hex_95.Thm_HenselianLocalRing_existsUnique_isRoot_map_residue_eq_of_isRoot_of_derivative_ne_zero
import Theorems.hex_b6.hex_2e.Thm_HenselianLocalRing_exists_algHom_lift_of_isSmoothAt
import Theorems.hex_e2.hex_04.Thm_LinearIndependent_exists_det_submatrix_ne_zero
import Theorems.hex_3f.hex_d2.Thm_Module_Flat_exists_fg_subalgebra_flat_tensorProduct
import Theorems.hex_a5.hex_a9.Thm_Module_Flat_isOpen_setOf_flat_localization_atPrime
import Theorems.hex_7c.hex_2c.Thm_Module_Flat_of_forall_flat_quotient_pow_tensor_of_map_le_jacobson
import Theorems.hex_60.hex_8a.Thm_MvPolynomial_exists_isStandardSmooth_algHom_isUnit_det_pderiv_basis_kaehlerDifferential
import Theorems.hex_57.hex_49.Thm_MvPolynomial_isStandardSmoothOfRelativeDimension_natCard
import Theorems.hex_d8.hex_2e.Thm_MvPowerSeries_isAdicComplete_maximalIdeal
import Theorems.hex_24.hex_f7.Thm_MvPowerSeries_mem_pow_span_X_of_coeff_eq_zero
import Theorems.hex_bb.hex_11.Thm_NeronModelInfra_finite_schemeHomOver_of_quasiCompact_of_locallyOfFiniteType_of_finite_field
import Theorems.hex_95.hex_aa.Thm_WeilConjectures_CurveTrace_Balanced_hsTrace_tensorEnd
import Theorems.hex_8c.hex_23.Thm_WeilConjectures_CurveTrace_Balanced_tensorComplex_isBounded
import Theorems.hex_4f.hex_54.Thm_WeilConjectures_CurveTrace_FiniteFrameCover_coefficient_flat_of_flatStalks
import Theorems.hex_35.hex_51.Thm_WeilConjectures_CurveTrace_FrameShriek_exists_perfect_descended_regular
import Theorems.hex_94.hex_a7.Thm_WeilConjectures_CurveTrace_Trace_Curve_regular_frame_trace_eq_zero
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffTower
attribute [local instance] WeilConjectures.CurveTrace.Balanced.leftCoeff
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.monodromyCoeffModule
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.rightFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.rightProjective
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.tensorFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.tensorProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.perfectGroupRingOppositeRingHomInvPair
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.perfectGroupRingOppositeRingHomInvPairSymm
attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffTower
attribute [local instance] WeilConjectures.CurveTrace.Trace.Curve.termFinite
attribute [local instance] WeilConjectures.CurveTrace.Trace.Curve.termModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.Trace.Curve.termProjective

section

noncomputable section

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {R : Type*} [Ring R]

variable {C D : CochainComplex (ModuleCat R) ℤ}

lemma _root_.WeilConjectures.CurveTrace.hsTrace_of_subsingleton {M : Type*} [AddCommGroup M] [Module R M] [Subsingleton M]
    [Module.Finite R M] [Module.Projective R M] (f : M →ₗ[R] M) : WeilConjectures.CurveTrace.hsTrace f = 0 := by
  rw [show f = 0 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _, WeilConjectures.CurveTrace.hsTrace_zero]

variable [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)]

lemma _root_.WeilConjectures.CurveTrace.altTrace_eq_sum (φ : C ⟶ C) (S : Finset ℤ) (hS : ∀ n ∉ S, Subsingleton (C.X n)) :
    WeilConjectures.CurveTrace.altTrace φ = ∑ n ∈ S, (n.negOnePow : ℤ) • WeilConjectures.CurveTrace.degTrace φ n := by
  refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
  by_contra h
  have := hS n h
  exact hn (show (n.negOnePow : ℤ) • WeilConjectures.CurveTrace.degTrace φ n = 0 by
    rw [WeilConjectures.CurveTrace.degTrace, WeilConjectures.CurveTrace.hsTrace_of_subsingleton (M := C.X n), smul_zero])

section Additivity

end Additivity

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace.Balanced

variable (k A N : Type) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup N] [Module k N] [Module A N]

variable {C D : CochainComplex (ModuleCat Aᵐᵒᵖ) ℤ}
  [∀ i, Module.Projective Aᵐᵒᵖ (C.X i)] [∀ i, Module.Projective Aᵐᵒᵖ (D.X i)]

variable [IsScalarTower k A N] [Module.Finite k N] [Module.Projective k N]
  [∀ i, Module.Finite Aᵐᵒᵖ (C.X i)] [∀ i, Module.Finite Aᵐᵒᵖ (D.X i)]

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule WeilConjectures.CurveTrace.Balanced.coeffTower

lemma _root_.WeilConjectures.CurveTrace.Balanced.degTrace_tensorMap (φ : C ⟶ C) (i : ℤ) :
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.degTrace (WeilConjectures.CurveTrace.Balanced.tensorMap k A N φ) i) =
      WeilConjectures.CurveTrace.Balanced.coefficientCharacter k A N (WeilConjectures.CurveTrace.degTrace φ i) := by
  exact WeilConjectures.CurveTrace.Balanced.hsTrace_tensorEnd (k := k) (N := N) (φ.f i).hom


theorem _root_.WeilConjectures.CurveTrace.Balanced.altTrace_tensorMap (φ : C ⟶ C) (hC : WeilConjectures.CurveTrace.IsBounded C) :
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.Balanced.tensorMap k A N φ)) =
      WeilConjectures.CurveTrace.Balanced.coefficientCharacter k A N (WeilConjectures.CurveTrace.altTrace φ) := by
  obtain ⟨S, hS⟩ := hC
  obtain ⟨T, hT⟩ := WeilConjectures.CurveTrace.Balanced.tensorComplex_isBounded k A N (C := C) ⟨S, hS⟩
  have hSU : ∀ i ∉ S ∪ T, Subsingleton (C.X i) :=
    fun i hi => hS i (fun h => hi (Finset.mem_union_left T h))
  have hTU : ∀ i ∉ S ∪ T, Subsingleton ((WeilConjectures.CurveTrace.Balanced.tensorComplex k A N C).X i) :=
    fun i hi => hT i (fun h => hi (Finset.mem_union_right S h))
  rw [WeilConjectures.CurveTrace.altTrace_eq_sum φ (S ∪ T) hSU,
    WeilConjectures.CurveTrace.altTrace_eq_sum (WeilConjectures.CurveTrace.Balanced.tensorMap k A N φ) (S ∪ T) hTU]
  simp only [map_sum, map_zsmul, WeilConjectures.CurveTrace.Balanced.degTrace_tensorMap]

end WeilConjectures.CurveTrace.Balanced

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_support (i : ℤ) (hi : i < 0 ∨ 2 < i) :
    IsZero ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn).X i) :=
  (WeilConjectures.CurveTrace.FrameShriek.exists_perfect_descended_regular c U R n hn).choose_spec.2.2.2 i hi

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

end WeilConjectures.CurveTrace.FrameShriek

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffModule WeilConjectures.CurveTrace.TensorHom.coeffTower
  WeilConjectures.CurveTrace.Balanced.coeffModule WeilConjectures.CurveTrace.Balanced.coeffTower

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.descendedRight_bounded : WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.FrameShriek.descendedRightModel c U R n hn) := by
  refine ⟨{0, 1, 2}, fun i hi => ?_⟩
  apply ModuleCat.subsingleton_of_isZero
  exact (WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M)).map_isZero
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_support c U R n hn i (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      omega))

section Coefficient

variable (N : Type) [AddCommGroup N] [Module (ZMod n) N]
  [Module (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) N] [IsScalarTower (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) N]

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientTensor_bounded : WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientTensor c U R n hn N) :=
  WeilConjectures.CurveTrace.Balanced.tensorComplex_isBounded (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) N
    (WeilConjectures.CurveTrace.FrameShriek.descendedRight_bounded c U R n hn)

end Coefficient

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

end WeilConjectures.CurveTrace.FrameShriek

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} (U : X.Opens) [Nonempty U.toScheme]
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type} [AddCommGroup M] [Finite M]
  (R : WeilConjectures.CurveTrace.FiniteFrameCover L M) (n : ℕ) [NeZero n] (hL : n • 𝟙 L = 0)
  (hp : letI := R.coefficientModule hL; Module.Projective (ZMod n) M)

attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffModule WeilConjectures.CurveTrace.TensorHom.coeffTower
  WeilConjectures.CurveTrace.Balanced.coeffModule WeilConjectures.CurveTrace.Balanced.coeffTower

local instance _root_.WeilConjectures.CurveTrace.FrameShriek.monodromyCoeffTower : IsScalarTower (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)
    (WeilConjectures.CurveTrace.FiniteFrameCover.monodromyCoefficient R n hL) :=
  WeilConjectures.CurveTrace.TensorHom.coeffTower (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M) _

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

end WeilConjectures.CurveTrace.FrameShriek

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.monodromyCoeffTower
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FrameShriek

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_bounded : WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn) := by
  refine ⟨{0, 1, 2}, fun i hi => ?_⟩
  exact ModuleCat.subsingleton_of_isZero (WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_support c U R n hn i (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    omega))

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule WeilConjectures.CurveTrace.Balanced.coeffTower

end WeilConjectures.CurveTrace.FrameShriek

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.monodromyCoeffTower
noncomputable section

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace.Balanced

variable (k A N : Type) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup N] [Module k N] [Module A N]
  {C : CochainComplex (ModuleCat Aᵐᵒᵖ) ℤ}

theorem _root_.WeilConjectures.CurveTrace.Balanced.tensorMap_pow (φ : End C) (r : ℕ) :
    WeilConjectures.CurveTrace.Balanced.tensorMap k A N (φ ^ r) = (End.of (WeilConjectures.CurveTrace.Balanced.tensorMap k A N φ)) ^ r :=
  (((WeilConjectures.CurveTrace.Balanced.tensorFunctor k A N).mapHomologicalComplex (ComplexShape.up ℤ)).mapEnd C).map_pow φ r

variable [IsScalarTower k A N] [Module.Finite k N] [Module.Projective k N]
  [∀ i, Module.Finite Aᵐᵒᵖ (C.X i)] [∀ i, Module.Projective Aᵐᵒᵖ (C.X i)]

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule WeilConjectures.CurveTrace.Balanced.coeffTower

theorem _root_.WeilConjectures.CurveTrace.Balanced.altTrace_tensorMap_pow (φ : End C) (hC : WeilConjectures.CurveTrace.IsBounded C) (r : ℕ) :
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.altTrace ((End.of (WeilConjectures.CurveTrace.Balanced.tensorMap k A N φ)) ^ r)) =
      WeilConjectures.CurveTrace.Balanced.coefficientCharacter k A N (WeilConjectures.CurveTrace.altTrace (φ ^ r)) := by
  rw [← WeilConjectures.CurveTrace.Balanced.tensorMap_pow k A N φ r]
  exact WeilConjectures.CurveTrace.Balanced.altTrace_tensorMap k A N (φ ^ r) hC

end WeilConjectures.CurveTrace.Balanced

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.monodromyCoeffTower
noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FrameShriek

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
  (p : ℕ) [Fact p.Prime] [CharP k p]

variable (N : Type) [AddCommGroup N] [Module (ZMod n) N]
  [Module (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) N] [IsScalarTower (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) N]
  [Module.Finite (ZMod n) N] [Module.Projective (ZMod n) N]

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule WeilConjectures.CurveTrace.Balanced.coeffTower

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientPowerTrace_eq (r : ℕ) :
    WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientPowerTrace c U R n hn p N r =
      WeilConjectures.CurveTrace.Balanced.coefficientCharacter (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) N
        (WeilConjectures.CurveTrace.FrameShriek.descendedRegularPowerTrace c U R n hn p r) := by
  exact WeilConjectures.CurveTrace.Balanced.altTrace_tensorMap_pow (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) N
    (WeilConjectures.CurveTrace.FrameShriek.descendedRightFrobenius c U R n hn p) (WeilConjectures.CurveTrace.FrameShriek.descendedRight_bounded c U R n hn) r

end WeilConjectures.CurveTrace.FrameShriek

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.monodromyCoeffTower
noncomputable section

namespace WeilConjectures.CurveTrace.ScalarQuotientTrace

variable {R S M N : Type*} [Ring R] [Ring S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  (δ : R →+* S) (hδ : Function.Surjective δ)
  (u : M →ₛₗ[δ] N) (hu : Function.Surjective u)
  (m : ℕ) (hm : (m : S) = 0)
  (hker : ∀ x, u x = 0 → ∃ y : M, m • y = x)

include hδ hu m hm hker in
theorem _root_.WeilConjectures.CurveTrace.ScalarQuotientTrace.hsTrace_quotient [Module.Finite R M] [Module.Projective R M]
    [Module.Finite S N] [Module.Projective S N]
    (f : M →ₗ[R] M) (g : N →ₗ[S] N) (hfg : ∀ x, u (f x) = g (u x)) :
    WeilConjectures.CurveTrace.traceQuotMap δ (WeilConjectures.CurveTrace.hsTrace f) = WeilConjectures.CurveTrace.hsTrace g := by
  let b := WeilConjectures.CurveTrace.SomeDualBasis.ofFiniteProjective (R := R) (M := M)
  rw [WeilConjectures.CurveTrace.hsTrace_eq_of_dualBasis b.toDualBasis,
    WeilConjectures.CurveTrace.hsTrace_eq_of_dualBasis (WeilConjectures.CurveTrace.ScalarQuotientTrace.reducedDualBasis δ hδ u hu m hm hker b.toDualBasis)]
  simp only [WeilConjectures.CurveTrace.DualBasis.trace, WeilConjectures.CurveTrace.DualBasis.rawTrace, WeilConjectures.CurveTrace.traceQuotMap_mk, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg WeilConjectures.CurveTrace.traceQuotMk
  dsimp only [WeilConjectures.CurveTrace.ScalarQuotientTrace.reducedDualBasis]
  rw [← hfg, WeilConjectures.CurveTrace.ScalarQuotientTrace.coordinate_apply]

end WeilConjectures.CurveTrace.ScalarQuotientTrace

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.monodromyCoeffTower
noncomputable section

open CategoryTheory MulOpposite

namespace WeilConjectures.CurveTrace.GroupRingOpposite

variable (R : Type) [CommRing R] (G : Type) [Group G]

variable (P : ModuleCat.{1} (MonoidAlgebra R G)) [Finite P]
  [Module.Projective (MonoidAlgebra R G) P]

local instance _root_.WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceSourceFinite : Module.Finite (MonoidAlgebra R G) P := Module.Finite.of_finite

local instance _root_.WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetFinite : Finite ((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).obj P) := WeilConjectures.CurveTrace.GroupRingOpposite.finite_right R G P

local instance _root_.WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetModuleFinite :
    Module.Finite (MonoidAlgebra R G)ᵐᵒᵖ ((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).obj P) := Module.Finite.of_finite

local instance _root_.WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetProjective :
    Module.Projective (MonoidAlgebra R G)ᵐᵒᵖ ((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).obj P) := WeilConjectures.CurveTrace.GroupRingOpposite.projective_right R G P

theorem _root_.WeilConjectures.CurveTrace.GroupRingOpposite.hsTrace_rightFunctor (f : End P) :
    WeilConjectures.CurveTrace.traceQuotMap (WeilConjectures.CurveTrace.GroupRingOpposite.antipode R G).symm.toRingHom (WeilConjectures.CurveTrace.hsTrace f.hom) =
      WeilConjectures.CurveTrace.hsTrace (((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).map f).hom) := by
  let e := WeilConjectures.CurveTrace.GroupRingOpposite.rightEquiv R G P
  apply WeilConjectures.CurveTrace.ScalarQuotientTrace.hsTrace_quotient (WeilConjectures.CurveTrace.GroupRingOpposite.antipode R G).symm.toRingHom
    (WeilConjectures.CurveTrace.GroupRingOpposite.antipode R G).symm.surjective e.toLinearMap e.surjective 0 (by simp)
    (fun x hx => ⟨0, by
      have hx0 : x = 0 := e.injective (hx.trans e.map_zero.symm)
      simpa only [zero_nsmul] using hx0.symm⟩)
  intro x
  rfl

end WeilConjectures.CurveTrace.GroupRingOpposite

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.monodromyCoeffTower
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetProjective
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace.GroupRingOpposite

variable (R : Type) [CommRing R] (G : Type) [Group G]
  (K : CochainComplex (ModuleCat.{1} (MonoidAlgebra R G)) ℤ)
  [∀ q, Finite (K.X q)] [∀ q, Module.Projective (MonoidAlgebra R G) (K.X q)]

local instance _root_.WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceSourceFinite (q : ℤ) :
    Module.Finite (MonoidAlgebra R G) (K.X q) := Module.Finite.of_finite

local instance _root_.WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetFinite (q : ℤ) :
    Finite ((((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X q) :=
  WeilConjectures.CurveTrace.GroupRingOpposite.finite_right R G (K.X q)

local instance _root_.WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetModuleFinite (q : ℤ) :
    Module.Finite (MonoidAlgebra R G)ᵐᵒᵖ
      ((((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X q) := Module.Finite.of_finite

local instance _root_.WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetProjective (q : ℤ) :
    Module.Projective (MonoidAlgebra R G)ᵐᵒᵖ
      ((((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X q) :=
  WeilConjectures.CurveTrace.GroupRingOpposite.projective_right R G (K.X q)

theorem _root_.WeilConjectures.CurveTrace.GroupRingOpposite.degreeTrace_rightFunctor (φ : End K) (q : ℤ) :
    WeilConjectures.CurveTrace.traceQuotMap (WeilConjectures.CurveTrace.GroupRingOpposite.antipode R G).symm.toRingHom (WeilConjectures.CurveTrace.degTrace φ q) =
      WeilConjectures.CurveTrace.degTrace (((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) q :=
  WeilConjectures.CurveTrace.GroupRingOpposite.hsTrace_rightFunctor R G (K.X q) (φ.f q)

theorem _root_.WeilConjectures.CurveTrace.GroupRingOpposite.altTrace_rightFunctor (hK : WeilConjectures.CurveTrace.IsBounded K) (φ : End K) :
    WeilConjectures.CurveTrace.traceQuotMap (WeilConjectures.CurveTrace.GroupRingOpposite.antipode R G).symm.toRingHom (WeilConjectures.CurveTrace.altTrace φ) =
      WeilConjectures.CurveTrace.altTrace (((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  obtain ⟨S, hS⟩ := hK
  have hT (q : ℤ) (hq : q ∉ S) :
      Subsingleton ((((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X q) :=
    ModuleCat.subsingleton_of_isZero ((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).map_isZero
      ((ModuleCat.isZero_iff_subsingleton).2 (hS q hq)))
  rw [WeilConjectures.CurveTrace.altTrace_eq_sum φ S hS,
    WeilConjectures.CurveTrace.altTrace_eq_sum (((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) S hT]
  simp only [map_sum, map_zsmul, WeilConjectures.CurveTrace.GroupRingOpposite.degreeTrace_rightFunctor]

theorem _root_.WeilConjectures.CurveTrace.GroupRingOpposite.altTrace_rightFunctor_pow (hK : WeilConjectures.CurveTrace.IsBounded K) (φ : End K) (r : ℕ) :
    WeilConjectures.CurveTrace.traceQuotMap (WeilConjectures.CurveTrace.GroupRingOpposite.antipode R G).symm.toRingHom (WeilConjectures.CurveTrace.altTrace (φ ^ r)) =
      WeilConjectures.CurveTrace.altTrace ((End.of (((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).mapHomologicalComplex (ComplexShape.up ℤ)).map φ)) ^ r) := by
  have hp : ((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).mapHomologicalComplex (ComplexShape.up ℤ)).map (φ ^ r) =
      (End.of (((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).mapHomologicalComplex (ComplexShape.up ℤ)).map φ)) ^ r :=
    (((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).mapHomologicalComplex (ComplexShape.up ℤ)).mapEnd K).map_pow φ r
  exact (WeilConjectures.CurveTrace.GroupRingOpposite.altTrace_rightFunctor R G K hK (φ ^ r)).trans (congrArg WeilConjectures.CurveTrace.altTrace hp)

end WeilConjectures.CurveTrace.GroupRingOpposite

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.monodromyCoeffTower
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetProjective
noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace.FiniteFrameCover

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [Nonempty X] {L : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hL : n • 𝟙 L = 0)


theorem _root_.WeilConjectures.CurveTrace.FiniteFrameCover.coefficient_projective_of_flatStalks (hflat : WeilConjectures.CurveTrace.FlatStalks L n hL) :
    let := R.coefficientModule hL
    Module.Projective (ZMod n) M := by
  let := R.coefficientModule hL
  let := WeilConjectures.CurveTrace.FiniteFrameCover.coefficient_flat_of_flatStalks R n hL hflat
  let : Module.Finite (ZMod n) M := Module.Finite.of_finite
  let : Module.FinitePresentation (ZMod n) M :=
    (Module.finitePresentation_iff_finite (ZMod n) M).2 inferInstance
  exact Module.Flat.projective_of_finitePresentation

end WeilConjectures.CurveTrace.FiniteFrameCover

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.monodromyCoeffTower
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetProjective
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace.Curve

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {κ : Type} [Field κ] [Finite κ] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of κ)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c] (U : X.Opens)
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type}
  [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)


theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.regular_right_frame_trace_eq_zero
    (n : ℕ) [NeZero n] (hn : (n : κ) ≠ 0)
    (p : ℕ) [Fact p.Prime] [CharP κ p] (hcop : n.Coprime p)
    (r : ℕ) [NeZero r] (hempty : IsEmpty (WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p c U.ι r)) :
    WeilConjectures.CurveTrace.FrameShriek.descendedRegularPowerTrace c U R n hn p r = 0 := by
  have h := WeilConjectures.CurveTrace.GroupRingOpposite.altTrace_rightFunctor_pow (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M)
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn)
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_bounded c U R n hn)
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectFrobenius c U R n hn p) r
  rw [WeilConjectures.CurveTrace.Trace.Curve.regular_frame_trace_eq_zero c U R n hn p hcop r hempty, map_zero] at h
  exact h.symm

end WeilConjectures.CurveTrace.Trace.Curve

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.monodromyCoeffTower
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetProjective
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace.Curve

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {κ : Type} [Field κ] [Finite κ] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of κ)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c] (U : X.Opens)
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type}
  [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : κ) ≠ 0)
  (p : ℕ) [Fact p.Prime] [CharP κ p]
  (N : Type) [AddCommGroup N] [Module (ZMod n) N]
  [Module (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) N]
  [IsScalarTower (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) N]
  [Module.Finite (ZMod n) N] [Module.Projective (ZMod n) N]

local instance _root_.WeilConjectures.CurveTrace.Trace.Curve.tensorTermFinite (q : ℤ) :
    Module.Finite (ZMod n) ((WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientTensor c U R n hn N).X q) :=
  (WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientTensor_finite_projective c U R n hn N q).1

local instance _root_.WeilConjectures.CurveTrace.Trace.Curve.tensorTermProjective (q : ℤ) :
    Module.Projective (ZMod n) ((WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientTensor c U R n hn N).X q) :=
  (WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientTensor_finite_projective c U R n hn N q).2


theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.coefficient_frame_trace_eq_zero
    (hcop : n.Coprime p) (r : ℕ) [NeZero r]
    (hempty : IsEmpty (WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p c U.ι r)) :
    WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientPowerTrace c U R n hn p N r = 0 := by
  rw [WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientPowerTrace_eq,
    WeilConjectures.CurveTrace.Trace.Curve.regular_right_frame_trace_eq_zero c U R n hn p hcop r hempty, map_zero]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat


theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.coefficient_frame_hasDerivedTrace_zero
    (hcop : n.Coprime p) (r : ℕ) [NeZero r]
    (hempty : IsEmpty (WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p c U.ι r)) :
    WeilConjectures.CurveTrace.Trace.HasDerivedTrace
      (DerivedCategory.Q.obj (WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientTensor c U R n hn N))
      (DerivedCategory.Q.map (WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientTensorFrobenius c U R n hn p N ^ r))
      0 := by
  refine ⟨WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientTensor c U R n hn N,
    inferInstance, inferInstance,
    WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientTensor_bounded c U R n hn N,
    Iso.refl _, WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientTensorFrobenius c U R n hn p N ^ r, ?_, ?_⟩
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · apply WeilConjectures.CurveTrace.traceQuotAddEquiv.injective
    change WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientPowerTrace c U R n hn p N r = WeilConjectures.CurveTrace.traceQuotAddEquiv 0
    rw [WeilConjectures.CurveTrace.Trace.Curve.coefficient_frame_trace_eq_zero c U R n hn p N hcop r hempty, map_zero]

end WeilConjectures.CurveTrace.Trace.Curve

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.monodromyCoeffTower
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.Trace.Curve.tensorTermFinite
attribute [local instance] WeilConjectures.CurveTrace.Trace.Curve.tensorTermProjective
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace.Curve

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {κ : Type} [Field κ] [Finite κ] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of κ)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c] (U : X.Opens) [Nonempty U.toScheme]
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type}
  [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hL : n • 𝟙 L = 0) (hn : (n : κ) ≠ 0)
  (p : ℕ) [Fact p.Prime] [CharP κ p]


theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.monodromy_frobenius_eq :
    WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensorFrobenius c U R n hL hn p =
      WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientTensorFrobenius c U R n hn p
        (WeilConjectures.CurveTrace.FiniteFrameCover.monodromyCoefficient R n hL) := by
  unfold WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensorFrobenius
  rw [Iso.inv_comp_eq]
  exact (NatTrans.mapHomologicalComplex
    (WeilConjectures.CurveTrace.Balanced.coefficientChangeIso (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)
      (WeilConjectures.CurveTrace.FiniteFrameCover.finiteMonodromyCoefficientIso R n hL).symm).hom
    (ComplexShape.up ℤ)).naturality (WeilConjectures.CurveTrace.FrameShriek.descendedRightFrobenius c U R n hn p)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

theorem _root_.solution
    (hflat : WeilConjectures.CurveTrace.FlatStalks L n hL) (hcop : n.Coprime p)
    (r : ℕ) [NeZero r] (hempty : IsEmpty (WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p c U.ι r)) :
    WeilConjectures.CurveTrace.Trace.HasDerivedTrace (DerivedCategory.Q.obj
      (WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensorModel c U R n hL hn))
      (DerivedCategory.Q.map (WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensorFrobenius c U R n hL hn p ^ r))
      0 := by
  letI := R.coefficientModule hL
  letI : Module.Projective (ZMod n) M :=
    WeilConjectures.CurveTrace.FiniteFrameCover.coefficient_projective_of_flatStalks R n hL hflat
  let N := WeilConjectures.CurveTrace.FiniteFrameCover.monodromyCoefficient R n hL
  let e : N ≃+ M := AddEquiv.refl M
  let e' : N ≃ₗ[ZMod n] M :=
    { toAddEquiv := e, map_smul' := ZMod.map_smul e.toAddMonoidHom }
  letI : Module.Projective (ZMod n) N := Module.Projective.of_equiv' e'.symm
  letI : Finite N := Finite.of_equiv M e.symm.toEquiv
  letI : Module.Finite (ZMod n) N := Module.Finite.of_finite
  rw [WeilConjectures.CurveTrace.Trace.Curve.monodromy_frobenius_eq c U R n hL hn p]
  exact WeilConjectures.CurveTrace.Trace.Curve.coefficient_frame_hasDerivedTrace_zero c U R n hn p N hcop r hempty

end WeilConjectures.CurveTrace.Trace.Curve

end

end
