-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.fixedPointTrace_fibres_aux
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T17:10:22.991856+00:00
-- url     : https://prove2.me/submissions/3f305001-f488-4f5d-badc-4a895b76b254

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
import Mathlib.Algebra.Exact.Basic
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
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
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
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Functor.FullyFaithful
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
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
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
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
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
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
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
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_9f.hex_93.Def_FiniteFields_FiniteField_Extension
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_4d.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeCompact
import Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs
import Definitions.hex_1b.hex_50.Def_WeilConjectures_CurveTrace_TraceFormalism
import Definitions.hex_e6.hex_d0.Def_WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_17.hex_54.Thm_Algebra_IsStandardEtale_exists_isStandardEtale_tensorProduct_algEquiv_of_surjective
import Theorems.hex_6d.hex_62.Thm_Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_24.hex_4a.Thm_Algebra_Smooth_isIntegrallyClosed_of_isDomain
import Theorems.hex_9c.hex_48.Thm_Algebra_Smooth_of_isIntegrallyClosed_of_krullDimLE_one_of_perfectField
import Theorems.hex_eb.hex_74.Thm_Algebra_isReduced_tensorProduct_of_perfectField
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
import Theorems.hex_b0.hex_c3.Thm_AlgebraicGeometry_ProjSpace_isPullback_map
import Theorems.hex_16.hex_2e.Thm_AlgebraicGeometry_Scheme_Hom_exists_comp_eq_of_isIntegralHom_of_surjective
import Theorems.hex_e1.hex_f5.Thm_AlgebraicGeometry_Scheme_Modules_exists_projPresentation_of_iSup_eq_top
import Theorems.hex_d4.hex_8c.Thm_AlgebraicGeometry_Scheme_Pullback_isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
import Theorems.hex_a3.hex_31.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_eq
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
import Theorems.hex_15.hex_fb.Thm_AlgebraicGeometry_exists_isClosedImmersion_projSpace_pullback_of_isClosedImmersion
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
import Theorems.hex_62.hex_ae.Thm_FamousTheorems_four_lemma_7b
import Theorems.hex_de.hex_98.Thm_FiniteFields_zetaFunction_integral_presentation
import Theorems.hex_4d.hex_95.Thm_HenselianLocalRing_existsUnique_isRoot_map_residue_eq_of_isRoot_of_derivative_ne_zero
import Theorems.hex_b6.hex_2e.Thm_HenselianLocalRing_exists_algHom_lift_of_isSmoothAt
import Theorems.hex_9a.hex_74.Thm_IsIntegralClosure_finite_of_finiteType
import Theorems.hex_e2.hex_04.Thm_LinearIndependent_exists_det_submatrix_ne_zero
import Theorems.hex_1a.hex_3b.Thm_Module_Finite_of_isAdicComplete_of_isHausdorff_of_quotient
import Theorems.hex_3f.hex_d2.Thm_Module_Flat_exists_fg_subalgebra_flat_tensorProduct
import Theorems.hex_a5.hex_a9.Thm_Module_Flat_isOpen_setOf_flat_localization_atPrime
import Theorems.hex_7c.hex_2c.Thm_Module_Flat_of_forall_flat_quotient_pow_tensor_of_map_le_jacobson
import Theorems.hex_09.hex_9c.Thm_Module_exists_projective_complex_quasiIso_of_flat_complex
import Theorems.hex_52.hex_4d.Thm_Module_quasiIso_baseChange_of_quasiIso_of_flat
import Theorems.hex_60.hex_8a.Thm_MvPolynomial_exists_isStandardSmooth_algHom_isUnit_det_pderiv_basis_kaehlerDifferential
import Theorems.hex_57.hex_49.Thm_MvPolynomial_isStandardSmoothOfRelativeDimension_natCard
import Theorems.hex_d8.hex_2e.Thm_MvPowerSeries_isAdicComplete_maximalIdeal
import Theorems.hex_24.hex_f7.Thm_MvPowerSeries_mem_pow_span_X_of_coeff_eq_zero
import Theorems.hex_bb.hex_11.Thm_NeronModelInfra_finite_schemeHomOver_of_quasiCompact_of_locallyOfFiniteType_of_finite_field
import Theorems.hex_dc.hex_37.Thm_WeilConjectures_CurveTrace_CompactFrobenius_nativeOriginalCompactFrobenius_naturality
import Theorems.hex_f0.hex_de.Thm_WeilConjectures_TraceFormula_Additivity_perfectTrace_unique
import Theorems.hex_7b.hex_9e.Thm_WeilConjectures_TraceFormula_Glue_bijective_algebraMap_extension_one
import Theorems.hex_ae.hex_61.Thm_WeilConjectures_TraceFormula_Glue_compactTrace_point_endo
import Theorems.hex_0c.hex_f9.Thm_WeilConjectures_TraceFormula_Glue_finrank_extension_one_eq
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.Trace.pointFibreAdditiveFormalism

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

universe u v

section Algebra

variable {R : Type u} [Ring R] [HasDerivedCategory (ModuleCat.{v} R)]

theorem _root_.WeilConjectures.CurveTrace.Trace.hasDerivedTrace_derivedTrace {A : DerivedCategory (ModuleCat.{v} R)} {φ : A ⟶ A}
    (h : ∃ t, WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ t) : WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ (WeilConjectures.CurveTrace.Trace.derivedTrace A φ) := by
  classical
  rw [WeilConjectures.CurveTrace.Trace.derivedTrace, dif_pos h]
  exact h.choose_spec


theorem _root_.WeilConjectures.CurveTrace.Trace.HasDerivedTrace.of_iso {A B : DerivedCategory (ModuleCat.{v} R)} {φ : A ⟶ A} {ψ : B ⟶ B}
    (e : A ≅ B) (he : φ ≫ e.hom = e.hom ≫ ψ) {t : WeilConjectures.CurveTrace.TraceQuot (R := R)}
    (h : WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ t) : WeilConjectures.CurveTrace.Trace.HasDerivedTrace B ψ t := by
  obtain ⟨P, h₁, h₂, hP, e', c, hc, rfl⟩ := h
  refine ⟨P, h₁, h₂, hP, e' ≪≫ e, c, ?_, rfl⟩
  simp only [Iso.trans_hom, ← Category.assoc, hc]
  simp only [Category.assoc, he]

end Algebra

section Unique

variable {R : Type u} [Ring R]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat


theorem _root_.WeilConjectures.CurveTrace.Trace.HasDerivedTrace.unique {A : DerivedCategory (ModuleCat.{v} R)} {φ : A ⟶ A}
    {t t' : WeilConjectures.CurveTrace.TraceQuot (R := R)} (h : WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ t) (h' : WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ t') :
    t = t' := by
  obtain ⟨P, _, _, hP, e, c, hc, rfl⟩ := h
  obtain ⟨P', _, _, hP', e', c', hc', rfl⟩ := h'
  refine WeilConjectures.TraceFormula.Additivity.perfectTrace_unique hP hP' (e ≪≫ e'.symm) c c' ?_
  simp only [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, hc]
  simp only [Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, hc', Iso.inv_hom_id_assoc]

theorem _root_.WeilConjectures.CurveTrace.Trace.HasDerivedTrace.derivedTrace_eq {A : DerivedCategory (ModuleCat.{v} R)} {φ : A ⟶ A}
    {t : WeilConjectures.CurveTrace.TraceQuot (R := R)} (h : WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ t) : WeilConjectures.CurveTrace.Trace.derivedTrace A φ = t :=
  (WeilConjectures.CurveTrace.Trace.hasDerivedTrace_derivedTrace ⟨t, h⟩).unique h

end Unique

section Sheaves

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

end Sheaves

section Terms

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

end Terms

end WeilConjectures.CurveTrace.Trace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false


theorem _root_.WeilConjectures.CurveTrace.Trace.end_pow_comm {C : Type*} [Category C] {A B : C} (e : A ⟶ B) (f : End A) (g : End B)
    (h : f ≫ e = e ≫ g) (r : ℕ) : (f ^ r : End A) ≫ e = e ≫ (g ^ r : End B) := by
  induction r with
  | zero => simp only [pow_zero, End.one_def, Category.id_comp, Category.comp_id]
  | succ r ih =>
    rw [pow_succ', pow_succ', End.mul_def, End.mul_def, Category.assoc, h, ← Category.assoc, ih,
      Category.assoc]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section OnComplexGeneric

end OnComplexGeneric

section TotalPull

end TotalPull

section FrobTotal

open CategoryTheory.Abelian

end FrobTotal

end WeilConjectures.CurveTrace.Trace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

section Iso

variable {R : Type} [Ring R]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat


theorem _root_.WeilConjectures.CurveTrace.Trace.derivedTrace_eq_of_iso {A B : DerivedCategory (ModuleCat.{1} R)} {φ : A ⟶ A} {ψ : B ⟶ B}
    (e : A ≅ B) (he : φ ≫ e.hom = e.hom ≫ ψ) : WeilConjectures.CurveTrace.Trace.derivedTrace A φ = WeilConjectures.CurveTrace.Trace.derivedTrace B ψ := by
  classical
  have he' : ψ ≫ e.symm.hom = e.symm.hom ≫ φ := by
    rw [Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  by_cases h : ∃ t, WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ t
  · obtain ⟨t, ht⟩ := h
    rw [ht.derivedTrace_eq, (ht.of_iso e he).derivedTrace_eq]
  · have h' : ¬ ∃ t, WeilConjectures.CurveTrace.Trace.HasDerivedTrace B ψ t := fun ⟨t, ht⟩ ↦ h ⟨t, ht.of_iso e.symm he'⟩
    rw [WeilConjectures.CurveTrace.Trace.derivedTrace, WeilConjectures.CurveTrace.Trace.derivedTrace, dif_neg h, dif_neg h']

end Iso

variable (n : ℕ) [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section IsoK

variable {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

omit [NeZero n] in

theorem _root_.WeilConjectures.CurveTrace.Trace.compactFrobenius_iso_comm {K L : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)} (e : K ≅ L) (r : ℕ) :
    WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j K r ≫ (DerivedCategory.Plus.ι.mapIso
      ((WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedCompactSections (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).mapIso
        ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).mapIso e))).hom =
    (DerivedCategory.Plus.ι.mapIso
      ((WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedCompactSections (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).mapIso
        ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).mapIso e))).hom ≫
      WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j L r := by
  simp only [Functor.mapIso_hom, WeilConjectures.CurveTrace.Trace.compactFrobenius, ← Functor.map_comp]
  congr 1
  exact WeilConjectures.CurveTrace.Trace.end_pow_comm _ _ _ (WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius_naturality n p c j e.hom).symm r

theorem _root_.WeilConjectures.CurveTrace.Trace.compactTrace_eq_of_iso {K L : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)} (e : K ≅ L) (r : ℕ) :
    WeilConjectures.CurveTrace.Trace.compactTrace n p c j K r = WeilConjectures.CurveTrace.Trace.compactTrace n p c j L r :=
  WeilConjectures.CurveTrace.Trace.derivedTrace_eq_of_iso _ (WeilConjectures.CurveTrace.Trace.compactFrobenius_iso_comm n p c j e r)

end IsoK

section ExactDerived

universe u₁ u₂ u₃ v₁ v₂ v₃

variable {C : Type u₁} {D : Type u₂} {E : Type u₃} [CategoryTheory.Category.{v₁} C]
  [CategoryTheory.Category.{v₂} D] [CategoryTheory.Category.{v₃} E] [Abelian C] [Abelian D]
  [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

variable (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (H : C ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

end ExactDerived

section Triangle

variable {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

end Triangle

section OpenClosed

variable {X U U' Z Zb : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (j' : U' ⟶ U) [IsOpenImmersion j'] (iZ : Z ⟶ U) [IsClosedImmersion iZ]
  (cZ : Zb ⟶ Spec (.of κ)) (jZ : Z ⟶ Zb) [IsOpenImmersion jZ]

section Points

variable (r : ℕ) [NeZero r]


theorem _root_.WeilConjectures.CurveTrace.Trace.finite_ratPt [IsProper c] : Finite (WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p c jX r) := by
  have hfin := NeronModelInfra.finite_schemeHomOver_of_quasiCompact_of_locallyOfFiniteType_of_finite_field
    κ (FiniteField.Extension κ p r) X c
  let enc : WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p c jX r →
      NeronModelInfra.SchemeHomOver
        (Spec.map (CommRingCat.ofHom (algebraMap κ (FiniteField.Extension κ p r)))) c :=
    fun x ↦ ⟨x.1 ≫ jX, by rw [Category.assoc]; exact x.2⟩
  refine Finite.of_injective enc fun x y h ↦ Subtype.ext ?_
  have h' : x.1 ≫ jX = y.1 ≫ jX := congrArg Subtype.val h
  exact (cancel_mono jX).1 h'

end Points

end OpenClosed

section Terms

end Terms

section Sheaves

end Sheaves

end WeilConjectures.CurveTrace.Trace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section Field

variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Finite F] [CharP F p]

theorem _root_.WeilConjectures.TraceFormula.Glue.isIso_specMap_extension_one :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap F (FiniteField.Extension F p 1)))) := by
  have : IsIso (CommRingCat.ofHom (algebraMap F (FiniteField.Extension F p 1))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (WeilConjectures.TraceFormula.Glue.bijective_algebraMap_extension_one p F)
  infer_instance

end Field

variable (n : ℕ) [NeZero n] (p : ℕ) [Fact p.Prime]

section Endo

variable {G : Type} [Field G] [Finite G] [CharP G p]

end Endo


theorem _root_.WeilConjectures.TraceFormula.Glue.compactTrace_point_changeField_galois (M m : ℕ) (h : m = M)
    (φ : GaloisField p M →+* GaloisField p m)
    (L : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves (Spec (.of (GaloisField p M))) n)) :
    WeilConjectures.CurveTrace.Trace.compactTrace n p (𝟙 (Spec (.of (GaloisField p m)))) (𝟙 (Spec (.of (GaloisField p m))))
        ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (Spec.map (CommRingCat.ofHom φ))).obj L) 1 =
      WeilConjectures.CurveTrace.Trace.compactTrace n p (𝟙 (Spec (.of (GaloisField p M)))) (𝟙 (Spec (.of (GaloisField p M)))) L 1 := by
  subst h
  exact WeilConjectures.TraceFormula.Glue.compactTrace_point_endo n p φ L

variable {κ : Type} [Field κ] [Finite κ] [CharP κ p]

variable {X U P V Y : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (cY : Y ⟶ Spec (.of κ)) (jV : V ⟶ Y) [IsOpenImmersion jV]
  (j : U ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ V)

set_option linter.unusedSectionVars false in
theorem _root_.solution [IsProper c] [IsProper cY]
    (hcomp : j ≫ fbar ≫ jV ≫ cY = jX ≫ c)
    (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)) (r : ℕ) [NeZero r] :
    WeilConjectures.CurveTrace.Trace.fixedPointTrace n p c jX K r =
      ∑ᶠ y : WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p cY jV r,
        WeilConjectures.CurveTrace.Trace.fixedPointTrace n p (pullback.snd fbar y.1) (pullback.snd j (pullback.fst fbar y.1))
          ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (pullback.fst j (pullback.fst fbar y.1))).obj K) 1 := by
  classical
  let σ : Spec (.of (FiniteField.Extension (FiniteField.Extension κ p r) p 1)) ⟶
      Spec (.of (FiniteField.Extension κ p r)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (FiniteField.Extension κ p r)
      (FiniteField.Extension (FiniteField.Extension κ p r) p 1)))
  have : IsIso σ := WeilConjectures.TraceFormula.Glue.isIso_specMap_extension_one p _
  let π : WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p c jX r → WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p cY jV r := fun x ↦
    ⟨x.1 ≫ j ≫ fbar, by simp only [Category.assoc]; rw [hcomp]; exact x.2⟩
  -- la fibre de `π` en `y` est l'ensemble des points de `U_y`
  have hfibre : ∀ y : WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p cY jV r,
      ∃ e : {x // π x = y} ≃ WeilConjectures.CurveTrace.Trace.RatPt (κ := FiniteField.Extension κ p r) p (pullback.snd fbar y.1)
          (pullback.snd j (pullback.fst fbar y.1)) 1,
        ∀ x, (e x).1 ≫ pullback.fst j (pullback.fst fbar y.1) = σ ≫ x.1.1 := by
    intro y
    have hy1 : ∀ x : {x // π x = y}, y.1 = x.1.1 ≫ j ≫ fbar := fun x ↦
      (congrArg Subtype.val x.2).symm
    let fwdP : {x // π x = y} → (Spec (.of (FiniteField.Extension (FiniteField.Extension κ p r)
        p 1)) ⟶ pullback fbar y.1) := fun x ↦
      pullback.lift (σ ≫ x.1.1 ≫ j) σ (by rw [hy1 x]; simp only [Category.assoc])
    let fwd : {x // π x = y} → (Spec (.of (FiniteField.Extension (FiniteField.Extension κ p r)
        p 1)) ⟶ pullback j (pullback.fst fbar y.1)) := fun x ↦
      pullback.lift (σ ≫ x.1.1) (fwdP x) (by
        first
        | simp [fwdP]
        | (rw [Category.assoc]; exact (pullback.lift_fst _ _ _).symm))
    have hfwd : ∀ x, fwd x ≫ pullback.snd j (pullback.fst fbar y.1) ≫ pullback.snd fbar y.1 = σ :=
      fun x ↦ by
        first
        | simp [fwd, fwdP]
        | (simp only [fwd, fwdP]; rw [pullback.lift_snd_assoc, pullback.lift_snd])
    have hbwd : ∀ z : WeilConjectures.CurveTrace.Trace.RatPt (κ := FiniteField.Extension κ p r) p (pullback.snd fbar y.1)
        (pullback.snd j (pullback.fst fbar y.1)) 1,
        (inv σ ≫ z.1 ≫ pullback.fst j (pullback.fst fbar y.1)) ≫ j ≫ fbar = y.1 := by
      intro z
      have hz : z.1 ≫ pullback.snd j (pullback.fst fbar y.1) ≫ pullback.snd fbar y.1 = σ := z.2
      simp only [Category.assoc]
      rw [pullback.condition_assoc, pullback.condition, reassoc_of% hz, IsIso.inv_hom_id_assoc]
    let bwd : WeilConjectures.CurveTrace.Trace.RatPt (κ := FiniteField.Extension κ p r) p (pullback.snd fbar y.1)
        (pullback.snd j (pullback.fst fbar y.1)) 1 → {x // π x = y} := fun z ↦
      ⟨⟨inv σ ≫ z.1 ≫ pullback.fst j (pullback.fst fbar y.1), by
        rw [← hcomp]
        simp only [Category.assoc]
        rw [reassoc_of% (hbwd z)]
        exact y.2⟩, Subtype.ext (hbwd z)⟩
    refine ⟨⟨fun x ↦ ⟨fwd x, hfwd x⟩, bwd, fun x ↦ ?_, fun z ↦ ?_⟩, fun x ↦ ?_⟩
    · refine Subtype.ext (Subtype.ext ?_)
      change inv σ ≫ fwd x ≫ pullback.fst j (pullback.fst fbar y.1) = x.1.1
      first
      | simp [fwd]
      | (simp only [fwd]; rw [pullback.lift_fst, IsIso.inv_hom_id_assoc])
      | (simp [fwd]; exact pullback.lift_fst _ _ _)
    · have hz : z.1 ≫ pullback.snd j (pullback.fst fbar y.1) ≫ pullback.snd fbar y.1 = σ := z.2
      refine Subtype.ext ?_
      change fwd (bwd z) = z.1
      apply pullback.hom_ext
      · first
        | simp [fwd, bwd]
        | (simp only [fwd, bwd]; rw [pullback.lift_fst, IsIso.hom_inv_id_assoc])
        | (simp [fwd, bwd]; exact pullback.lift_fst _ _ _)
      · apply pullback.hom_ext
        · simp only [fwd, fwdP, bwd, pullback.lift_snd_assoc, pullback.lift_fst, Category.assoc,
            IsIso.hom_inv_id_assoc]
          rw [pullback.condition]
        · simp only [fwd, fwdP, pullback.lift_snd_assoc, pullback.lift_snd, Category.assoc]
          exact hz.symm
    · first
      | exact pullback.lift_fst _ _ _
      | simp [fwd]
  choose e he using hfibre
  -- termes locaux
  have hloc : ∀ y, ∀ x : {x // π x = y}, WeilConjectures.CurveTrace.Trace.localTrace n p c jX r K x.1 =
      WeilConjectures.CurveTrace.Trace.localTrace n p (pullback.snd fbar y.1) (pullback.snd j (pullback.fst fbar y.1)) 1
        ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (pullback.fst j (pullback.fst fbar y.1))).obj K) (e y x) := by
    intro y x
    rw [WeilConjectures.CurveTrace.Trace.localTrace, WeilConjectures.CurveTrace.Trace.localTrace]
    refine (calc
      _ = WeilConjectures.CurveTrace.Trace.compactTrace n p (𝟙 _) (𝟙 _)
          ((WeilConjectures.CurveTrace.Trace.pullbackPlus n ((e y x).1 ≫ pullback.fst j (pullback.fst fbar y.1))).obj K) 1 :=
        (WeilConjectures.CurveTrace.Trace.compactTrace_eq_of_iso n p _ _ (WeilConjectures.CurveTrace.Trace.pullbackPlusCompIso n _ (e y x).1 K) 1).symm
      _ = WeilConjectures.CurveTrace.Trace.compactTrace n p (𝟙 _) (𝟙 _) ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (σ ≫ x.1.1)).obj K) 1 := by
        rw [he y x]
      _ = WeilConjectures.CurveTrace.Trace.compactTrace n p (𝟙 _) (𝟙 _) ((WeilConjectures.CurveTrace.Trace.pullbackPlus n σ).obj ((WeilConjectures.CurveTrace.Trace.pullbackPlus n x.1.1).obj K)) 1 :=
        WeilConjectures.CurveTrace.Trace.compactTrace_eq_of_iso n p _ _ (WeilConjectures.CurveTrace.Trace.pullbackPlusCompIso n x.1.1 σ K) 1
      _ = _ := WeilConjectures.TraceFormula.Glue.compactTrace_point_changeField_galois n p
        (letI := ZMod.algebra κ p; Module.finrank (ZMod p) κ * r)
        (letI := ZMod.algebra (FiniteField.Extension κ p r) p
         Module.finrank (ZMod p) (FiniteField.Extension κ p r) * 1)
        (WeilConjectures.TraceFormula.Glue.finrank_extension_one_eq p r) _ _).symm
  -- sommation par fibres
  have := WeilConjectures.CurveTrace.Trace.finite_ratPt p c jX r
  letI := Fintype.ofFinite (WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p c jX r)
  have := WeilConjectures.CurveTrace.Trace.finite_ratPt p cY jV r
  letI := Fintype.ofFinite (WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p cY jV r)
  rw [WeilConjectures.CurveTrace.Trace.fixedPointTrace, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.sum_fiberwise Finset.univ π]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have : Finite (WeilConjectures.CurveTrace.Trace.RatPt (κ := FiniteField.Extension κ p r) p (pullback.snd fbar y.1)
      (pullback.snd j (pullback.fst fbar y.1)) 1) := Finite.of_equiv _ (e y)
  letI := Fintype.ofFinite (WeilConjectures.CurveTrace.Trace.RatPt (κ := FiniteField.Extension κ p r) p (pullback.snd fbar y.1)
      (pullback.snd j (pullback.fst fbar y.1)) 1)
  rw [Finset.sum_subtype _ (p := fun x ↦ π x = y) (fun x ↦ by simp), WeilConjectures.CurveTrace.Trace.fixedPointTrace,
    finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv (e y) _ _ (hloc y)

end WeilConjectures.TraceFormula.Glue

end

end
