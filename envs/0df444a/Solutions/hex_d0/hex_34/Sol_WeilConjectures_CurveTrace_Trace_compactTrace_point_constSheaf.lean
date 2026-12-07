-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.compactTrace_point_constSheaf
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T17:25:01.072001+00:00
-- url     : https://prove2.me/submissions/3d80c49f-56a9-426e-9cb0-3dfca237c832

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
import Mathlib.Algebra.Exact.Basic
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
import Mathlib.CategoryTheory.Category.Basic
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
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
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
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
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
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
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
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_87.hex_f5.Def_WeilConjectures_CurveTrace_HomotopyFunctorFactors
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_4f.hex_85.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModel
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_f0.hex_2e.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantTraceCount
import Definitions.hex_0a.hex_05.Def_WeilConjectures_CurveTrace_PerfectFinitePointDescendedFrobenius
import Definitions.hex_52.hex_91.Def_WeilConjectures_CurveTrace_PerfectFinitePointModules
import Definitions.hex_16.hex_eb.Def_WeilConjectures_CurveTrace_PerfectFinitePointPermutation
import Definitions.hex_b3.hex_9d.Def_WeilConjectures_CurveTrace_PerfectFinitePointSemilinearModules
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_4d.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeCompact
import Definitions.hex_53.hex_03.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeInjectives
import Definitions.hex_85.hex_1d.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSections
import Definitions.hex_18.hex_04.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeShriek
import Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
import Definitions.hex_06.hex_7c.Def_WeilConjectures_CurveTrace_TraceCoefficientDescent
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs
import Definitions.hex_b0.hex_5e.Def_WeilConjectures_CurveTrace_TraceDerivedSectionsPullback
import Definitions.hex_1b.hex_50.Def_WeilConjectures_CurveTrace_TraceFormalism
import Definitions.hex_23.hex_30.Def_WeilConjectures_CurveTrace_TraceFrobeniusCompactAction
import Definitions.hex_e6.hex_d0.Def_WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen
import Definitions.hex_76.hex_8a.Def_WeilConjectures_CurveTrace_TraceGodement
import Definitions.hex_f0.hex_7d.Def_WeilConjectures_CurveTrace_TraceGodementTotalBase
import Definitions.hex_55.hex_c2.Def_WeilConjectures_CurveTrace_TracePoint
import Definitions.hex_1d.hex_b7.Def_WeilConjectures_CurveTrace_TracePointAux
import Definitions.hex_70.hex_14.Def_WeilConjectures_CurveTrace_TracePointAuxHeavy
import Definitions.hex_18.hex_86.Def_WeilConjectures_CurveTrace_TracePointDerivedSections
import Definitions.hex_30.hex_21.Def_WeilConjectures_CurveTrace_TracePointDerivedSectionsHeavy
import Definitions.hex_db.hex_52.Def_WeilConjectures_CurveTrace_TracePullbackHomotopyPlus
import Definitions.hex_0d.hex_fc.Def_WeilConjectures_CurveTrace_TraceSectionsPullback
import Definitions.hex_9c.hex_5f.Def_WeilConjectures_CurveTrace_TraceShriekBaseChange
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_a4.hex_53.Def_WeilConjectures_TraceFormula_GlueConst
import Definitions.hex_00.hex_e6.Def_WeilConjectures_TraceFormula_NoetherFixedFrob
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
import Theorems.hex_94.hex_1a.Thm_AlgebraicCurve_Pic0_exists_jacobianPack_of_isAlgClosed
import Theorems.hex_f5.hex_76.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq_of_charP
import Theorems.hex_6f.hex_ce.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq_of_jacobianPack_of_natCast_ne_zero
import Theorems.hex_f1.hex_1c.Thm_AlgebraicCurve_Pic0_finite_and_card_torsion_le_of_natCast_ne_zero
import Theorems.hex_27.hex_22.Thm_AlgebraicCurve_Pic0_natCard_torsion_pow_eq_pow_two_mul_genusFF_mul_of_forall_pow_eq_self
import Theorems.hex_b8.hex_20.Thm_AlgebraicCurve_Pic0_natCard_torsion_prime_eq_pow_two_mul_genusFF_of_natCast_ne_zero
import Theorems.hex_af.hex_8b.Thm_AlgebraicCurve_eq_of_range_stalk_eq
import Theorems.hex_ce.hex_2e.Thm_AlgebraicCurve_essFiniteType_functionField
import Theorems.hex_6f.hex_b6.Thm_AlgebraicCurve_exists_closedPoint_range_stalk_eq
import Theorems.hex_6d.hex_ac.Thm_AlgebraicCurve_exists_place_range_stalk_eq
import Theorems.hex_0c.hex_be.Thm_AlgebraicCurve_finite_compl_of_isOpen
import Theorems.hex_99.hex_ca.Thm_AlgebraicCurve_genusFF_eq_of_algEquiv
import Theorems.hex_2a.hex_07.Thm_AlgebraicCurve_isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
import Theorems.hex_88.hex_38.Thm_AlgebraicGeometry_Etale_exists_opens_etale_isPullback_of_isClosedImmersion
import Theorems.hex_90.hex_96.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import Theorems.hex_dd.hex_24.Thm_AlgebraicGeometry_IsProper_descendsAlong_surjective_inf_flat_inf_quasiCompact
import Theorems.hex_b0.hex_c3.Thm_AlgebraicGeometry_ProjSpace_isPullback_map
import Theorems.hex_16.hex_2e.Thm_AlgebraicGeometry_Scheme_Hom_exists_comp_eq_of_isIntegralHom_of_surjective
import Theorems.hex_e1.hex_f5.Thm_AlgebraicGeometry_Scheme_Modules_exists_projPresentation_of_iSup_eq_top
import Theorems.hex_d4.hex_8c.Thm_AlgebraicGeometry_Scheme_Pullback_isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
import Theorems.hex_a3.hex_31.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_eq
import Theorems.hex_09.hex_e5.Thm_AlgebraicGeometry_SmoothProperCurve_exists_curveModel_riemannRoch_of_isAlgClosed
import Theorems.hex_e9.hex_79.Thm_AlgebraicGeometry_SmoothProperCurve_exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover
import Theorems.hex_51.hex_8a.Thm_AlgebraicGeometry_Smooth_isDomain_and_isIntegrallyClosed_stalk
import Theorems.hex_bc.hex_c7.Thm_AlgebraicGeometry_UniversallyInjective_of_forall_isAlgClosed_points_eq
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
import Theorems.hex_3e.hex_20.Thm_WeilConjectures_CurveTrace_Trace_hsTrace_sectionPullback_iso
import Theorems.hex_0d.hex_62.Thm_WeilConjectures_CurveTrace_Trace_hsTrace_sectionsPullback
import Theorems.hex_a8.hex_13.Thm_WeilConjectures_CurveTrace_Trace_levelBeta_const_gen
import Theorems.hex_80.hex_bb.Thm_WeilConjectures_CurveTrace_Trace_nativeFrobenius_acyclic
import Theorems.hex_f4.hex_d0.Thm_WeilConjectures_CurveTrace_Trace_pointStrictFrobenius_f
import Theorems.hex_70.hex_8b.Thm_WeilConjectures_CurveTrace_Trace_totalFrobBeta_onComplex
import Theorems.hex_44.hex_1a.Thm_WeilConjectures_CurveTrace_constantPointCanonicalFixedStalkEnd_eq_id
import Theorems.hex_49.hex_8d.Thm_WeilConjectures_CurveTrace_finitePointConstantPullbackTrace_fixed_count
import Theorems.hex_f0.hex_de.Thm_WeilConjectures_TraceFormula_Additivity_perfectTrace_unique
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.Trace.pointSectionsUnitIsIsoFrob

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

set_option autoImplicit false

namespace WeilConjectures.CurveTrace

variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] [Module.Finite R M] [Module.Projective R M]
  [Module.Finite R N] [Module.Projective R N]

theorem _root_.WeilConjectures.CurveTrace.hsTrace_id_equiv (e : M ≃ₗ[R] N) :
    WeilConjectures.CurveTrace.hsTrace (LinearMap.id : M →ₗ[R] M) = WeilConjectures.CurveTrace.hsTrace (LinearMap.id : N →ₗ[R] N) := by
  calc
    _ = WeilConjectures.CurveTrace.hsTrace ((e.toLinearMap.comp LinearMap.id).comp e.symm.toLinearMap) :=
      (WeilConjectures.CurveTrace.hsTrace_conj e LinearMap.id).symm
    _ = _ := congrArg WeilConjectures.CurveTrace.hsTrace (by ext x; exact e.apply_symm_apply x)

theorem _root_.WeilConjectures.CurveTrace.hsTrace_id_ring (R : Type*) [Ring R] :
    WeilConjectures.CurveTrace.hsTrace (LinearMap.id : R →ₗ[R] R) = WeilConjectures.CurveTrace.traceQuotMk (1 : R) := by
  let b : WeilConjectures.CurveTrace.DualBasis Unit (R := R) (M := R) :=
    { base := fun _ => 1, coord := fun _ => LinearMap.id,
      sum_coord := fun m => by simp [smul_eq_mul] }
  rw [WeilConjectures.CurveTrace.hsTrace_eq_of_dualBasis b, WeilConjectures.CurveTrace.DualBasis.trace, WeilConjectures.CurveTrace.DualBasis.rawTrace]
  simp [b]

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

universe u v

section Algebra

variable {R : Type u} [Ring R] [HasDerivedCategory (ModuleCat.{v} R)]

theorem _root_.WeilConjectures.CurveTrace.Trace.hasDerivedTrace_derivedTrace {A : DerivedCategory (ModuleCat.{v} R)} {φ : A ⟶ A}
    (h : ∃ t, WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ t) : WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ (WeilConjectures.CurveTrace.Trace.derivedTrace A φ) := by
  classical
  rw [WeilConjectures.CurveTrace.Trace.derivedTrace, dif_pos h]
  exact h.choose_spec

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

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section OnComplexGeneric

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

end OnComplexGeneric

section TotalPull

variable {Y : Scheme.{0}} (σ : Y ⟶ Y) [IsIso σ]

end TotalPull

section FrobTotal

open CategoryTheory.Abelian


theorem _root_.WeilConjectures.CurveTrace.Trace.nativeOriginalCompactFrobenius_eq (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) (m : ℤ)
    [P.IsStrictlyGE m] :
    WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius n p c j (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩) =
      (WeilConjectures.CurveTrace.CompactFrobenius.nativeDerivedSectionsPullbackIso n (inv (WeilConjectures.Etale.tauSigma p c))).hom.app
          ((WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedShriekPlus (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).obj
            ((WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j))).obj
              (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩))) ≫
        (WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedGlobalSections (WeilConjectures.Etale.geom c) n).map (WeilConjectures.CurveTrace.Trace.totalFrobBeta n p c j P m) := by
  simp only [WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius, WeilConjectures.CurveTrace.CompactFrobenius.compactActionFromCoefficient,
    WeilConjectures.CurveTrace.CompactFrobenius.nativeCompactSectionsPullbackIso, WeilConjectures.CurveTrace.Trace.totalFrobBeta, WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedCompactSections, Iso.trans_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.id_comp, Category.comp_id, Category.assoc,
    Functor.map_comp, Functor.comp_map, Iso.app_hom, Iso.symm_hom]

end FrobTotal

end WeilConjectures.CurveTrace.Trace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves WeilConjectures.Etale.hasDerivedCategoryModuleCat

section FrobTotal

open CategoryTheory.Abelian

section DescGeneric

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (F : A ⥤ B) (E : B ⥤ B) [F.Additive] [E.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  (δ : F ⋙ E ≅ F)

include δ

end DescGeneric

section TotalGeneric

variable {A A' B : Type*} [Category* A] [Category* A'] [Category* B] [Abelian A] [Abelian A']
  [Abelian B] [HasDerivedCategory A] [HasDerivedCategory A'] [HasDerivedCategory B]
  (Fq : A ⥤ A') (E : A' ⥤ A') (S : A' ⥤ B) (G : B ⥤ B)
  [Fq.Additive] [E.Additive] [S.Additive] [G.Additive]
  [PreservesFiniteLimits Fq] [PreservesFiniteColimits Fq]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (δ : Fq ⋙ E ≅ Fq) (β : S ⋙ G ≅ E ⋙ S)

include δ β

end TotalGeneric


@[reassoc]
lemma _root_.WeilConjectures.CurveTrace.Trace.plusQh_quotientCompQhIso {K L : CochainComplex.Plus (ModuleCat.{1} (ZMod n))} (g : K ⟶ L) :
    DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map g)) ≫
      (DerivedCategory.quotientCompQhIso (ModuleCat.{1} (ZMod n))).hom.app L.obj =
    (DerivedCategory.quotientCompQhIso (ModuleCat.{1} (ZMod n))).hom.app K.obj ≫
      DerivedCategory.Q.map g.hom := by
  change DerivedCategory.Qh.map ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map g.hom) ≫
      (DerivedCategory.quotientCompQhIso _).hom.app L.obj = _
  rw [DerivedCategory.quotientCompQhIso_hom_naturality]

end FrobTotal

end WeilConjectures.CurveTrace.Trace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open WeilConjectures.CurveTrace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section Frobenius

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) [IsFinite c] (j : U ⟶ X) [IsOpenImmersion j]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

set_option maxHeartbeats 400000 in

theorem _root_.WeilConjectures.CurveTrace.Trace.pointFrobenius_strict (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m] :
    WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius n p c j (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩) ≫
        (WeilConjectures.CurveTrace.Trace.acyclicVia n (WeilConjectures.CurveTrace.Trace.shriekPullResolutionIso n c j P m)).hom =
      (WeilConjectures.CurveTrace.Trace.acyclicVia n (WeilConjectures.CurveTrace.Trace.shriekPullResolutionIso n c j P m)).hom ≫
        DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map
          (WeilConjectures.CurveTrace.Trace.pointStrictFrobenius n p c j P m)) := by
  haveI : IsFinite (WeilConjectures.Etale.geomToSpec c) := inferInstance
  haveI := WeilConjectures.CurveTrace.Trace.pointSections_unit_isIso n (WeilConjectures.Etale.geomToSpec c) (WeilConjectures.CurveTrace.Trace.shriekPullPlus n c j P m)
  haveI := WeilConjectures.CurveTrace.Trace.pointSections_unit_isIso n (WeilConjectures.Etale.geomToSpec c)
    ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (inv (WeilConjectures.Etale.tauSigma p c))).mapCochainComplexPlus.obj
      (WeilConjectures.CurveTrace.Trace.shriekPullPlus n c j P m))
  rw [WeilConjectures.CurveTrace.Trace.nativeOriginalCompactFrobenius_eq n p c j P m]
  refine WeilConjectures.CurveTrace.Trace.nativeFrobenius_acyclic n (inv (WeilConjectures.Etale.tauSigma p c)) (WeilConjectures.CurveTrace.Trace.shriekPullResolutionIso n c j P m)
    (WeilConjectures.CurveTrace.Trace.shriekPullBetaPlus n p c j P m) (WeilConjectures.CurveTrace.Trace.totalFrobBeta n p c j P m) ?_
  rw [WeilConjectures.CurveTrace.Trace.totalFrobBeta_onComplex n p c j P m, Iso.hom_inv_id_app_assoc]

theorem _root_.WeilConjectures.CurveTrace.Trace.pointCompactSectionsIso_frobenius (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) (m : ℤ)
    [P.IsStrictlyGE m] :
    WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩) 1 ≫
        (WeilConjectures.CurveTrace.Trace.pointCompactSectionsIso n c j P m).hom =
      (WeilConjectures.CurveTrace.Trace.pointCompactSectionsIso n c j P m).hom ≫
        DerivedCategory.Q.map (WeilConjectures.CurveTrace.Trace.pointStrictFrobenius n p c j P m).hom := by
  rw [WeilConjectures.CurveTrace.Trace.compactFrobenius, pow_one]
  simp only [WeilConjectures.CurveTrace.Trace.pointCompactSectionsIso, Iso.trans_hom, Functor.mapIso_hom, WeilConjectures.CurveTrace.functorHomotopyPlusIso_hom,
    CategoryTheory.Functor.map_id, Category.comp_id, Iso.app_hom, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc, WeilConjectures.CurveTrace.Trace.pointFrobenius_strict, Functor.map_comp_assoc,
    WeilConjectures.CurveTrace.Trace.plusQh_quotientCompQhIso n]


theorem _root_.WeilConjectures.CurveTrace.Trace.point_hasDerivedTrace (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
    [hf : ∀ q, Module.Finite (ZMod n) (((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n).mapCochainComplexPlus.obj
      (WeilConjectures.CurveTrace.Trace.shriekPullPlus n c j P m)).obj.X q)]
    [hp : ∀ q, Module.Projective (ZMod n) (((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n).mapCochainComplexPlus.obj
      (WeilConjectures.CurveTrace.Trace.shriekPullPlus n c j P m)).obj.X q)]
    (hb : WeilConjectures.CurveTrace.IsBounded ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n).mapCochainComplexPlus.obj
      (WeilConjectures.CurveTrace.Trace.shriekPullPlus n c j P m)).obj) :
    WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c j (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩))
      (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩) 1)
      (WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.Trace.pointStrictFrobenius n p c j P m).hom) := by
  refine ⟨_, hf, hp, hb, (WeilConjectures.CurveTrace.Trace.pointCompactSectionsIso n c j P m).symm,
    (WeilConjectures.CurveTrace.Trace.pointStrictFrobenius n p c j P m).hom, ?_, rfl⟩
  rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (WeilConjectures.CurveTrace.Trace.pointCompactSectionsIso_frobenius n p c j P m).symm

end Frobenius

section FrobeniusPow

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

end FrobeniusPow

section StalkGeneral

end StalkGeneral

end WeilConjectures.CurveTrace.Trace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

variable (n : ℕ) [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

section ClaudePointStrict

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) [IsFinite c] (j : U ⟶ X) [IsOpenImmersion j]


theorem _root_.WeilConjectures.CurveTrace.Trace.hsTrace_pointStrictFrobenius_f (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) (m : ℤ)
    [P.IsStrictlyGE m] (q : ℤ)
    [Module.Finite (ZMod n) ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j (P.X q)))]
    [Module.Projective (ZMod n) ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j (P.X q)))]
    [Module.Finite (ZMod n) (WeilConjectures.CurveTrace.finitePointSectionsModule
      ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j (P.X q))) n
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed (WeilConjectures.Etale.geom c) n (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j (P.X q))))]
    [Module.Projective (ZMod n) (WeilConjectures.CurveTrace.finitePointSectionsModule
      ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j (P.X q))) n
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed (WeilConjectures.Etale.geom c) n (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j (P.X q))))] :
    WeilConjectures.CurveTrace.hsTrace (M := (WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j (P.X q)))
        ((WeilConjectures.CurveTrace.Trace.pointStrictFrobenius n p c j P m).hom.f q).hom =
      WeilConjectures.CurveTrace.hsTrace (WeilConjectures.CurveTrace.finitePointSectionPullbackLinear (asIso (inv (WeilConjectures.Etale.tauSigma p c)))
        ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j (P.X q)))
        ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j (P.X q))) n
        (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed (WeilConjectures.Etale.geom c) n (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j (P.X q)))
        (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed (WeilConjectures.Etale.geom c) n (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j (P.X q)))
        (WeilConjectures.CurveTrace.Trace.betaAb n (inv (WeilConjectures.Etale.tauSigma p c)) ((WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c j).app (P.X q)))) := by
  have e := WeilConjectures.CurveTrace.Trace.pointStrictFrobenius_f n p c j P m q
  refine Eq.trans (congrArg (fun ψ : (WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j (P.X q)) ⟶
      (WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j (P.X q)) => WeilConjectures.CurveTrace.hsTrace ψ.hom) e) ?_
  exact WeilConjectures.CurveTrace.Trace.hsTrace_sectionsPullback n (inv (WeilConjectures.Etale.tauSigma p c)) (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j (P.X q))
    ((WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c j).app (P.X q))


theorem _root_.WeilConjectures.CurveTrace.Trace.betaAb_shriekPullBeta_naturality {Z Z' : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n} (w : Z ⟶ Z') :
    (FiniteFields.Etale.smallEtalePullback (inv (WeilConjectures.Etale.tauSigma p c))).map ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).map
        ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).map
          ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).map w))) ≫
      WeilConjectures.CurveTrace.Trace.betaAb n (inv (WeilConjectures.Etale.tauSigma p c)) ((WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c j).app Z') =
    WeilConjectures.CurveTrace.Trace.betaAb n (inv (WeilConjectures.Etale.tauSigma p c)) ((WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c j).app Z) ≫
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).map ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).map
        ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).map w)) := by
  have h1 := (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n (inv (WeilConjectures.Etale.tauSigma p c))).inv.naturality
    ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).map
      ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).map w))
  have h2 := (WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c j).naturality w
  simp only [Functor.comp_map] at h1 h2
  unfold WeilConjectures.CurveTrace.Trace.betaAb
  rw [reassoc_of% h1, ← Functor.map_comp, h2, Functor.map_comp, Category.assoc]
  rfl


theorem _root_.WeilConjectures.CurveTrace.Trace.betaAb_shriekPullBeta_iso {Z Z' : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n} (e : Z ≅ Z') :
    (FiniteFields.Etale.smallEtalePullback (inv (WeilConjectures.Etale.tauSigma p c))).map ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).mapIso
        ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).mapIso
          ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).mapIso e))).inv ≫
      WeilConjectures.CurveTrace.Trace.betaAb n (inv (WeilConjectures.Etale.tauSigma p c)) ((WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c j).app Z) ≫
      ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).mapIso ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).mapIso
          ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).mapIso e))).hom =
    WeilConjectures.CurveTrace.Trace.betaAb n (inv (WeilConjectures.Etale.tauSigma p c)) ((WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c j).app Z') := by
  have hD := WeilConjectures.CurveTrace.Trace.betaAb_shriekPullBeta_naturality n p c j e.hom
  have hU : ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).mapIso ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).mapIso
      ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).mapIso e))).hom =
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).map ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).map
        ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).map e.hom)) := rfl
  rw [hU, ← hD]
  exact Iso.map_inv_hom_id_assoc _ _ _

end ClaudePointStrict

section ClaudeSectionIso

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

end ClaudeSectionIso

section ClaudeLevelConst

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

omit [NeZero n] in

theorem _root_.WeilConjectures.CurveTrace.Trace.levelBeta_eq_shriekPullBeta {k : Type} [Field k] [Finite k] [CharP k p] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) :
    WeilConjectures.TraceFormula.Glue.levelBeta n p f = (WeilConjectures.CurveTrace.Trace.shriekPullBeta n p f (𝟙 X)).app (WeilConjectures.CurveTrace.Trace.constSheaf n X) := by
  rw [WeilConjectures.CurveTrace.Trace.shriekPullBeta_app]
  rfl

end ClaudeLevelConst

section ClaudePointConst

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false


theorem _root_.WeilConjectures.CurveTrace.Trace.card_fixedPoints_point (κ' : Type) [Field κ'] [Finite κ']
    (σ : WeilConjectures.Etale.FibPt (WeilConjectures.Etale.geomToSpec (𝟙 (Spec (.of κ')))) (𝟙 (Spec (.of (AlgebraicClosure κ')))) ≃
      WeilConjectures.Etale.FibPt (WeilConjectures.Etale.geomToSpec (𝟙 (Spec (.of κ')))) (𝟙 (Spec (.of (AlgebraicClosure κ'))))) :
    Nat.card (Function.fixedPoints σ) = 1 := by
  haveI := WeilConjectures.CurveTrace.Trace.fibPt_point_subsingleton κ'
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,
    ⟨⟨(WeilConjectures.CurveTrace.Trace.fibPt_point_nonempty κ').some, Function.mem_fixedPoints.mpr (Subsingleton.elim _ _)⟩⟩⟩

set_option maxHeartbeats 400000 in
theorem _root_.solution {κ' : Type} [Field κ'] [Finite κ'] [CharP κ' p] :
    WeilConjectures.CurveTrace.Trace.compactTrace n p (𝟙 (Spec (.of κ'))) (𝟙 (Spec (.of κ')))
      (WeilConjectures.CurveTrace.Trace.plusOf n (WeilConjectures.CurveTrace.Trace.pointConstComplex n (Spec (.of κ'))) 0) 1 = WeilConjectures.CurveTrace.traceQuotMk 1 := by
  haveI : IsFinite (𝟙 (Spec (.of κ'))) := inferInstance
  haveI : IsFinite (WeilConjectures.Etale.geomToSpec (𝟙 (Spec (.of κ')))) := inferInstance
  -- l'identification `κ₀` de (E″) et son transport au terme de degré `0`
  obtain ⟨κ₀, hκ₀⟩ := WeilConjectures.CurveTrace.Trace.levelBeta_const_gen n p (𝟙 (Spec (.of κ')))
  rw [WeilConjectures.CurveTrace.Trace.levelBeta_eq_shriekPullBeta] at hκ₀
  let e₀ : (WeilConjectures.CurveTrace.Trace.pointConstComplex n (Spec (.of κ'))).X 0 ≅ WeilConjectures.CurveTrace.Trace.constSheaf n (Spec (.of κ')) :=
    HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (WeilConjectures.CurveTrace.Trace.constSheaf n (Spec (.of κ')))
  let u₀ : (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom (𝟙 (Spec (.of κ')))) n).obj
      (WeilConjectures.CurveTrace.Trace.shriekPullTerm n (𝟙 (Spec (.of κ'))) (𝟙 (Spec (.of κ')))
        ((WeilConjectures.CurveTrace.Trace.pointConstComplex n (Spec (.of κ'))).X 0)) ≅
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom (𝟙 (Spec (.of κ')))) n).obj (WeilConjectures.TraceFormula.Glue.levelSheaf n (𝟙 (Spec (.of κ')))) :=
    (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom (𝟙 (Spec (.of κ')))) n).mapIso
      ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion (𝟙 (Spec (.of κ'))) (𝟙 (Spec (.of κ')))) n).mapIso
        ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection (𝟙 (Spec (.of κ')))
          (𝟙 (Spec (.of κ'))))).mapIso e₀))
  -- finitude et projectivité des sections, par l'identification au constant
  haveI hC₁ := WeilConjectures.CurveTrace.finitePointConstantSections_moduleFinite (WeilConjectures.Etale.geomToSpec (𝟙 (Spec (.of κ'))))
    (WeilConjectures.Etale.const (WeilConjectures.Etale.geom (𝟙 (Spec (.of κ')))) (AddCommGrpCat.of (WeilConjectures.CurveTrace.Trace.levelModule n))) n
    (WeilConjectures.CurveTrace.constantModuleKilled n (WeilConjectures.CurveTrace.Trace.levelModule n) _) (WeilConjectures.CurveTrace.Trace.levelModule n) (Iso.refl _)
  haveI hC₂ := WeilConjectures.CurveTrace.finitePointConstantSections_moduleProjective (WeilConjectures.Etale.geomToSpec (𝟙 (Spec (.of κ'))))
    (WeilConjectures.Etale.const (WeilConjectures.Etale.geom (𝟙 (Spec (.of κ')))) (AddCommGrpCat.of (WeilConjectures.CurveTrace.Trace.levelModule n))) n
    (WeilConjectures.CurveTrace.constantModuleKilled n (WeilConjectures.CurveTrace.Trace.levelModule n) _) (WeilConjectures.CurveTrace.Trace.levelModule n) (Iso.refl _)
  haveI hL₁ := WeilConjectures.CurveTrace.finitePointConstantSections_moduleFinite (WeilConjectures.Etale.geomToSpec (𝟙 (Spec (.of κ'))))
    ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom (𝟙 (Spec (.of κ')))) n).obj (WeilConjectures.TraceFormula.Glue.levelSheaf n (𝟙 (Spec (.of κ')))))
    n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed _ n _) (WeilConjectures.CurveTrace.Trace.levelModule n) κ₀
  haveI hL₂ := WeilConjectures.CurveTrace.finitePointConstantSections_moduleProjective (WeilConjectures.Etale.geomToSpec (𝟙 (Spec (.of κ'))))
    ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom (𝟙 (Spec (.of κ')))) n).obj (WeilConjectures.TraceFormula.Glue.levelSheaf n (𝟙 (Spec (.of κ')))))
    n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed _ n _) (WeilConjectures.CurveTrace.Trace.levelModule n) κ₀
  haveI hF₁ := WeilConjectures.CurveTrace.finitePointConstantSections_moduleFinite (WeilConjectures.Etale.geomToSpec (𝟙 (Spec (.of κ'))))
    ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom (𝟙 (Spec (.of κ')))) n).obj
      (WeilConjectures.CurveTrace.Trace.shriekPullTerm n (𝟙 (Spec (.of κ'))) (𝟙 (Spec (.of κ')))
        ((WeilConjectures.CurveTrace.Trace.pointConstComplex n (Spec (.of κ'))).X 0)))
    n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed _ n _) (WeilConjectures.CurveTrace.Trace.levelModule n) (u₀ ≪≫ κ₀)
  haveI hF₂ := WeilConjectures.CurveTrace.finitePointConstantSections_moduleProjective (WeilConjectures.Etale.geomToSpec (𝟙 (Spec (.of κ'))))
    ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom (𝟙 (Spec (.of κ')))) n).obj
      (WeilConjectures.CurveTrace.Trace.shriekPullTerm n (𝟙 (Spec (.of κ'))) (𝟙 (Spec (.of κ')))
        ((WeilConjectures.CurveTrace.Trace.pointConstComplex n (Spec (.of κ'))).X 0)))
    n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed _ n _) (WeilConjectures.CurveTrace.Trace.levelModule n) (u₀ ≪≫ κ₀)
  haveI hΓ₁ : Module.Finite (ZMod n) ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom (𝟙 (Spec (.of κ')))) n).obj
      (WeilConjectures.CurveTrace.Trace.shriekPullTerm n (𝟙 (Spec (.of κ'))) (𝟙 (Spec (.of κ')))
        ((WeilConjectures.CurveTrace.Trace.pointConstComplex n (Spec (.of κ'))).X 0))) :=
    Module.Finite.equiv (WeilConjectures.CurveTrace.Trace.nativeSectionsLinearEquiv n _).symm
  haveI hΓ₂ : Module.Projective (ZMod n) ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom (𝟙 (Spec (.of κ')))) n).obj
      (WeilConjectures.CurveTrace.Trace.shriekPullTerm n (𝟙 (Spec (.of κ'))) (𝟙 (Spec (.of κ')))
        ((WeilConjectures.CurveTrace.Trace.pointConstComplex n (Spec (.of κ'))).X 0))) :=
    Module.Projective.of_equiv' (WeilConjectures.CurveTrace.Trace.nativeSectionsLinearEquiv n _).symm
  -- le modèle est concentré en degré `0`
  have hz : ∀ q : ℤ, q ≠ 0 → Subsingleton ((WeilConjectures.CurveTrace.Trace.pointConstModel n κ').X q) := fun q hq =>
    ModuleCat.subsingleton_of_isZero ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections _ n).map_isZero
      ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek _ n).map_isZero ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n _).map_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ q hq))))
  haveI hf : ∀ q, Module.Finite (ZMod n) ((WeilConjectures.CurveTrace.Trace.pointConstModel n κ').X q) := by
    intro q
    by_cases hq : q = 0
    · subst hq
      exact hΓ₁
    · haveI := hz q hq
      exact Module.Finite.of_finite
  haveI hp : ∀ q, Module.Projective (ZMod n) ((WeilConjectures.CurveTrace.Trace.pointConstModel n κ').X q) := by
    intro q
    by_cases hq : q = 0
    · subst hq
      exact hΓ₂
    · haveI := hz q hq
      infer_instance
  have hb : WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.Trace.pointConstModel n κ') :=
    ⟨{0}, fun q hq => hz q (by simpa only [Finset.mem_singleton] using hq)⟩
  have hT := WeilConjectures.CurveTrace.Trace.point_hasDerivedTrace n p (𝟙 (Spec (.of κ'))) (𝟙 (Spec (.of κ')))
    (WeilConjectures.CurveTrace.Trace.pointConstComplex n (Spec (.of κ'))) 0 (hf := hf) (hp := hp) hb
  refine (WeilConjectures.CurveTrace.Trace.HasDerivedTrace.derivedTrace_eq hT).trans ?_
  rw [WeilConjectures.CurveTrace.altTrace_eq_sum (WeilConjectures.CurveTrace.Trace.pointStrictFrobenius n p (𝟙 (Spec (.of κ'))) (𝟙 (Spec (.of κ')))
    (WeilConjectures.CurveTrace.Trace.pointConstComplex n (Spec (.of κ'))) 0).hom {0}
    (fun q hq => hz q (by simpa only [Finset.mem_singleton] using hq))]
  simp only [Finset.sum_singleton, Int.negOnePow_zero, Units.val_one, one_zsmul, WeilConjectures.CurveTrace.degTrace]
  -- le corps de base : `#𝔽 = p^e`, et la base du Frobenius
  obtain ⟨e, he⟩ : ∃ e : ℕ, Nat.card κ' = p ^ e := by
    haveI := Fintype.ofFinite κ'
    obtain ⟨e, -, he⟩ := FiniteField.card κ' p
    exact ⟨e, Nat.card_eq_fintype_card.trans he⟩
  have hcount := WeilConjectures.CurveTrace.finitePointConstantPullbackTrace_fixed_count (WeilConjectures.Etale.geomToSpec (𝟙 (Spec (.of κ'))))
    (asIso (inv (WeilConjectures.Etale.tauSigma p (𝟙 (Spec (.of κ'))))))
    (WeilConjectures.Etale.const (WeilConjectures.Etale.geom (𝟙 (Spec (.of κ')))) (AddCommGrpCat.of (WeilConjectures.CurveTrace.Trace.levelModule n))) n
    (WeilConjectures.CurveTrace.constantModuleKilled n (WeilConjectures.CurveTrace.Trace.levelModule n) _) (WeilConjectures.CurveTrace.Trace.levelModule n) (Iso.refl _)
    (WeilConjectures.Etale.constIso (asIso (inv (WeilConjectures.Etale.tauSigma p (𝟙 (Spec (.of κ')))))).hom (AddCommGrpCat.of (WeilConjectures.CurveTrace.Trace.levelModule n))).hom
    (WeilConjectures.CurveTrace.descendedPointFieldIso (k := κ') p e) (WeilConjectures.CurveTrace.descendedPointFrobenius_base p (𝟙 (Spec (.of κ'))) e he)
    (fun t ht => WeilConjectures.CurveTrace.constantPointCanonicalFixedStalkEnd_eq_id (WeilConjectures.Etale.geomToSpec (𝟙 (Spec (.of κ'))))
      (asIso (inv (WeilConjectures.Etale.tauSigma p (𝟙 (Spec (.of κ')))))) (WeilConjectures.CurveTrace.descendedPointFieldIso (k := κ') p e)
      (WeilConjectures.CurveTrace.descendedPointFrobenius_base p (𝟙 (Spec (.of κ'))) e he) n (WeilConjectures.CurveTrace.Trace.levelModule n) t ht)
  rw [WeilConjectures.CurveTrace.Trace.card_fixedPoints_point κ', one_smul] at hcount
  refine (WeilConjectures.CurveTrace.Trace.hsTrace_pointStrictFrobenius_f n p (𝟙 (Spec (.of κ'))) (𝟙 (Spec (.of κ')))
    (WeilConjectures.CurveTrace.Trace.pointConstComplex n (Spec (.of κ'))) 0 0).trans ?_
  refine (WeilConjectures.CurveTrace.Trace.hsTrace_sectionPullback_iso n (asIso (inv (WeilConjectures.Etale.tauSigma p (𝟙 (Spec (.of κ'))))))
    (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed _ n (WeilConjectures.CurveTrace.Trace.shriekPullTerm n (𝟙 (Spec (.of κ'))) (𝟙 (Spec (.of κ')))
      ((WeilConjectures.CurveTrace.Trace.pointConstComplex n (Spec (.of κ'))).X 0)))
    (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed _ n (WeilConjectures.TraceFormula.Glue.levelSheaf n (𝟙 (Spec (.of κ'))))) _ _ _
    (WeilConjectures.CurveTrace.Trace.betaAb_shriekPullBeta_iso n p (𝟙 (Spec (.of κ'))) (𝟙 (Spec (.of κ'))) e₀)).trans ?_
  refine (WeilConjectures.CurveTrace.Trace.hsTrace_sectionPullback_iso n (asIso (inv (WeilConjectures.Etale.tauSigma p (𝟙 (Spec (.of κ'))))))
    (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed _ n (WeilConjectures.TraceFormula.Glue.levelSheaf n (𝟙 (Spec (.of κ')))))
    (WeilConjectures.CurveTrace.constantModuleKilled n (WeilConjectures.CurveTrace.Trace.levelModule n) _) κ₀ _ _ hκ₀).trans ?_
  refine hcount.trans ?_
  exact (WeilConjectures.CurveTrace.hsTrace_id_equiv (ULift.moduleEquiv : ULift.{1} (ZMod n) ≃ₗ[ZMod n] ZMod n)).trans
    (WeilConjectures.CurveTrace.hsTrace_id_ring (ZMod n))

end ClaudePointConst

section ClaudeConj

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

end ClaudeConj

end WeilConjectures.CurveTrace.Trace

end

end
