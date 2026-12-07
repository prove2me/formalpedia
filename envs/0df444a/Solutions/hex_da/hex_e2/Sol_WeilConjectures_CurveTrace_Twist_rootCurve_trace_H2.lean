-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Twist.rootCurve_trace_H2
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:58:37.564542+00:00
-- url     : https://prove2.me/submissions/208a0f0b-79db-45cc-8672-dd99156813cf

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
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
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
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_7c.hex_20.Def_FiniteFields_Etale_ConstantPullbackComplement
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_51.hex_ae.Def_WeilConjectures_CurveSetup
import Definitions.hex_8e.hex_40.Def_WeilConjectures_CurveTrace_TwistFiniteSystemTrace
import Definitions.hex_a6.hex_70.Def_WeilConjectures_CurveTrace_TwistRootCurveCohomology
import Definitions.hex_74.hex_65.Def_WeilConjectures_CurveTrace_TwistRootCurveTrace
import Definitions.hex_3e.hex_62.Def_WeilConjectures_Curve_PicPic0
import Definitions.hex_e5.hex_4a.Def_WeilConjectures_Curve_PlaceTransport
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_e9.hex_ba.Def_WeilConjectures_Etale_CurveCohomologyHeavy2
import Definitions.hex_5e.hex_e5.Def_WeilConjectures_Etale_CurveCohomologyHeavy3
import Definitions.hex_51.hex_93.Def_WeilConjectures_Etale_CurveH1System
import Definitions.hex_74.hex_9a.Def_WeilConjectures_Etale_CurveMu
import Definitions.hex_b9.hex_ea.Def_WeilConjectures_Etale_CurvePic
import Definitions.hex_bb.hex_2b.Def_WeilConjectures_Etale_CurvePic0Facts
import Definitions.hex_16.hex_3a.Def_WeilConjectures_Etale_CurveRatFunc
import Definitions.hex_67.hex_19.Def_WeilConjectures_Etale_CurveSystems
import Definitions.hex_02.hex_f0.Def_WeilConjectures_Etale_CurveSystemsHeavy2
import Definitions.hex_0f.hex_05.Def_WeilConjectures_Etale_GeomCurveSystems
import Definitions.hex_f4.hex_86.Def_WeilConjectures_Etale_GeomFrobH2
import Definitions.hex_15.hex_36.Def_WeilConjectures_Etale_GeomFrobPic
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_49.hex_56.Def_WeilConjectures_Etale_GmPushforwardComparisonComplement
import Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity
import Definitions.hex_e7.hex_8f.Def_WeilConjectures_Etale_Kummer
import Definitions.hex_03.hex_b2.Def_WeilConjectures_Etale_LongExact
import Definitions.hex_33.hex_39.Def_WeilConjectures_Etale_PicTransport
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
import Definitions.hex_29.hex_9d.Def_WeilConjectures_Etale_PullbackCoeffComplement
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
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
import Theorems.hex_dd.hex_01.Thm_WeilConjectures_CurveTrace_Twist_rootCurveHfin_finite
import Theorems.hex_68.hex_9b.Thm_WeilConjectures_CurveTrace_Twist_rootCurveHfin_free
import Theorems.hex_0d.hex_91.Thm_WeilConjectures_Etale_exists_compatible_roots
import Theorems.hex_ba.hex_46.Thm_WeilConjectures_Etale_pullbackCoeff_bdry
import Theorems.hex_df.hex_b4.Thm_WeilConjectures_Etale_pullback_picEquivH1Gm
set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)

variable {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K →+* K') (hgc : g ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ))

variable (N : ℕ) [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N) (hζ' : IsPrimitiveRoot (ρ ζ) N)

include hgc in

theorem _root_.WeilConjectures.Etale.H_map_phi_pullbackH (i : ℕ) (x : (WeilConjectures.Etale.constZN Y N).H i) :
    Sheaf.H.map (WeilConjectures.Etale.phi c' N hζ') i (WeilConjectures.Etale.pullbackH g (WeilConjectures.Etale.ZN N) i x) =
      WeilConjectures.Etale.pullbackCoeff g (WeilConjectures.Etale.betaMu g N) i (Sheaf.H.map (WeilConjectures.Etale.phi c N hζ) i x) := by
  rw [WeilConjectures.Etale.pullbackH_eq_coeff]
  exact (WeilConjectures.Etale.pullbackCoeff_naturality g (WeilConjectures.Etale.phi c N hζ) (WeilConjectures.Etale.phi c' N hζ') (WeilConjectures.Etale.betaConst g (WeilConjectures.Etale.ZN N)) (WeilConjectures.Etale.betaMu g N)
    (WeilConjectures.Etale.phi_betaMu g c c' ρ hgc N hζ hζ') i x).symm

end WeilConjectures.Etale

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Twist

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of K))
  (N : ℕ) [NeZero N] {ζ ζ' : K} (hζ : IsPrimitiveRoot ζ N) (hζ' : IsPrimitiveRoot ζ' N) (m : ℕ)
  (hm : ζ' ^ m = ζ)

include hm in
lemma _root_.WeilConjectures.Etale.zetaHom_pow (k : ZMod N) : WeilConjectures.Etale.zetaHom N hζ k = m • WeilConjectures.Etale.zetaHom N hζ' k := by
  rw [← ZMod.natCast_zmod_val k, WeilConjectures.Etale.zetaHom_natCast, WeilConjectures.Etale.zetaHom_natCast, ← ofMul_pow]
  congr 1
  apply Units.ext
  simp only [WeilConjectures.Etale.zetaUnit, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  rw [← hm, ← pow_mul, ← pow_mul, mul_comm]

include hm in
lemma _root_.WeilConjectures.Etale.psi_pow : WeilConjectures.Etale.psi s N hζ = WeilConjectures.Etale.psi s N hζ' ≫ (m • 𝟙 (WeilConjectures.Etale.Gm X)).hom := by
  ext U k
  apply WeilConjectures.Etale.Gm.unit_injective
  change WeilConjectures.Etale.Gm.unit X (WeilConjectures.Etale.psiApp s N hζ U.unop k) =
    WeilConjectures.Etale.Gm.unit X ((m • 𝟙 (WeilConjectures.Etale.Gm X)).hom.app U (WeilConjectures.Etale.psiApp s N hζ' U.unop k))
  rw [WeilConjectures.Etale.Gm.nsmul_app, WeilConjectures.Etale.Gm.unit_nsmul, WeilConjectures.Etale.Gm.unit_psiApp, WeilConjectures.Etale.Gm.unit_psiApp, ← map_pow]
  congr 1
  rw [WeilConjectures.Etale.zetaHom_pow N hζ hζ' m hm, toMul_nsmul]

include hm in
lemma _root_.WeilConjectures.Etale.phiGm_pow : WeilConjectures.Etale.phiGm s N hζ = WeilConjectures.Etale.phiGm s N hζ' ≫ (m • 𝟙 (WeilConjectures.Etale.Gm X)) := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ (WeilConjectures.Etale.Gm X).property
  simp only [ObjectProperty.FullSubcategory.comp_hom]
  rw [WeilConjectures.Etale.toSheafify_phiGm, WeilConjectures.Etale.psi_pow s N hζ hζ' m hm]
  erw [reassoc_of% WeilConjectures.Etale.toSheafify_phiGm s N hζ']

include hm in

lemma _root_.WeilConjectures.Etale.phi_pow : WeilConjectures.Etale.phi s N hζ = WeilConjectures.Etale.phi s N hζ' ≫ (m • 𝟙 (WeilConjectures.Etale.mu X N)) := by
  rw [← cancel_mono (kernel.ι (N • 𝟙 (WeilConjectures.Etale.Gm X))), WeilConjectures.Etale.phi_comp_ι s N hζ, Category.assoc,
    Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, WeilConjectures.Etale.phi_comp_ι s N hζ',
    WeilConjectures.Etale.phiGm_pow s N hζ hζ' m hm, Preadditive.comp_nsmul, Category.comp_id]

include hm in
lemma _root_.WeilConjectures.Etale.H_map_phi_pow (i : ℕ) (x : (WeilConjectures.Etale.constZN X N).H i) :
    Sheaf.H.map (WeilConjectures.Etale.phi s N hζ) i x = m • Sheaf.H.map (WeilConjectures.Etale.phi s N hζ') i x := by
  rw [WeilConjectures.Etale.phi_pow s N hζ hζ' m hm, Sheaf.H.map_comp_apply, WeilConjectures.Etale.H_map_nsmul_id]

end Twist

section General

end General

section Geom

end Geom

end WeilConjectures.Etale

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures

namespace Curve

open AlgebraicCurve

variable {K F K' F' : Type*} [Field K] [Field F] [Algebra K F] [Field K'] [Field F'] [Algebra K' F']
  (ρ : K ≃+* K') (ψ : F ≃+* F') (hψ : ∀ a, ψ (algebraMap K F a) = algebraMap K' F' (ρ a))
  [IsAlgClosed K] [IsAlgClosed K'] [IsCurveOver K F] [IsCurveOver K' F']

end Curve

namespace Etale

set_option backward.isDefEq.respectTransparency.types false

section General

variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsIntegral Y'] (θ : Y' ⟶ Y) [IsIso θ]
  {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K ≃+* K') (hθc : θ ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom))
  [IsAlgClosed K] [IsAlgClosed K'] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 c']
  [IsProper c] [IsProper c'] (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0) (hn' : (n : K') ≠ 0)

include hθc in

theorem _root_.WeilConjectures.Etale.pullbackCoeff_picQuotEquivH2mu (w : @AlgebraicCurve.Pic K Y.functionField _ _ (WeilConjectures.Etale.ffAlg c)) :
    letI := WeilConjectures.Etale.ffAlg c
    letI := WeilConjectures.Etale.ffAlg c'
    WeilConjectures.Etale.pullbackCoeff θ (WeilConjectures.Etale.betaMu θ n) 2 (WeilConjectures.Etale.picQuotEquivH2mu c n hn (QuotientAddGroup.mk w)) =
      WeilConjectures.Etale.picQuotEquivH2mu c' n hn' (QuotientAddGroup.mk
        (WeilConjectures.Curve.picTransport ρ (WeilConjectures.Etale.psiFF θ) (WeilConjectures.Etale.psiFF_base θ c c' ρ hθc) w)) := by
  let := WeilConjectures.Etale.ffAlg c
  let := WeilConjectures.Etale.ffAlg c'
  have := WeilConjectures.Etale.compactSpace_of_isProper c
  have := WeilConjectures.Etale.compactSpace_of_isProper c'
  rw [WeilConjectures.Etale.picQuotEquivH2mu_mk, WeilConjectures.Etale.picQuotEquivH2mu_mk, ← WeilConjectures.Etale.pullback_picEquivH1Gm θ c c' ρ hθc]
  exact WeilConjectures.Etale.pullbackCoeff_bdry θ (WeilConjectures.Etale.Kummer.shortExact n (WeilConjectures.Etale.isUnit_natCast c n hn))
    (WeilConjectures.Etale.Kummer.shortExact n (WeilConjectures.Etale.isUnit_natCast c' n hn')) (WeilConjectures.Etale.betaMu θ n) (WeilConjectures.Etale.betaGm θ) (WeilConjectures.Etale.betaGm θ)
    (WeilConjectures.Etale.betaMu_ι θ n).symm (WeilConjectures.Etale.betaGm_nsmul θ n) 1 _

include hθc in
theorem _root_.WeilConjectures.Etale.H_map_phi_pullbackH_two {ζ : K} {ζ' : K'} (hζ : IsPrimitiveRoot ζ n)
    (hζ' : IsPrimitiveRoot ζ' n) (hρ : ρ ζ = ζ') (x : (WeilConjectures.Etale.constZN Y n).H 2)
    (w : @AlgebraicCurve.Pic K Y.functionField _ _ (WeilConjectures.Etale.ffAlg c))
    (hx : Sheaf.H.map (WeilConjectures.Etale.phi c n hζ) 2 x = WeilConjectures.Etale.picQuotEquivH2mu c n hn (QuotientAddGroup.mk w)) :
    letI := WeilConjectures.Etale.ffAlg c
    letI := WeilConjectures.Etale.ffAlg c'
    Sheaf.H.map (WeilConjectures.Etale.phi c' n hζ') 2 (WeilConjectures.Etale.pullbackH θ (WeilConjectures.Etale.ZN n) 2 x) =
      WeilConjectures.Etale.picQuotEquivH2mu c' n hn' (QuotientAddGroup.mk
        (WeilConjectures.Curve.picTransport ρ (WeilConjectures.Etale.psiFF θ) (WeilConjectures.Etale.psiFF_base θ c c' ρ hθc) w)) := by
  subst hρ
  rw [show Sheaf.H.map (WeilConjectures.Etale.phi c' n hζ') 2 (WeilConjectures.Etale.pullbackH θ (WeilConjectures.Etale.ZN n) 2 x) = _ from
      WeilConjectures.Etale.H_map_phi_pullbackH θ c c' ρ.toRingHom hθc n hζ hζ' 2 x, hx,
    WeilConjectures.Etale.pullbackCoeff_picQuotEquivH2mu θ c c' ρ hθc n hn hn']

end General

section Geom

end Geom

end Etale

end WeilConjectures

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FiniteFields.Etale

open HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Twist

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

include hb hℓp in
theorem _root_.solution :
    LinearMap.trace (ZMod (ℓ ^ (ν + 1))) (WeilConjectures.Etale.Hfin ℓ C ν 2)
      ((WeilConjectures.Etale.pullbackFin ℓ b.hom ν 2).toZModLinearMap _) = ((p ^ (e * r) : ℕ) : ZMod (ℓ ^ (ν + 1))) := by
  have hℓ : (ℓ : AlgebraicClosure k) ≠ 0 := WeilConjectures.Etale.natCast_ne_zero_algebraicClosure p hℓp
  haveI : CharP (AlgebraicClosure k) p :=
    charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
  let := WeilConjectures.Etale.ffAlg d
  have := WeilConjectures.Etale.hasPrincipalDivisors_ff d
  have := WeilConjectures.isCurveOver_functionField d
  obtain ⟨ζ, hζ, -⟩ := WeilConjectures.Etale.exists_compatible_roots (AlgebraicClosure k) hℓ
  set n := ℓ ^ (ν + 1)
  have hn := WeilConjectures.Etale.natCast_pow_ne_zero ℓ hℓ (ν + 1)
  have hdiv := WeilConjectures.Etale.pic0_divisible d p
  have hmul : ∀ x : WeilConjectures.Etale.Hfin ℓ C ν 2, WeilConjectures.Etale.pullbackFin ℓ b.hom ν 2 x = (p ^ (e * r)) • x := by
    intro x
    apply (WeilConjectures.Etale.curveH2Equiv d ℓ hℓ hζ hdiv ν).injective
    funext j
    obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective
      ((WeilConjectures.Etale.picQuotEquivH2mu d n hn).symm (Sheaf.H.map (WeilConjectures.Etale.phi d n (hζ ν)) 2 x))
    have hx : Sheaf.H.map (WeilConjectures.Etale.phi d n (hζ ν)) 2 x =
        WeilConjectures.Etale.picQuotEquivH2mu d n hn (QuotientAddGroup.mk w) := by
      rw [hw, AddEquiv.apply_symm_apply]
    have hσ : IsPrimitiveRoot (iterateFrobeniusEquiv (AlgebraicClosure k) p (e * r) (ζ ν)) n :=
      (hζ ν).map_of_injective (RingEquiv.injective _)
    have hxσ : Sheaf.H.map (WeilConjectures.Etale.phi d n hσ) 2 x =
        WeilConjectures.Etale.picQuotEquivH2mu d n hn (QuotientAddGroup.mk ((p ^ (e * r)) • w)) := by
      rw [WeilConjectures.Etale.H_map_phi_pow d n hσ (hζ ν) (p ^ (e * r))
        (by simp [iterateFrobeniusEquiv_apply, iterateFrobenius_def]), hx, QuotientAddGroup.mk_nsmul,
        map_nsmul]
    have key : Sheaf.H.map (WeilConjectures.Etale.phi d n (hζ ν)) 2 (WeilConjectures.Etale.pullbackH b.hom (WeilConjectures.Etale.ZN n) 2 x) =
        WeilConjectures.Etale.picQuotEquivH2mu d n hn (QuotientAddGroup.mk
          (WeilConjectures.Curve.picTransport (iterateFrobeniusEquiv (AlgebraicClosure k) p (e * r)).symm
            (WeilConjectures.Etale.psiFF b.hom) (WeilConjectures.Etale.psiFF_base b.hom d d _ (WeilConjectures.CurveTrace.Twist.rootCurve_base p e d r b hb))
            ((p ^ (e * r)) • w))) :=
      WeilConjectures.Etale.H_map_phi_pullbackH_two b.hom d d _ (WeilConjectures.CurveTrace.Twist.rootCurve_base p e d r b hb) n hn hn hσ (hζ ν)
        (RingEquiv.symm_apply_apply _ _) x _ hxσ
    have happ : ∀ y : WeilConjectures.Etale.Hfin ℓ C ν 2, WeilConjectures.Etale.curveH2Equiv d ℓ hℓ hζ hdiv ν y j =
        WeilConjectures.Curve.picQuotEquiv n (hdiv _ (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero))
          (WeilConjectures.Etale.exists_place_deg_one d).choose (WeilConjectures.Etale.exists_place_deg_one d).choose_spec
          ((WeilConjectures.Etale.picQuotEquivH2mu d n hn).symm (Sheaf.H.map (WeilConjectures.Etale.phi d n (hζ ν)) 2 y)) := fun _ => rfl
    change WeilConjectures.Etale.curveH2Equiv d ℓ hℓ hζ hdiv ν (WeilConjectures.Etale.pullbackH b.hom (WeilConjectures.Etale.ZN n) 2 x) j =
      WeilConjectures.Etale.curveH2Equiv d ℓ hℓ hζ hdiv ν ((p ^ (e * r)) • x) j
    rw [map_nsmul, Pi.smul_apply, happ, happ, key, hx, AddEquiv.symm_apply_apply,
      AddEquiv.symm_apply_apply, WeilConjectures.Curve.picQuotEquiv_mk, WeilConjectures.Curve.picQuotEquiv_mk, map_nsmul,
      map_nsmul, WeilConjectures.Curve.picDeg_picTransport]
    simp [nsmul_eq_mul]
  have hlin : (WeilConjectures.Etale.pullbackFin ℓ b.hom ν 2).toZModLinearMap n =
      ((p ^ (e * r) : ℕ) : ZMod n) • LinearMap.id := by
    ext x
    change WeilConjectures.Etale.pullbackFin ℓ b.hom ν 2 x = ((p ^ (e * r) : ℕ) : ZMod n) • x
    rw [hmul, Nat.cast_smul_eq_nsmul]
  haveI : Fact (1 < n) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero ν) (Fact.out : ℓ.Prime).one_lt⟩
  haveI := WeilConjectures.CurveTrace.Twist.rootCurveHfin_free p d ℓ hℓp ν 2
  haveI := WeilConjectures.CurveTrace.Twist.rootCurveHfin_finite p d ℓ hℓp ν 2
  rw [hlin, map_smul, LinearMap.trace_id,
    (WeilConjectures.CurveTrace.Twist.systemLevelLinearEquiv (WeilConjectures.CurveTrace.Twist.rootCurveSystems p d ℓ hℓp).S2 ν).finrank_eq,
    Module.finrank_fin_fun, Nat.cast_one, smul_eq_mul, mul_one]

section Assembly

end Assembly

end WeilConjectures.CurveTrace.Twist

end

end
