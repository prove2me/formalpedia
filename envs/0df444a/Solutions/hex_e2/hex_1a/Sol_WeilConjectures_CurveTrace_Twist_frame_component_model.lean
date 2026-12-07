-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Twist.frame_component_model
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:38:30.982198+00:00
-- url     : https://prove2.me/submissions/55f071af-b821-4632-9c40-6498e5adfd4f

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
import Mathlib.Algebra.Homology.HomotopyCategory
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
import Mathlib.Logic.Function.Iterate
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
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_51.hex_ae.Def_WeilConjectures_CurveSetup
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_9d.hex_f9.Def_WeilConjectures_CurveTrace_PerfectComponentsCurves
import Definitions.hex_c2.hex_74.Def_WeilConjectures_CurveTrace_PerfectComponentsFrame
import Definitions.hex_e3.hex_33.Def_WeilConjectures_CurveTrace_PerfectComponentsGeometry
import Definitions.hex_48.hex_7c.Def_WeilConjectures_CurveTrace_TraceCurveMixedComponentAutomorphism
import Definitions.hex_74.hex_65.Def_WeilConjectures_CurveTrace_TwistRootCurveTrace
import Definitions.hex_2d.hex_b3.Def_WeilConjectures_CurveTrace_TwistRootFrameComponent
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_b9.hex_ea.Def_WeilConjectures_Etale_CurvePic
import Definitions.hex_6b.hex_54.Def_WeilConjectures_Etale_DivisorTransport
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_33.hex_39.Def_WeilConjectures_Etale_PicTransport
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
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
import Theorems.hex_d4.hex_f5.Thm_WeilConjectures_CurveTrace_Twist_frame_component_deck
import Theorems.hex_f8.hex_a6.Thm_WeilConjectures_CurveTrace_Twist_frame_component_generation
import Theorems.hex_f8.hex_e7.Thm_WeilConjectures_CurveTrace_Twist_frame_component_lift
import Theorems.hex_9a.hex_c8.Thm_WeilConjectures_exists_finset_adjoin_eq_top_of_essFiniteType
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.perfectParallelComponentsCurvesIsNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedFrameNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.rootFrameNoetherian

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FiniteFields.Etale

open HomologicalComplex

open WeilConjectures.Etale WeilConjectures.CurveTrace

open WeilConjectures.CurveTrace.ParallelComponents

open WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section GenericFF

theorem _root_.WeilConjectures.CurveTrace.Twist.gff_comp {X Y Z : Scheme.{0}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : f (genericPoint X) = genericPoint Y)
    (hg : g (genericPoint Y) = genericPoint Z) (hfg : (f ≫ g) (genericPoint X) = genericPoint Z) :
    WeilConjectures.CurveTrace.Twist.gff (f ≫ g) hfg = WeilConjectures.CurveTrace.Twist.gff g hg ≫ WeilConjectures.CurveTrace.Twist.gff f hf := by
  unfold WeilConjectures.CurveTrace.Twist.gff
  rw [Scheme.Hom.stalkMap_comp]
  conv_rhs => rw [Category.assoc, ← Scheme.Hom.stalkSpecializes_stalkMap_assoc g
    (f (genericPoint X)) (genericPoint Y) (specializes_of_eq hf), ← Category.assoc,
    TopCat.Presheaf.stalkSpecializes_comp]

theorem _root_.WeilConjectures.CurveTrace.Twist.gff_congr {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] {f f' : X ⟶ Y} (hff : f = f')
    (h : f (genericPoint X) = genericPoint Y) (h' : f' (genericPoint X) = genericPoint Y) :
    WeilConjectures.CurveTrace.Twist.gff f h = WeilConjectures.CurveTrace.Twist.gff f' h' := by
  subst hff
  rfl

end GenericFF

section Transport

variable {K : Type} [Field K] {k : Type} [Field k] [Algebra k K]
  {Y C : Scheme.{0}} [IsIntegral Y] [IsIntegral C] (d : C ⟶ Spec (.of K))
  (j : Y ⟶ C) [IsOpenImmersion j] (bY : Aut Y) (b : Aut C) (hopen : j ≫ b.hom = bY.hom ≫ j)

end Transport

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [QuasiCompact c] [IsSeparated c]
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf X} {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) (he : Nat.card k = p ^ e)
  (a : AddAut M) (r : ℕ) (hr : 0 < r)
  (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure c R)))
  (hs : WeilConjectures.CurveTrace.ParallelComponents.componentPermutation (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedAut c R p a r) s = s)

variable (C : Scheme.{0}) [IsIntegral C] (d : C ⟶ Spec (.of (AlgebraicClosure k)))
  [IsProper d] [SmoothOfRelativeDimension 1 d]
  (j : (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme ⟶ C) [IsOpenImmersion j]
  (hjd : j ≫ d = WeilConjectures.CurveTrace.ParallelComponents.frameComponentStructure c R s)
  (b : Aut C) (hb : b.hom ≫ d = d ≫ (WeilConjectures.CurveTrace.Twist.rootBaseAut (k := k) p e r).hom)
  (hopen : j ≫ b.hom = (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut c R p a r s hs).hom ≫ j)


theorem _root_.WeilConjectures.CurveTrace.Twist.baseToFunctionField_comp_spec {Z : Scheme.{0}} [IsIntegral Z] {K K' : Type} [Field K]
    [Field K'] (g : Z ⟶ Spec (.of K')) (φ : K →+* K') (x : K) :
    AlgebraicCurve.baseToFunctionField (g ≫ Spec.map (CommRingCat.ofHom φ)) x =
      AlgebraicCurve.baseToFunctionField g (φ x) := by
  change Z.presheaf.germ ⊤ (genericPoint Z) trivial _ = Z.presheaf.germ ⊤ (genericPoint Z) trivial _
  congr 1
  have h3 := congrArg (fun ψ ↦ ψ.hom x) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h3
  rw [Scheme.Hom.comp_appTop]
  change g.appTop.hom ((Spec.map (CommRingCat.ofHom φ)).appTop.hom _) =
    g.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K')).inv.hom (φ x))
  rw [← h3]

theorem _root_.WeilConjectures.CurveTrace.Twist.gff_id {Z : Scheme.{0}} [IsIntegral Z] (h : (𝟙 Z) (genericPoint Z) = genericPoint Z) :
    WeilConjectures.CurveTrace.Twist.gff (𝟙 Z) h = 𝟙 _ := by
  unfold WeilConjectures.CurveTrace.Twist.gff
  rw [Scheme.Hom.stalkMap_id]
  erw [Category.comp_id]
  exact TopCat.Presheaf.stalkSpecializes_refl _ _

include c in
theorem _root_.WeilConjectures.CurveTrace.Twist.rootFrameCoverNoetherian : IsNoetherian R.P.left := by
  have : IsFinite R.P.hom := R.finite_projection
  have : LocallyOfFiniteType (WeilConjectures.CurveTrace.ParallelComponents.frameStructure c R) := inferInstance
  have : QuasiCompact (WeilConjectures.CurveTrace.ParallelComponents.frameStructure c R) := inferInstance
  have : IsLocallyNoetherian R.P.left := LocallyOfFiniteType.isLocallyNoetherian (WeilConjectures.CurveTrace.ParallelComponents.frameStructure c R)
  have : CompactSpace R.P.left := QuasiCompact.compactSpace_of_compactSpace (WeilConjectures.CurveTrace.ParallelComponents.frameStructure c R)
  exact ⟨⟩

include he in
theorem _root_.solution :
    haveI := WeilConjectures.CurveTrace.ParallelComponents.frameComponent_integral c R s
    ∃ (F₀ : Type) (_ : Field F₀) (_ : Algebra k F₀) (_ : IsCurveOver k F₀)
      (_ : Algebra F₀ (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme.functionField)
      (_ : Algebra k (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme.functionField)
      (_ : IsScalarTower k F₀ (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme.functionField),
      (∃ t : Finset F₀, IntermediateField.adjoin k (t : Set F₀) = ⊤) ∧
      (letI := WeilConjectures.Etale.ffAlg (WeilConjectures.CurveTrace.ParallelComponents.frameComponentStructure c R s); IsScalarTower k (AlgebraicClosure k)
        (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme.functionField) ∧
      (letI := WeilConjectures.Etale.ffAlg (WeilConjectures.CurveTrace.ParallelComponents.frameComponentStructure c R s); IntermediateField.adjoin (AlgebraicClosure k)
        (Set.range (algebraMap F₀ (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme.functionField)) = ⊤) ∧
      ∃ (o : ℕ) (θ : F₀ ≃ₐ[k] F₀), 0 < o ∧ θ ^ o = 1 ∧
        ∀ x : F₀, WeilConjectures.Etale.psiFF (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut c R p a r s hs).hom
            (algebraMap F₀ (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme.functionField x) =
          algebraMap F₀ (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme.functionField (θ x) := by
  haveI := WeilConjectures.CurveTrace.ParallelComponents.frameComponent_integral c R s
  haveI := WeilConjectures.CurveTrace.Twist.rootFrameCoverNoetherian c R
  obtain ⟨i, hW, h, hh, hg⟩ := WeilConjectures.CurveTrace.Twist.frame_component_lift c R p e he s
  obtain ⟨δW, hδk, hδb, o, ho, hδo⟩ := WeilConjectures.CurveTrace.Twist.frame_component_deck c R p a r s hs i h hh
  have hgen := WeilConjectures.CurveTrace.Twist.frame_component_generation c R s (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i) h hh hg
  let fW : (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).toScheme ⟶ Spec (.of k) := (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι ≫ WeilConjectures.CurveTrace.ParallelComponents.frameStructure c R
  haveI : AlgebraicGeometry.Etale R.P.hom := R.etale
  haveI : SmoothOfRelativeDimension 1 (WeilConjectures.CurveTrace.ParallelComponents.frameStructure c R) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (R.P.hom ≫ c))
  haveI : SmoothOfRelativeDimension 1 fW :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) ((WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι ≫ WeilConjectures.CurveTrace.ParallelComponents.frameStructure c R))
  letI hkF : Algebra k (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).toScheme.functionField := (AlgebraicCurve.baseToFunctionField fW).toAlgebra
  have hcurve : IsCurveOver k (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).toScheme.functionField := WeilConjectures.isCurveOver_functionField fW
  have hfg : ∃ t : Finset (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).toScheme.functionField,
      IntermediateField.adjoin k (t : Set (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).toScheme.functionField) = ⊤ := by
    have : Algebra.EssFiniteType k (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).toScheme.functionField := AlgebraicCurve.essFiniteType_functionField fW
    exact WeilConjectures.exists_finset_adjoin_eq_top_of_essFiniteType
  letI hFY : Algebra (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).toScheme.functionField (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme.functionField :=
    (WeilConjectures.CurveTrace.Twist.gff h hg).hom.toAlgebra
  letI hkY : Algebra k (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme.functionField :=
    ((WeilConjectures.CurveTrace.Twist.gff h hg).hom.comp (AlgebraicCurve.baseToFunctionField fW)).toAlgebra
  have htow : IsScalarTower k (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).toScheme.functionField (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme.functionField :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  -- `θ = δ_W^♯`, `k`-linéaire
  have hδsq : δW.hom ≫ fW = fW ≫ Spec.map (CommRingCat.ofHom (RingEquiv.refl k).toRingHom) := by
    change δW.hom ≫ (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι ≫ WeilConjectures.CurveTrace.ParallelComponents.frameStructure c R = _
    rw [hδk, show CommRingCat.ofHom (RingEquiv.refl k).toRingHom = 𝟙 _ from rfl, Spec.map_id,
      Category.comp_id]
  let θ : (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).toScheme.functionField ≃ₐ[k] (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).toScheme.functionField :=
    AlgEquiv.ofRingEquiv (f := WeilConjectures.Etale.psiFF δW.hom) (fun x => WeilConjectures.Etale.psiFF_base δW.hom fW fW _ hδsq x)
  have hθpow : ∀ n : ℕ, ∀ x, (θ ^ n) x = WeilConjectures.CurveTrace.Twist.gff (δW ^ n).hom (WeilConjectures.Etale.theta_generic _) x := by
    intro n
    induction n with
    | zero =>
      intro x
      change x = WeilConjectures.CurveTrace.Twist.gff (𝟙 (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).toScheme) _ x
      rw [WeilConjectures.CurveTrace.Twist.gff_id]
      rfl
    | succ n ih =>
      intro x
      rw [pow_succ', AlgEquiv.mul_apply, ih]
      have hpow : (δW ^ (n + 1)).hom = δW.hom ≫ (δW ^ n).hom := by
        rw [pow_succ, Aut.Aut_mul_def, Iso.trans_hom]
      have hc := WeilConjectures.CurveTrace.Twist.gff_congr hpow (WeilConjectures.Etale.theta_generic _)
        (by rw [Scheme.Hom.comp_apply, WeilConjectures.Etale.theta_generic, WeilConjectures.Etale.theta_generic])
      rw [hc, WeilConjectures.CurveTrace.Twist.gff_comp δW.hom (δW ^ n).hom (WeilConjectures.Etale.theta_generic _) (WeilConjectures.Etale.theta_generic _)]
      rfl
  have hθo : θ ^ o = 1 := by
    ext x
    rw [hθpow, AlgEquiv.one_apply]
    have hc := WeilConjectures.CurveTrace.Twist.gff_congr (congrArg Iso.hom hδo) (WeilConjectures.Etale.theta_generic _) rfl
    rw [hc]
    change WeilConjectures.CurveTrace.Twist.gff (𝟙 (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).toScheme) _ x = x
    rw [WeilConjectures.CurveTrace.Twist.gff_id]
    rfl
  refine ⟨(WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).toScheme.functionField, inferInstance, hkF, hcurve, hFY, hkY, htow, hfg, ?_, hgen,
    o, θ, ho, hθo, ?_⟩
  · -- `k → κ̄ → κ(Y)` et `k → κ(W) → κ(Y)` coïncident
    letI := WeilConjectures.Etale.ffAlg (WeilConjectures.CurveTrace.ParallelComponents.frameComponentStructure c R s)
    refine IsScalarTower.of_algebraMap_eq (fun x => ?_)
    change WeilConjectures.CurveTrace.Twist.gff h hg (AlgebraicCurve.baseToFunctionField fW x) =
      AlgebraicCurve.baseToFunctionField (WeilConjectures.CurveTrace.ParallelComponents.frameComponentStructure c R s) (algebraMap k _ x)
    have hm : h ≫ fW = WeilConjectures.CurveTrace.ParallelComponents.frameComponentStructure c R s ≫ WeilConjectures.Etale.toBase k := by
      change h ≫ (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι ≫ WeilConjectures.CurveTrace.ParallelComponents.frameStructure c R =
        ((WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).ι ≫ WeilConjectures.Etale.geomToSpec (WeilConjectures.CurveTrace.ParallelComponents.frameStructure c R)) ≫ WeilConjectures.Etale.toBase k
      rw [← Category.assoc, hh, Category.assoc, Category.assoc, pullback.condition]
    rw [WeilConjectures.CurveTrace.Twist.gff_base h hg fW x, hm]
    exact WeilConjectures.CurveTrace.Twist.baseToFunctionField_comp_spec _ _ x
  · intro x
    change WeilConjectures.CurveTrace.Twist.gff (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut c R p a r s hs).hom (WeilConjectures.Etale.theta_generic _) (WeilConjectures.CurveTrace.Twist.gff h hg x) =
      WeilConjectures.CurveTrace.Twist.gff h hg (WeilConjectures.CurveTrace.Twist.gff δW.hom (WeilConjectures.Etale.theta_generic _) x)
    have h1 := WeilConjectures.CurveTrace.Twist.gff_comp (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut c R p a r s hs).hom h (WeilConjectures.Etale.theta_generic _) hg
      (by rw [Scheme.Hom.comp_apply, WeilConjectures.Etale.theta_generic, hg])
    have h2 := WeilConjectures.CurveTrace.Twist.gff_comp h δW.hom hg (WeilConjectures.Etale.theta_generic _) (by rw [Scheme.Hom.comp_apply, hg, WeilConjectures.Etale.theta_generic])
    have h3 := WeilConjectures.CurveTrace.Twist.gff_congr hδb (by rw [Scheme.Hom.comp_apply, WeilConjectures.Etale.theta_generic, hg])
      (by rw [Scheme.Hom.comp_apply, hg, WeilConjectures.Etale.theta_generic])
    have := congrArg (fun φ => φ.hom x) (h1.symm.trans (h3.trans h2))
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using this

end WeilConjectures.CurveTrace.Twist

end

end
