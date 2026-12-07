-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Twist.frame_component_deck
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:12:30.387475+00:00
-- url     : https://prove2.me/submissions/2bec278e-2533-42fb-bb8a-6038e1c54d4e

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
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_56.hex_d4.Def_WeilConjectures_CurveTrace_LccGaloisAction
import Definitions.hex_b0.hex_9d.Def_WeilConjectures_CurveTrace_LccGaloisComponent
import Definitions.hex_9d.hex_f9.Def_WeilConjectures_CurveTrace_PerfectComponentsCurves
import Definitions.hex_c2.hex_74.Def_WeilConjectures_CurveTrace_PerfectComponentsFrame
import Definitions.hex_e3.hex_33.Def_WeilConjectures_CurveTrace_PerfectComponentsGeometry
import Definitions.hex_48.hex_7c.Def_WeilConjectures_CurveTrace_TraceCurveMixedComponentAutomorphism
import Definitions.hex_74.hex_65.Def_WeilConjectures_CurveTrace_TwistRootCurveTrace
import Definitions.hex_2d.hex_b3.Def_WeilConjectures_CurveTrace_TwistRootFrameComponent
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_6b.hex_54.Def_WeilConjectures_Etale_DivisorTransport
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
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
import Theorems.hex_ac.hex_bd.Thm_WeilConjectures_CurveTrace_Twist_frameFrobenius_fst
set_option autoImplicit false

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

theorem _root_.WeilConjectures.CurveTrace.Twist.frameDeckAut_over :
    (WeilConjectures.CurveTrace.Twist.frameDeckAut R a).hom ≫ WeilConjectures.CurveTrace.ParallelComponents.frameStructure c R = WeilConjectures.CurveTrace.ParallelComponents.frameStructure c R :=
  Over.w (WeilConjectures.CurveTrace.ParallelComponents.frameDeckOver c R a).hom


theorem _root_.WeilConjectures.CurveTrace.Twist.frameDeck_fst :
    (WeilConjectures.CurveTrace.ParallelComponents.geometricFrameDeck c R a).hom ≫ pullback.fst (WeilConjectures.CurveTrace.ParallelComponents.frameStructure c R) (WeilConjectures.Etale.toBase k) =
      pullback.fst (WeilConjectures.CurveTrace.ParallelComponents.frameStructure c R) (WeilConjectures.Etale.toBase k) ≫ (WeilConjectures.CurveTrace.Twist.frameDeckAut R a).hom := by
  change pullback.lift _ _ _ ≫ _ = _
  erw [pullback.lift_fst]
  rfl


theorem _root_.WeilConjectures.CurveTrace.Twist.frameMixed_fst :
    (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedAut c R p a r).hom ≫ pullback.fst (WeilConjectures.CurveTrace.ParallelComponents.frameStructure c R) (WeilConjectures.Etale.toBase k) =
      pullback.fst (WeilConjectures.CurveTrace.ParallelComponents.frameStructure c R) (WeilConjectures.Etale.toBase k) ≫ (WeilConjectures.CurveTrace.Twist.frameDeckAut R a).hom := by
  change (WeilConjectures.CurveTrace.ParallelComponents.geometricFrameDeck c R a * WeilConjectures.CurveTrace.ParallelComponents.geometricFrameFrobenius c R p ^ r).hom ≫ _ = _
  rw [Aut.Aut_mul_def, Iso.trans_hom, Category.assoc, WeilConjectures.CurveTrace.Twist.frameDeck_fst, ← Category.assoc,
    WeilConjectures.CurveTrace.Twist.frameFrobenius_fst]

theorem _root_.WeilConjectures.CurveTrace.Twist.componentPermutation_mk {Z : Scheme.{0}} (g : Aut Z) (x : Z) :
    WeilConjectures.CurveTrace.ParallelComponents.componentPermutation g (_root_.ConnectedComponents.mk x) =
      _root_.ConnectedComponents.mk (g.hom x) := rfl

theorem _root_.WeilConjectures.CurveTrace.Twist.componentTransport_inclusion' {Z : Scheme.{0}} [IsNoetherian Z]
    {i j : _root_.ConnectedComponents Z} (h : i = j) :
    (eqToIso (congrArg (fun t => (WeilConjectures.CurveTrace.ParallelComponents.componentOpen t).toScheme) h)).hom ≫
      (WeilConjectures.CurveTrace.ParallelComponents.componentOpen j).ι = (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι := by
  cases h
  simp

theorem _root_.solution [IsNoetherian R.P.left] (i : _root_.ConnectedComponents R.P.left)
    [IsIntegral (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).toScheme]
    (h : (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme ⟶ (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).toScheme)
    (hh : h ≫ (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι =
      (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).ι ≫ pullback.fst (WeilConjectures.CurveTrace.ParallelComponents.frameStructure c R) (WeilConjectures.Etale.toBase k)) :
    ∃ δW : Aut (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).toScheme,
      δW.hom ≫ (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι ≫ WeilConjectures.CurveTrace.ParallelComponents.frameStructure c R = (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι ≫ WeilConjectures.CurveTrace.ParallelComponents.frameStructure c R ∧
      (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut c R p a r s hs).hom ≫ h = h ≫ δW.hom ∧
      ∃ o : ℕ, 0 < o ∧ δW ^ o = 1 := by
  haveI := WeilConjectures.CurveTrace.ParallelComponents.frameComponent_integral c R s
  -- `b_Y ≫ h ≫ ι_W = h ≫ ι_W ≫ δ`
  have hbY : (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut c R p a r s hs).hom ≫ h ≫ (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι = h ≫ (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι ≫ (WeilConjectures.CurveTrace.Twist.frameDeckAut R a).hom := by
    rw [hh, ← Category.assoc, WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut_inclusion, Category.assoc, WeilConjectures.CurveTrace.Twist.frameMixed_fst,
      ← Category.assoc, ← Category.assoc, hh]
  -- `δ` fixe la composante `i`
  have hfix : WeilConjectures.CurveTrace.ParallelComponents.componentPermutation (WeilConjectures.CurveTrace.Twist.frameDeckAut R a) i = i := by
    let y := genericPoint (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme
    have hx : _root_.ConnectedComponents.mk ((WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι (h y)) = i := (h y).2
    have hδx : (WeilConjectures.CurveTrace.Twist.frameDeckAut R a).hom ((WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι (h y)) = (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι (h y) := by
      have := congrArg (fun φ => φ y) hbY
      simp only [Scheme.Hom.comp_apply] at this
      rw [← this, WeilConjectures.Etale.theta_generic]
    rw [← hx, WeilConjectures.CurveTrace.Twist.componentPermutation_mk, hδx]
  let δW : Aut (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).toScheme :=
    WeilConjectures.CurveTrace.ParallelComponents.componentSchemeIso (WeilConjectures.CurveTrace.Twist.frameDeckAut R a) i ≪≫ eqToIso (congrArg (fun t => (WeilConjectures.CurveTrace.ParallelComponents.componentOpen t).toScheme) hfix)
  have hδW : δW.hom ≫ (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι = (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι ≫ (WeilConjectures.CurveTrace.Twist.frameDeckAut R a).hom := by
    change ((WeilConjectures.CurveTrace.ParallelComponents.componentSchemeIso (WeilConjectures.CurveTrace.Twist.frameDeckAut R a) i).hom ≫ (eqToIso _).hom) ≫ (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι = _
    rw [Category.assoc, WeilConjectures.CurveTrace.Twist.componentTransport_inclusion' hfix]
    exact WeilConjectures.CurveTrace.ParallelComponents.componentSchemeIso_inclusion (WeilConjectures.CurveTrace.Twist.frameDeckAut R a) i
  refine ⟨δW, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hδW, Category.assoc, WeilConjectures.CurveTrace.Twist.frameDeckAut_over]
  · apply (cancel_mono (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι).1
    rw [Category.assoc, hbY, Category.assoc, hδW]
  · haveI : Finite (AddAut M) := inferInstance
    refine ⟨addOrderOf a, addOrderOf_pos a, ?_⟩
    have hpow : ∀ n : ℕ, (δW ^ n).hom ≫ (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι =
        (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι ≫ (WeilConjectures.CurveTrace.FrameCover.deckSchemeIso R.toRelRepr (n • a)).hom := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, zero_nsmul]
        change 𝟙 _ ≫ (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι =
          (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι ≫ (WeilConjectures.Etale.etaleToScheme X).map (WeilConjectures.CurveTrace.FrameCover.deck R.toRelRepr (AddEquiv.refl M))
        rw [WeilConjectures.CurveTrace.FrameCover.deck_refl, CategoryTheory.Functor.map_id, Category.id_comp]
        erw [Category.comp_id]
      | succ n ih =>
        rw [pow_succ, Aut.Aut_mul_def, Iso.trans_hom, Category.assoc, ih, ← Category.assoc, hδW,
          Category.assoc]
        congr 1
        change (WeilConjectures.Etale.etaleToScheme X).map (WeilConjectures.CurveTrace.FrameCover.deck R.toRelRepr a) ≫
            (WeilConjectures.Etale.etaleToScheme X).map (WeilConjectures.CurveTrace.FrameCover.deck R.toRelRepr (n • a)) =
          (WeilConjectures.Etale.etaleToScheme X).map (WeilConjectures.CurveTrace.FrameCover.deck R.toRelRepr ((n + 1) • a))
        rw [← CategoryTheory.Functor.map_comp, succ_nsmul', ← WeilConjectures.CurveTrace.FrameCover.deck_trans]
        rfl
    apply Iso.ext
    apply (cancel_mono (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι).1
    rw [hpow, addOrderOf_nsmul_eq_zero]
    change (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι ≫ (WeilConjectures.Etale.etaleToScheme X).map (WeilConjectures.CurveTrace.FrameCover.deck R.toRelRepr (AddEquiv.refl M)) =
      𝟙 _ ≫ (WeilConjectures.CurveTrace.ParallelComponents.componentOpen i).ι
    rw [WeilConjectures.CurveTrace.FrameCover.deck_refl, CategoryTheory.Functor.map_id, Category.id_comp]
    erw [Category.comp_id]

end WeilConjectures.CurveTrace.Twist

end

end
