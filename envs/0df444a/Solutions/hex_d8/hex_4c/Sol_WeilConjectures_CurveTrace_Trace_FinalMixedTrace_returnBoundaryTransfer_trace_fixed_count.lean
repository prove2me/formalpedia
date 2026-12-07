-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundaryTransfer_trace_fixed_count
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T17:25:01.324059+00:00
-- url     : https://prove2.me/submissions/9d1477a9-a479-4df3-a1a3-f9a95e4b8970

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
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
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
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
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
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
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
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
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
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
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Pi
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
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_62.hex_c6.Def_WeilConjectures_CurveTrace_PerfectConstantPointCanonicalTrace
import Definitions.hex_4f.hex_85.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModel
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_52.hex_91.Def_WeilConjectures_CurveTrace_PerfectFinitePointModules
import Definitions.hex_16.hex_eb.Def_WeilConjectures_CurveTrace_PerfectFinitePointPermutation
import Definitions.hex_23.hex_eb.Def_WeilConjectures_CurveTrace_PerfectModuleDerivedHomologyNaturality
import Definitions.hex_1a.hex_b1.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficient
import Definitions.hex_e7.hex_f5.Def_WeilConjectures_CurveTrace_PerfectParallelClosedFrobeniusSingleTrace
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules
import Definitions.hex_51.hex_ed.Def_WeilConjectures_CurveTrace_TraceCurveFinalBoundaryActionIso
import Definitions.hex_8b.hex_83.Def_WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceBoundaryNative
import Definitions.hex_bc.hex_af.Def_WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceBoundaryPoint
import Definitions.hex_e9.hex_31.Def_WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceBoundaryTrace
import Definitions.hex_88.hex_41.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryExcisionActionData
import Definitions.hex_1c.hex_39.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReduced
import Definitions.hex_be.hex_e2.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReducedAut
import Definitions.hex_6d.hex_70.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReducedBase
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_6d.hex_62.Thm_Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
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
import Theorems.hex_16.hex_2e.Thm_AlgebraicGeometry_Scheme_Hom_exists_comp_eq_of_isIntegralHom_of_surjective
import Theorems.hex_d4.hex_8c.Thm_AlgebraicGeometry_Scheme_Pullback_isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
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
import Theorems.hex_b2.hex_5a.Thm_WeilConjectures_CurveTrace_Trace_FinalBoundary_exists_excisionBoundaryNativeActionIso
import Theorems.hex_bc.hex_6f.Thm_WeilConjectures_CurveTrace_Trace_FinalMixedTrace_returnBoundaryPoint_native_square
import Theorems.hex_c5.hex_07.Thm_WeilConjectures_CurveTrace_Trace_FinalMixedTrace_returnBoundaryTransfer_native_square
import Theorems.hex_15.hex_29.Thm_WeilConjectures_CurveTrace_altTrace_eq_projectiveHomology
import Theorems.hex_44.hex_1a.Thm_WeilConjectures_CurveTrace_constantPointCanonicalFixedStalkEnd_eq_id
import Theorems.hex_49.hex_8d.Thm_WeilConjectures_CurveTrace_finitePointConstantPullbackTrace_fixed_count
import Theorems.hex_d9.hex_d0.Thm_WeilConjectures_CurveTrace_moduleModelNativeHomologyIso_naturality
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalBoundary.actionIsoAmbient
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalBoundary.actionIsoBoundary
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.boundaryNativeIsoB
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.boundaryTraceFinite
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.pointBoundaryIso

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
  (g : Z ⟶ Spec (.of K)) [IsFinite g] (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Z)
  (n : ℕ) (hF : n • 𝟙 F = 0) (M : ModuleCat.{1} (ZMod n))
  (i : F ≅ WeilConjectures.Etale.const Z (AddCommGrpCat.of M))

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

theorem _root_.WeilConjectures.CurveTrace.finitePointModuleModel_support (q : ℤ) (hq : q ≠ 0) :
    IsZero ((WeilConjectures.CurveTrace.finitePointModuleModel F n hF).X q) :=
  isZero_single_obj_X (ComplexShape.up ℤ) 0 (WeilConjectures.CurveTrace.finitePointSectionsModule F n hF) q hq

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {Z : Scheme.{0}} (f : Aut Z) (n : ℕ) (M : ModuleCat.{1} (ZMod n))

variable {K : Type} [Field K] [IsAlgClosed K]
  (g : Z ⟶ Spec (.of K)) [IsFinite g]
  [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M]

variable (β : Aut (Spec (.of K))) (hf : f.hom ≫ g = g ≫ β.hom)

theorem _root_.WeilConjectures.CurveTrace.constantPointCanonicalTrace_fixed_count :
    WeilConjectures.CurveTrace.constantPointCanonicalTrace f n M g =
      Nat.card (Function.fixedPoints (WeilConjectures.CurveTrace.finitePointPermutation g f β hf)) •
        WeilConjectures.CurveTrace.hsTrace (LinearMap.id : M →ₗ[ZMod n] M) :=
  WeilConjectures.CurveTrace.finitePointConstantPullbackTrace_fixed_count g f (WeilConjectures.Etale.const Z (AddCommGrpCat.of M)) n
    (WeilConjectures.CurveTrace.constantModuleKilled n M Z) M (Iso.refl _) (WeilConjectures.Etale.constIso f.hom (AddCommGrpCat.of M)).hom β hf
      (fun t ht => WeilConjectures.CurveTrace.constantPointCanonicalFixedStalkEnd_eq_id g f β hf n M t ht)

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [Ring R] (A : ModuleCat.{1} R)
  [Module.Finite R A] [Module.Projective R A]

local instance _root_.WeilConjectures.CurveTrace.singleZeroTraceTermFinite (q : ℤ) :
    Module.Finite R (((single (ModuleCat.{1} R) (ComplexShape.up ℤ) 0).obj A).X q) := by
  by_cases h : q = 0
  · subst q
    exact Module.Finite.equiv ((singleObjXSelf (ComplexShape.up ℤ) 0 A).symm.toLinearEquiv)
  · let : Subsingleton (((single (ModuleCat.{1} R) (ComplexShape.up ℤ) 0).obj A).X q) :=
      ModuleCat.subsingleton_of_isZero (isZero_single_obj_X (ComplexShape.up ℤ) 0 A q h)
    exact Module.Finite.of_finite

local instance _root_.WeilConjectures.CurveTrace.singleZeroTraceTermProjective (q : ℤ) :
    Module.Projective R (((single (ModuleCat.{1} R) (ComplexShape.up ℤ) 0).obj A).X q) := by
  by_cases h : q = 0
  · subst q
    exact Module.Projective.of_equiv' ((singleObjXSelf (ComplexShape.up ℤ) 0 A).symm.toLinearEquiv)
  · let : Subsingleton (((single (ModuleCat.{1} R) (ComplexShape.up ℤ) 0).obj A).X q) :=
      ModuleCat.subsingleton_of_isZero (isZero_single_obj_X (ComplexShape.up ℤ) 0 A q h)
    infer_instance

theorem _root_.WeilConjectures.CurveTrace.altTrace_singleZero_homology
    (φ : End ((single (ModuleCat.{1} R) (ComplexShape.up ℤ) 0).obj A)) :
    WeilConjectures.CurveTrace.altTrace φ = WeilConjectures.CurveTrace.hsTrace (WeilConjectures.CurveTrace.singleZeroHomologyAction A φ).hom := by
  obtain ⟨a, rfl⟩ := (single (ModuleCat.{1} R) (ComplexShape.up ℤ) 0).map_surjective φ
  have ha : WeilConjectures.CurveTrace.singleZeroHomologyAction A ((single (ModuleCat.{1} R) (ComplexShape.up ℤ) 0).map a) = a := by
    dsimp only [WeilConjectures.CurveTrace.singleZeroHomologyAction]
    rw [singleObjHomologySelfIso_hom_naturality, Iso.inv_hom_id_assoc]
  rw [ha]
  rw [WeilConjectures.CurveTrace.altTrace_eq_sum _ {0} (fun q hq => ModuleCat.subsingleton_of_isZero
    (isZero_single_obj_X (ComplexShape.up ℤ) 0 A q (by simpa only [Finset.mem_singleton] using hq)))]
  simp only [Finset.sum_singleton, Int.negOnePow_zero, Units.val_one, one_zsmul, WeilConjectures.CurveTrace.degTrace]
  rw [single_map_f_self]
  convert WeilConjectures.CurveTrace.hsTrace_conj (singleObjXSelf (ComplexShape.up ℤ) 0 A).symm.toLinearEquiv a.hom using 1 <;> rfl

end WeilConjectures.CurveTrace

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.singleZeroTraceTermFinite
attribute [local instance] WeilConjectures.CurveTrace.singleZeroTraceTermProjective
noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace.ProjectiveCoeff

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

variable (n : ℕ) (P : CochainComplex (ModuleCat.{1} (ZMod n)) ℤ)
  [∀ q, Module.Finite (ZMod n) (P.X q)] [∀ q, Module.Projective (ZMod n) (P.X q)]
  [∀ q, Module.Finite (ZMod n) (P.homology q)] [∀ q, Module.Projective (ZMod n) (P.homology q)]
  {A : DerivedCategory Ab.{1}}
  (i j : A ≅ DerivedCategory.Q.obj
    (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).obj P))
  (d : End A) (φ ψ : End P)
  (hφ : d ≫ i.hom = i.hom ≫ DerivedCategory.Q.map
    (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).map φ))
  (hψ : d ≫ j.hom = j.hom ≫ DerivedCategory.Q.map
    (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).map ψ))

include hφ hψ in
theorem _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.homology_hsTrace_eq_of_native_comparisons (q : ℤ) :
    WeilConjectures.CurveTrace.hsTrace (homologyMap φ q).hom = WeilConjectures.CurveTrace.hsTrace (homologyMap ψ q).hom := by
  let V := forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}
  let I := WeilConjectures.CurveTrace.moduleModelNativeHomologyIso P i q
  let J := WeilConjectures.CurveTrace.moduleModelNativeHomologyIso P j q
  let E := I ≪≫ J.symm
  let a := V.map (homologyMap φ q)
  let b := V.map (homologyMap ψ q)
  let D := (DerivedCategory.homologyFunctor Ab.{1} q).map d
  have ha : a ≫ I.hom = I.hom ≫ D := WeilConjectures.CurveTrace.moduleModelNativeHomologyIso_naturality P i d φ hφ q
  have hb : b ≫ J.hom = J.hom ≫ D := WeilConjectures.CurveTrace.moduleModelNativeHomologyIso_naturality P j d ψ hψ q
  have he : a ≫ E.hom = E.hom ≫ b := by
    apply (cancel_mono J.hom).1
    simp only [E, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hb]
    simp only [Iso.inv_hom_id_assoc]
    exact ha
  let e0 : P.homology q ≃+ P.homology q := E.addCommGroupIsoToAddEquiv
  let e : P.homology q ≃ₗ[ZMod n] P.homology q :=
    { e0 with map_smul' := ZMod.map_smul e0.toAddMonoidHom }
  have hc : (e.toLinearMap.comp (homologyMap φ q).hom).comp e.symm.toLinearMap =
      (homologyMap ψ q).hom := by
    ext y
    change e ((homologyMap φ q) (e.symm y)) = (homologyMap ψ q) y
    have h := ConcreteCategory.congr_hom he (e.symm y)
    change e ((homologyMap φ q) (e.symm y)) = (homologyMap ψ q) (e (e.symm y)) at h
    rw [e.apply_symm_apply] at h
    exact h
  have ht := WeilConjectures.CurveTrace.hsTrace_conj e (homologyMap φ q).hom
  rw [hc] at ht
  exact ht.symm

include hφ hψ in
theorem _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.altTrace_eq_of_native_comparisons (hP : WeilConjectures.CurveTrace.IsBounded P) : WeilConjectures.CurveTrace.altTrace φ = WeilConjectures.CurveTrace.altTrace ψ := by
  rw [WeilConjectures.CurveTrace.altTrace_eq_projectiveHomology P hP φ, WeilConjectures.CurveTrace.altTrace_eq_projectiveHomology P hP ψ]
  apply finsum_congr
  intro q
  rw [WeilConjectures.CurveTrace.ProjectiveCoeff.homology_hsTrace_eq_of_native_comparisons n P i j d φ ψ hφ hψ q]

end WeilConjectures.CurveTrace.ProjectiveCoeff

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.singleZeroTraceTermFinite
attribute [local instance] WeilConjectures.CurveTrace.singleZeroTraceTermProjective
noncomputable section

set_option autoImplicit false

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale WeilConjectures.CurveTrace

open WeilConjectures.CurveTrace.ProjectiveCoeff

open WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism

open WeilConjectures.CurveTrace.Trace.FinalBoundary

namespace WeilConjectures.CurveTrace.Trace.FinalMixedTrace

variable {K : Type} [Field K] [IsAlgClosed K] {U C : Scheme.{0}} [IsIntegral C]
  (d : C ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 d] [IsProper d]
  (j : U ⟶ C) [IsOpenImmersion j] [Nonempty U]
  (a : Aut U) (b : Aut C) (h : j ≫ b.hom = a.hom ≫ j)
  (β : Aut (Spec (.of K))) (hb : b.hom ≫ d = d ≫ β.hom)
  (n : ℕ) [NeZero n] (M : ModuleCat.{1} (ZMod n))
  [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

include d in
theorem _root_.WeilConjectures.CurveTrace.Trace.FinalMixedTrace.boundaryTraceSectionsFinite : Module.Finite (ZMod n) (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundarySections j n M) :=
  WeilConjectures.CurveTrace.finitePointConstantSections_moduleFinite ((WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ≫ d) _ n _ M (Iso.refl _)

include d in
theorem _root_.WeilConjectures.CurveTrace.Trace.FinalMixedTrace.boundaryTraceSectionsProjective : Module.Projective (ZMod n) (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundarySections j n M) :=
  WeilConjectures.CurveTrace.finitePointConstantSections_moduleProjective ((WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ≫ d) _ n _ M (Iso.refl _)

include d in
theorem _root_.WeilConjectures.CurveTrace.Trace.FinalMixedTrace.boundaryTraceHomologyFinite (q : ℤ) : Module.Finite (ZMod n)
    ((WeilConjectures.CurveTrace.finitePointModuleModel (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subscheme (AddCommGrpCat.of M)) n
      (WeilConjectures.CurveTrace.constantModuleKilled n M _)).homology q) := by
  letI := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.boundaryTraceSectionsFinite d j n M
  letI := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.boundaryTraceSectionsProjective d j n M
  by_cases hq : q = 0
  · subst q
    exact Module.Finite.equiv (singleObjHomologySelfIso (ComplexShape.up ℤ) 0
      (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundarySections j n M)).symm.toLinearEquiv
  · letI : Subsingleton ((WeilConjectures.CurveTrace.finitePointModuleModel
        (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subscheme (AddCommGrpCat.of M)) n
        (WeilConjectures.CurveTrace.constantModuleKilled n M _)).homology q) :=
      ModuleCat.subsingleton_of_isZero (isZero_single_obj_homology (ComplexShape.up ℤ) 0
        (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundarySections j n M) q hq)
    exact Module.Finite.of_finite

include d in
theorem _root_.WeilConjectures.CurveTrace.Trace.FinalMixedTrace.boundaryTraceHomologyProjective (q : ℤ) : Module.Projective (ZMod n)
    ((WeilConjectures.CurveTrace.finitePointModuleModel (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subscheme (AddCommGrpCat.of M)) n
      (WeilConjectures.CurveTrace.constantModuleKilled n M _)).homology q) := by
  letI := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.boundaryTraceSectionsFinite d j n M
  letI := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.boundaryTraceSectionsProjective d j n M
  by_cases hq : q = 0
  · subst q
    exact Module.Projective.of_equiv' (singleObjHomologySelfIso (ComplexShape.up ℤ) 0
      (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundarySections j n M)).symm.toLinearEquiv
  · letI : Subsingleton ((WeilConjectures.CurveTrace.finitePointModuleModel
        (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subscheme (AddCommGrpCat.of M)) n
        (WeilConjectures.CurveTrace.constantModuleKilled n M _)).homology q) :=
      ModuleCat.subsingleton_of_isZero (isZero_single_obj_homology (ComplexShape.up ℤ) 0
        (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundarySections j n M) q hq)
    infer_instance

theorem _root_.solution :
    letI := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.boundaryTraceTermFinite d j n M
    letI := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.boundaryTraceTermProjective d j n M
    let i := (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι
    let g := i ≫ d
    let z := WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryReducedAut j a b h
    let hz := WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryReducedAut_base d j a b h β hb
    WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundaryTransfer d j a b h n M) =
      Nat.card (Function.fixedPoints (WeilConjectures.CurveTrace.finitePointPermutation g z β hz)) •
        WeilConjectures.CurveTrace.hsTrace (LinearMap.id : M →ₗ[ZMod n] M) := by
  letI := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.boundaryTraceSectionsFinite d j n M
  letI := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.boundaryTraceSectionsProjective d j n M
  letI := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.boundaryTraceTermFinite d j n M
  letI := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.boundaryTraceTermProjective d j n M
  letI := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.boundaryTraceHomologyFinite d j n M
  letI := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.boundaryTraceHomologyProjective d j n M
  let i := (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι
  let g := i ≫ d
  let z := WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryReducedAut j a b h
  let hz := WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryReducedAut_base d j a b h β hb
  let P := WeilConjectures.CurveTrace.finitePointModuleModel (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subscheme (AddCommGrpCat.of M)) n
    (WeilConjectures.CurveTrace.constantModuleKilled n M _)
  let F := (WeilConjectures.Etale.excisionComplex i (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₃
  let B := WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundary_excisionThirdAction j a b h (AddCommGrpCat.of M)
  let D := DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived b.hom F B)
  let I := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundaryTransferNativeIso d j n M
  let φ := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundaryTransfer d j a b h n M
  let ψ := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundaryPointAction j a b h n M
  let W := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundaryPointNativeIso d j n M
  obtain ⟨E, hE⟩ := WeilConjectures.CurveTrace.Trace.FinalBoundary.exists_excisionBoundaryNativeActionIso d j a b h (AddCommGrpCat.of M)
  let J := E ≪≫ W
  have hφ := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundaryTransfer_native_square d j a b h n M
  have hψ0 := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundaryPoint_native_square d j a b h n M
  have hψ : D ≫ J.hom = J.hom ≫ DerivedCategory.Q.map
      (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).map ψ) := by
    simp only [J, Iso.trans_hom, Category.assoc]
    rw [← Category.assoc D E.hom W.hom, hE, Category.assoc, hψ0]
  have hbound : WeilConjectures.CurveTrace.IsBounded P := by
    refine ⟨{0}, fun q hq => ?_⟩
    exact ModuleCat.subsingleton_of_isZero
      (WeilConjectures.CurveTrace.finitePointModuleModel_support _ n _ q (by simpa only [Finset.mem_singleton] using hq))
  have heq : WeilConjectures.CurveTrace.altTrace φ = WeilConjectures.CurveTrace.altTrace ψ :=
    WeilConjectures.CurveTrace.ProjectiveCoeff.altTrace_eq_of_native_comparisons n P I J D φ ψ hφ hψ hbound
  have hsingle : WeilConjectures.CurveTrace.altTrace ψ = WeilConjectures.CurveTrace.hsTrace (WeilConjectures.CurveTrace.constantSectionsPullbackLinear z n M) := by
    rw [WeilConjectures.CurveTrace.altTrace_singleZero_homology (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundarySections j n M)]
    congr 1
    have key : WeilConjectures.CurveTrace.singleZeroHomologyAction (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundarySections j n M) ψ =
        (ModuleCat.ofHom (X := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundarySections j n M) (Y := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundarySections j n M)
          (WeilConjectures.CurveTrace.constantSectionsPullbackLinear z n M) :
          WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundarySections j n M ⟶ WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundarySections j n M) := by
      simp only [WeilConjectures.CurveTrace.singleZeroHomologyAction, ψ, WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundaryPointAction]
      erw [singleObjHomologySelfIso_hom_naturality, Iso.inv_hom_id_assoc]
    rw [key]
    rfl
  calc
    _ = WeilConjectures.CurveTrace.altTrace ψ := heq
    _ = WeilConjectures.CurveTrace.constantPointCanonicalTrace z n M g := hsingle
    _ = _ := WeilConjectures.CurveTrace.constantPointCanonicalTrace_fixed_count z n M g β hz

end WeilConjectures.CurveTrace.Trace.FinalMixedTrace

end

end
