-- Prove2me | solution 1 for WeilConjectures.CurveTrace.FiniteHom.globalHomDerivedIso_pullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:44:31.33782+00:00
-- url     : https://prove2.me/submissions/59f0c4e7-f410-4e0b-a6da-d3b5375572f4

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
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
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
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
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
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
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.NumberTheory.Padics.RingHoms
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
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_ac.hex_b7.Def_WeilConjectures_CurveTrace_PerfectEtalePullbackExtCocycle
import Definitions.hex_20.hex_5a.Def_WeilConjectures_CurveTrace_PerfectFiniteHomComparison
import Definitions.hex_a8.hex_70.Def_WeilConjectures_CurveTrace_PerfectFiniteHomDerived
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
import Definitions.hex_42.hex_bb.Def_WeilConjectures_CurveTrace_PerfectFiniteHomExtComparison
import Definitions.hex_01.hex_60.Def_WeilConjectures_CurveTrace_PerfectFiniteHomExtPullbackHomotopy
import Definitions.hex_5a.hex_7a.Def_WeilConjectures_CurveTrace_PerfectFiniteHomOriginalPullback
import Definitions.hex_09.hex_01.Def_WeilConjectures_CurveTrace_PerfectFiniteHomStrictPullback
import Definitions.hex_e2.hex_52.Def_WeilConjectures_CurveTrace_PerfectGlobalDerivedCohomology
import Definitions.hex_e5.hex_a8.Def_WeilConjectures_CurveTrace_PerfectGodementExtComparisonMap
import Definitions.hex_0b.hex_ed.Def_WeilConjectures_CurveTrace_PerfectGodementNativeGroupSquare
import Definitions.hex_49.hex_d3.Def_WeilConjectures_CurveTrace_PerfectGodementSectionInjective
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep
import Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_fe.hex_3e.Def_WeilConjectures_CurveTrace_PerfectNativeGlobalExtSquare
import Definitions.hex_1a.hex_b1.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficient
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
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
import Theorems.hex_d5.hex_c4.Thm_WeilConjectures_CurveTrace_FiniteHom_injectiveHomPullbackComparison_eq_original
import Theorems.hex_99.hex_b0.Thm_WeilConjectures_CurveTrace_Godement_Normalized_extComparisonMap_native_square
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.pullbackCocyclePreservesInjectives

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.CurveTrace.pullbackCocyclePreservesInjectives WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
  (A : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) {B : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
  (a : (FiniteFields.Etale.smallEtalePullback f).obj A ⟶ B)

theorem _root_.WeilConjectures.CurveTrace.Godement.nativeGlobalDerivedIso_pullbackCoefficient :
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived f A a) ≫
        (WeilConjectures.CurveTrace.CompactSupportModel.globalDerivedIso B).hom =
      (WeilConjectures.CurveTrace.CompactSupportModel.globalDerivedIso A).hom ≫
        DerivedCategory.Q.map (WeilConjectures.CurveTrace.Godement.injectiveHomPullbackCoefficient f A a) := by
  have hs := WeilConjectures.CurveTrace.Godement.pullbackCoefficient_sections_derived_square f A a
  have ht := DerivedCategory.Q_map_eq_of_homotopy Ab.{1}
    (WeilConjectures.CurveTrace.Godement.extComparison_pullbackCoefficient_homotopy f A a)
  simp only [Functor.map_comp] at ht
  rw [← WeilConjectures.CurveTrace.Godement.Normalized.extComparisonMap_native_square X B, ← Category.assoc, hs,
    Category.assoc, ht, ← Category.assoc, WeilConjectures.CurveTrace.Godement.Normalized.extComparisonMap_native_square Y A]

end WeilConjectures.CurveTrace.Godement

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
  {G M : Type} [Monoid G] [Finite G] [AddCommGroup M] [Finite M]
  (σ : G →* AddMonoid.End M) (A : Action (FiniteFields.Etale.SmallEtaleAbelianSheaf Y) G)

variable (n : ℕ) (hA : n • 𝟙 A.V = 0) [Finite (MonoidAlgebra (ZMod n) G)]
  (hi : ∀ x : Y, Injective (WeilConjectures.CurveTrace.TorsionActions.throughModule (WeilConjectures.Etale.sf (WeilConjectures.CurveTrace.Godement.point Y x)) n A.V hA A.ρ))
  (hiT : ∀ x : X, Injective (WeilConjectures.CurveTrace.TorsionActions.throughModule (WeilConjectures.Etale.sf (WeilConjectures.CurveTrace.Godement.point X x)) n
    (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A).V
    (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback f) n A.V hA)
    (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A).ρ))

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

set_option maxHeartbeats 800000 in
theorem _root_.solution :
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived f ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)
        (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (FiniteFields.Etale.smallEtalePullback f) A).hom) ≫
      (WeilConjectures.CurveTrace.FiniteHom.globalHomDerivedIso σ (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A) n
        (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback f) n A.V hA) hiT).hom =
    (WeilConjectures.CurveTrace.FiniteHom.globalHomDerivedIso σ A n hA hi).hom ≫ DerivedCategory.Q.map (WeilConjectures.CurveTrace.FiniteHom.strictSectionsPullback f σ A) := by
  have hn := WeilConjectures.CurveTrace.Godement.nativeGlobalDerivedIso_pullbackCoefficient f ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)
    (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (FiniteFields.Etale.smallEtalePullback f) A).hom
  have ht := DerivedCategory.Q_map_eq_of_homotopy Ab.{1}
    (WeilConjectures.CurveTrace.FiniteHom.extComparison_pullback_homotopy f σ A n hA hi hiT)
  simp only [Functor.map_comp, WeilConjectures.CurveTrace.FiniteHom.injectiveHomPullbackComparison_eq_original] at ht
  apply (cancel_mono (DerivedCategory.Q.map (WeilConjectures.CurveTrace.FiniteHom.extComparisonMap σ
    (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A) n
    (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback f) n A.V hA) hiT))).1
  simp only [Category.assoc]
  rw [WeilConjectures.CurveTrace.FiniteHom.extComparisonMap_native_square, hn, ← WeilConjectures.CurveTrace.FiniteHom.extComparisonMap_native_square σ A n hA hi,
    Category.assoc, ht]

end WeilConjectures.CurveTrace.FiniteHom

end

end
