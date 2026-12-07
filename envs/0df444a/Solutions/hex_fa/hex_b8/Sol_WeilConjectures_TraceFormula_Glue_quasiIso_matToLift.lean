-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.quasiIso_matToLift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:10:49.717966+00:00
-- url     : https://prove2.me/submissions/563940bb-fe6d-4421-91f4-9d30779f3863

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
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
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
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_c8.hex_6d.Def_WeilConjectures_TraceFormula_CorollaryLamCx
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_5d.hex_69.Def_WeilConjectures_TraceFormula_GlueAlg
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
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
import Theorems.hex_2b.hex_db.Thm_WeilConjectures_TraceFormula_Lam_abHomEquiv_naturality
import Theorems.hex_ce.hex_a0.Thm_WeilConjectures_TraceFormula_Model_Cx_isQIso_of_bijective
set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.TraceFormula.Model

universe u u' u'' v v' v''

attribute [instance] WeilConjectures.TraceFormula.Model.Cx.acg WeilConjectures.TraceFormula.Model.Cx.mod

namespace Cx

section Basic

variable {R : Type u} [CommRing R] (C : WeilConjectures.TraceFormula.Model.Cx.{u, v} R)

end Basic

section Chain

variable {R : Type u} [CommRing R] {S : Type u'} [CommRing S] {T : Type u''} [CommRing T]
  {σ : R →+* S} {τ : S →+* T} {κ : R →+* T} [RingHomCompTriple σ τ κ]
  {C : WeilConjectures.TraceFormula.Model.Cx.{u, v} R} {D : WeilConjectures.TraceFormula.Model.Cx.{u', v'} S} {E : WeilConjectures.TraceFormula.Model.Cx.{u'', v''} T}

variable {f g : ∀ i, C.X i →ₛₗ[σ] D.X i}

end Chain

section QIso

variable {R : Type u} [CommRing R] {C : WeilConjectures.TraceFormula.Model.Cx.{u, v} R} {D : WeilConjectures.TraceFormula.Model.Cx.{u, v'} R} {E : WeilConjectures.TraceFormula.Model.Cx.{u, v''} R}

variable {f : ∀ i, C.X i →ₗ[R] D.X i}

lemma _root_.WeilConjectures.TraceFormula.Model.Cx.IsQIso.comp {k : ∀ i, D.X i →ₗ[R] E.X i} (hf : WeilConjectures.TraceFormula.Model.Cx.IsChain C D f) (hk : WeilConjectures.TraceFormula.Model.Cx.IsChain D E k)
    (hq : WeilConjectures.TraceFormula.Model.Cx.IsQIso C D f) (hq' : WeilConjectures.TraceFormula.Model.Cx.IsQIso D E k) : WeilConjectures.TraceFormula.Model.Cx.IsQIso C E fun i ↦ (k i).comp (f i) :=
  isQIso_of_bijective (hf.comp hk) fun i ↦ by
    have : (WeilConjectures.TraceFormula.Model.Cx.Hmap (hf.comp hk) i : C.H i → E.H i) = WeilConjectures.TraceFormula.Model.Cx.Hmap hk i ∘ WeilConjectures.TraceFormula.Model.Cx.Hmap hf i :=
      funext (WeilConjectures.TraceFormula.Model.Cx.Hmap_comp_apply hf hk i)
    rw [this]
    exact (hq'.bijective_Hmap hk i).comp (hq.bijective_Hmap hf i)

end QIso

end Cx

end WeilConjectures.TraceFormula.Model

end

end

section

noncomputable section

open Matrix

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.Etale WeilConjectures.TraceFormula

namespace Cx

universe u v v'

variable {R : Type u} [CommRing R] {C : WeilConjectures.TraceFormula.Model.Cx.{u, v} R} {D : WeilConjectures.TraceFormula.Model.Cx.{u, v'} R}

lemma _root_.WeilConjectures.TraceFormula.Model.Cx.Hmap_id_apply {f : ∀ i, C.X i →ₗ[R] C.X i} (hf : WeilConjectures.TraceFormula.Model.Cx.IsChain C C f) (h : ∀ i x, f i x = x)
    (i : ℕ) (x : C.H i) : WeilConjectures.TraceFormula.Model.Cx.Hmap hf i x = x := by
  obtain ⟨z, rfl⟩ := C.cls_surjective i x
  rw [WeilConjectures.TraceFormula.Model.Cx.Hmap_cls]
  congr 1
  exact Subtype.ext (h i z)


lemma _root_.WeilConjectures.TraceFormula.Model.Cx.isQIso_of_inverse {f : ∀ i, C.X i →ₗ[R] D.X i} {g : ∀ i, D.X i →ₗ[R] C.X i}
    (hf : WeilConjectures.TraceFormula.Model.Cx.IsChain C D f) (hg : WeilConjectures.TraceFormula.Model.Cx.IsChain D C g) (hgf : ∀ i x, g i (f i x) = x)
    (hfg : ∀ i y, f i (g i y) = y) : WeilConjectures.TraceFormula.Model.Cx.IsQIso C D f :=
  WeilConjectures.TraceFormula.Model.Cx.isQIso_of_bijective hf fun i ↦ by
    refine Function.bijective_iff_has_inverse.mpr ⟨WeilConjectures.TraceFormula.Model.Cx.Hmap hg i, fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [← WeilConjectures.TraceFormula.Model.Cx.Hmap_comp_apply hf hg]
      exact WeilConjectures.TraceFormula.Model.Cx.Hmap_id_apply _ hgf i x
    · rw [← WeilConjectures.TraceFormula.Model.Cx.Hmap_comp_apply hg hf]
      exact WeilConjectures.TraceFormula.Model.Cx.Hmap_id_apply _ hfg i y

end Cx

section Local

end Local

section Free

end Free

end WeilConjectures.TraceFormula.Model

end

end

section

noncomputable section

open Matrix TensorProduct

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.Etale WeilConjectures.TraceFormula

namespace Cx

universe u v v'

variable {R : Type u} [CommRing R] {C : WeilConjectures.TraceFormula.Model.Cx.{u, v} R} {D : WeilConjectures.TraceFormula.Model.Cx.{u, v'} R}


lemma _root_.WeilConjectures.TraceFormula.Model.Cx.isQIso_of_equiv (e : ∀ i, C.X i ≃ₗ[R] D.X i)
    (he : WeilConjectures.TraceFormula.Model.Cx.IsChain C D fun i ↦ (e i).toLinearMap) : WeilConjectures.TraceFormula.Model.Cx.IsQIso C D fun i ↦ (e i).toLinearMap := by
  refine WeilConjectures.TraceFormula.Model.Cx.isQIso_of_inverse he (g := fun i ↦ (e i).symm.toLinearMap) (fun i y ↦ ?_)
    (fun i x ↦ (e i).symm_apply_apply x) fun i y ↦ (e i).apply_symm_apply y
  apply (e (i + 1)).injective
  have := he i ((e i).symm y)
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
  exact this.symm

end Cx

section Tilde

end Tilde

section BaseChange

end BaseChange

end WeilConjectures.TraceFormula.Model

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Matrix

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model WeilConjectures.TraceFormula.Lam

section LiftAb

variable {n : ℕ}

end LiftAb

section Mat

variable {R : Type} [CommRing R] {r : ℕ → ℕ} (C : WeilConjectures.TraceFormula.MatCx R r)

variable {C}

end Mat

section ToLift

variable {n : ℕ} {r : ℕ → ℕ} {C : WeilConjectures.TraceFormula.MatCx (ZMod n) r} {K : CochainComplex Ab.{1} ℤ}
  {hK : ∀ (q : ℤ) (x : K.X q), n • x = 0}

end ToLift

section QIso

variable {n : ℕ} {r : ℕ → ℕ} {C : WeilConjectures.TraceFormula.MatCx (ZMod n) r} {K : CochainComplex Ab.{1} ℤ}
  {hK : ∀ (q : ℤ) (x : K.X q), n • x = 0}

lemma _root_.WeilConjectures.TraceFormula.Glue.nsmul_eq_zero_of_zmod {M : Type*} [AddCommGroup M] [Module (ZMod n) M] (x : M) :
    n • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]

theorem _root_.solution (hK0 : ∀ q : ℤ, q < 0 → IsZero (K.X q))
    (u : ∀ i, C.toCx.X i →ₗ[ZMod n] (WeilConjectures.TraceFormula.Lam.abCx K n fun q ↦ hK q).X i)
    (hu : WeilConjectures.TraceFormula.Model.Cx.IsChain C.toCx (WeilConjectures.TraceFormula.Lam.abCx K n fun q ↦ hK q) u)
    (hq : WeilConjectures.TraceFormula.Model.Cx.IsQIso C.toCx (WeilConjectures.TraceFormula.Lam.abCx K n fun q ↦ hK q) u) : QuasiIso (WeilConjectures.TraceFormula.Glue.matToLift u hu) := by
  let V := forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology (WeilConjectures.TraceFormula.Glue.matToLift u hu) V]
  let Km := (V.mapHomologicalComplex (ComplexShape.up ℤ)).obj (WeilConjectures.TraceFormula.Glue.matZ C)
  let φ : Km ⟶ K := (V.mapHomologicalComplex _).map (WeilConjectures.TraceFormula.Glue.matToLift u hu) ≫ WeilConjectures.TraceFormula.Glue.forgetLiftAbIso.hom
  suffices h : QuasiIso φ by
    exact (quasiIso_iff_comp_right _ WeilConjectures.TraceFormula.Glue.forgetLiftAbIso.hom).mp h
  have hKm : ∀ (q : ℕ) (x : Km.X (q : ℤ)), n • x = 0 := fun q x ↦
    WeilConjectures.TraceFormula.Glue.nsmul_eq_zero_of_zmod (M := (WeilConjectures.TraceFormula.Glue.matZ C).X (q : ℤ)) x
  have hKm0 : IsZero (Km.X (-1)) := V.map_isZero (WeilConjectures.TraceFormula.Glue.matZ_isZero_negSucc C 0)
  have hK0' : IsZero (K.X (-1)) := hK0 (-1) (by omega)
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap]
  cases q with
  | negSucc k =>
    have h1 : IsZero (Km.homology (Int.negSucc k)) :=
      ShortComplex.isZero_homology_of_isZero_X₂ _ (V.map_isZero (WeilConjectures.TraceFormula.Glue.matZ_isZero_negSucc C k))
    have h2 : IsZero (K.homology (Int.negSucc k)) :=
      ShortComplex.isZero_homology_of_isZero_X₂ _ (hK0 _ (Int.negSucc_lt_zero k))
    exact ⟨⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩⟩
  | ofNat i =>
    rw [ConcreteCategory.isIso_iff_bijective]
    -- l'équivalence `abCx Km ≃ C`
    let E : ∀ j, (WeilConjectures.TraceFormula.Lam.abCx Km n hKm).X j ≃ₗ[ZMod n] C.toCx.X j := fun j ↦
      WeilConjectures.TraceFormula.Glue.downEquiv (M := Fin (r j) → ZMod n) (M' := (WeilConjectures.TraceFormula.Lam.abCx Km n hKm).X j) AddEquiv.ulift
    have hE : WeilConjectures.TraceFormula.Model.Cx.IsChain (WeilConjectures.TraceFormula.Lam.abCx Km n hKm) C.toCx fun j ↦ (E j).toLinearMap := fun j x ↦ by
      have h := congrArg (fun g ↦ (V.map g).hom x) (WeilConjectures.TraceFormula.Glue.matZ_d_ofNat C j)
      exact congrArg ULift.down h
    have hEq : WeilConjectures.TraceFormula.Model.Cx.IsQIso (WeilConjectures.TraceFormula.Lam.abCx Km n hKm) C.toCx fun j ↦ (E j).toLinearMap :=
      WeilConjectures.TraceFormula.Model.Cx.isQIso_of_equiv E hE
    have hf := hE.comp hu
    have hfq := WeilConjectures.TraceFormula.Model.Cx.IsQIso.comp hE hu hEq hq
    have key := WeilConjectures.TraceFormula.Lam.abHomEquiv_naturality φ i hKm0 hK0'
      (fun j ↦ (u j).comp (E j).toLinearMap) hf (fun _ _ ↦ rfl)
    have hb := hfq.bijective_Hmap hf i
    have : (ConcreteCategory.hom (HomologicalComplex.homologyMap φ (Int.ofNat i)) :
        Km.homology (i : ℤ) → K.homology (i : ℤ)) =
        (WeilConjectures.TraceFormula.Lam.abHomEquiv n (fun q ↦ hK q) hK0' i).symm ∘ WeilConjectures.TraceFormula.Model.Cx.Hmap hf i ∘
          WeilConjectures.TraceFormula.Lam.abHomEquiv n hKm hKm0 i := by
      funext x
      simp only [Function.comp_apply]
      rw [← key, AddEquiv.symm_apply_apply]
      rfl
    rw [this]
    exact (WeilConjectures.TraceFormula.Lam.abHomEquiv n (fun q ↦ hK q) hK0' i).symm.bijective.comp
      (hb.comp (WeilConjectures.TraceFormula.Lam.abHomEquiv n hKm hKm0 i).bijective)

end QIso

section Htp

end Htp

section Trace

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

end Trace

end WeilConjectures.TraceFormula.Glue

end

end
