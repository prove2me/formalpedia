-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.levelGodement_frob
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:14:50.604516+00:00
-- url     : https://prove2.me/submissions/9860eed3-3cbf-4edc-8203-7928af6c42c1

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
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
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
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_28.hex_33.Def_WeilConjectures_CurveTrace_MapComplexCompRefl
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_85.hex_1d.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSections
import Definitions.hex_96.hex_33.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexTotal
import Definitions.hex_a1.hex_2a.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeComplex
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_7b.hex_da.Def_WeilConjectures_CurveTrace_PerfectHomotopyPullbackFactors
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_29.hex_2b.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplex
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_76.hex_8a.Def_WeilConjectures_CurveTrace_TraceGodement
import Definitions.hex_0d.hex_fc.Def_WeilConjectures_CurveTrace_TraceSectionsPullback
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_fd.hex_b2.Def_WeilConjectures_TraceFormula_GlueNative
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
import Theorems.hex_d5.hex_92.Thm_WeilConjectures_TraceFormula_Glue_Native_comparison_action_cancellation
import Theorems.hex_2f.hex_1a.Thm_WeilConjectures_TraceFormula_Glue_Native_strictPullbackCoefficient_component
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

section

noncomputable section

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]

theorem _root_.WeilConjectures.CurveTrace.mapComplexComp_refl_hom {I : Type*} {c : ComplexShape I} (K : HomologicalComplex C c) :
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).app K).hom =
      𝟙 (((F ⋙ G).mapHomologicalComplex c).obj K) := by
  ext i
  simp [Functor.mapHomologicalComplexCompIso]
  rfl

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.CompactFrobenius

open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]


theorem _root_.WeilConjectures.CurveTrace.CompactFrobenius.nativeSectionsPullbackIso_forget :
    ((Functor.whiskeringRight (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n) (ModuleCat.{1} (ZMod n)) Ab.{1}).obj
      (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1})).map
        (WeilConjectures.CurveTrace.CompactFrobenius.nativeSectionsPullbackIso n f).hom = (WeilConjectures.CurveTrace.CompactFrobenius.sectionsPullbackForgetIso n f).hom :=
  ((Functor.FullyFaithful.ofFullyFaithful
    (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1})).whiskeringRight (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n)).map_preimage
      (WeilConjectures.CurveTrace.CompactFrobenius.sectionsPullbackForgetIso n f).hom

end WeilConjectures.CurveTrace.CompactFrobenius

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open WeilConjectures.CurveTrace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section Godement

variable (n : ℕ) {Y : Scheme.{0}}

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

end Godement

section FrobeniusGeneric

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {Γ : C ⥤ D} {P : C ⥤ C} [Γ.Additive] [P.Additive] (α : Γ ⟶ P ⋙ Γ)
  {RΓ : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D}
  (u : Γ.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶ DerivedCategory.Plus.Qh ⋙ RΓ)
  {E : DerivedCategory.Plus C ⥤ DerivedCategory.Plus C}
  (φ : P.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶ DerivedCategory.Plus.Qh ⋙ E)
  (N : RΓ ⟶ E ⋙ RΓ)

end FrobeniusGeneric

section Frobenius

variable (n : ℕ) {Y : Scheme.{0}} (σ : Y ⟶ Y) [IsIso σ]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

end Frobenius

section PullAug

variable {X Y : Scheme.{0}} (f : X ⟶ Y) (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Y)

end PullAug

section Pull

variable (n : ℕ) {Y : Scheme.{0}} (σ : Y ⟶ Y) [IsIso σ]

variable {S : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n} (β : (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n σ).obj S ⟶ S)

lemma _root_.WeilConjectures.CurveTrace.Trace.godementPull_forget :
    ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n).mapHomologicalComplex (ComplexShape.up ℤ)).map (WeilConjectures.CurveTrace.Trace.godementPull n σ β).hom =
      WeilConjectures.CurveTrace.Trace.godementPullAb n σ β :=
  ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n).mapHomologicalComplex (ComplexShape.up ℤ)).map_preimage _

end Pull

section FrobGodement

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

end FrobGodement

end WeilConjectures.CurveTrace.Trace

end

end

section

set_option Elab.async false

set_option maxHeartbeats 400000

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.TraceFormula.Glue.Native

theorem _root_.WeilConjectures.TraceFormula.Glue.Native.strictPullbackMap_refl_component
    {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E]
    (S : C ⥤ E) (T : C ⥤ C) [S.Additive] [T.Additive]
    (α : S ⟶ T ⋙ S) (K : CochainComplex.Plus C)
    (θ : T.mapCochainComplexPlus.obj K ⟶ K) (q : ℤ) :
    (WeilConjectures.CurveTrace.strictPullbackMap S T S α K
      (T.mapCochainComplexPlus.obj K) K (Iso.refl _) θ).hom.f q =
      α.app (K.obj.X q) ≫ S.map (θ.hom.f q) := by
  change (((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app K.obj ≫
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ S))
        (ComplexShape.up ℤ)).app K.obj).inv ≫
      (S.mapHomologicalComplex (ComplexShape.up ℤ)).map (𝟙 _) ≫
      (S.mapHomologicalComplex (ComplexShape.up ℤ)).map θ.hom).f q) = _
  erw [WeilConjectures.CurveTrace.mapComplexComp_refl_inv,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  rfl

theorem _root_.WeilConjectures.TraceFormula.Glue.Native.fourFactorComparison_hom_component
    {C D A B : Type*} [Category* C] [Category* D] [Category* A] [Category* B]
    [Abelian C] [Abelian D] [Abelian A] [Abelian B]
    (F : C ⥤ D) (Γ : D ⥤ A) (S : C ⥤ B) (V : B ⥤ A)
    [F.Additive] [Γ.Additive] [S.Additive] [V.Additive]
    (τ : S ⋙ V ≅ F ⋙ Γ) (K : CochainComplex C ℤ)
    (L : CochainComplex D ℤ)
    (φ : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ≅ L)
    (q : ℤ) :
    (((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso φ.symm ≪≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ Γ))
        (ComplexShape.up ℤ)).app K ≪≫
      (NatIso.mapHomologicalComplex τ.symm (ComplexShape.up ℤ)).app K ≪≫
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (S ⋙ V))
        (ComplexShape.up ℤ)).app K).symm).hom.f q) =
      Γ.map (φ.inv.f q) ≫ τ.inv.app (K.X q) := by
  change (((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map φ.inv ≫
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ Γ))
        (ComplexShape.up ℤ)).app K).hom ≫
      (NatIso.mapHomologicalComplex τ.symm (ComplexShape.up ℤ)).hom.app K ≫
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (S ⋙ V))
        (ComplexShape.up ℤ)).app K).inv).f q) = _
  erw [WeilConjectures.CurveTrace.mapComplexComp_refl_hom,
    WeilConjectures.CurveTrace.mapComplexComp_refl_inv,
    Category.id_comp, Category.comp_id]
  rfl

end WeilConjectures.TraceFormula.Glue.Native

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue.Native

open WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

end WeilConjectures.TraceFormula.Glue.Native

end

end

end

section

noncomputable section

set_option Elab.async false

set_option maxHeartbeats 400000

namespace WeilConjectures.TraceFormula.Glue.Native

open CategoryTheory

set_option maxHeartbeats 400000

lemma _root_.WeilConjectures.TraceFormula.Glue.Native.comparison_action_cancellation_three
    {C D B A : Type*} [Category* C] [Category* D] [Category* B] [Category* A]
    (F : C ⥤ D) (S : C ⥤ B) (V : B ⥤ A) (Γ : D ⥤ A)
    (P : C ⥤ C) (Q : D ⥤ D)
    (η : S ⋙ V ≅ F ⋙ Γ) (ε : P ⋙ F ≅ F ⋙ Q)
    (u : Γ ⟶ Q ⋙ Γ) (α : S ⟶ P ⋙ S)
    (x : C) (y : D) (e : F.obj x ≅ y) (b : P.obj x ⟶ x)
    {z₁ z₂ : D} (d₁ : Q.obj y ⟶ z₁) (d₂ : z₁ ⟶ z₂) (d₃ : z₂ ⟶ y)
    (hα : V.map (α.app x) =
      η.hom.app x ≫ u.app (F.obj x) ≫ Γ.map (ε.inv.app x) ≫ η.inv.app (P.obj x))
    (hβ : F.map b = ε.hom.app x ≫ Q.map e.hom ≫ d₁ ≫ d₂ ≫ d₃ ≫ e.inv) :
    (u.app y ≫ Γ.map d₁ ≫ Γ.map d₂ ≫ Γ.map d₃) ≫ (Γ.map e.inv ≫ η.inv.app x) =
      (Γ.map e.inv ≫ η.inv.app x) ≫ V.map (α.app x ≫ S.map b) := by
  simpa only [CategoryTheory.Functor.map_comp, Category.assoc] using
    WeilConjectures.TraceFormula.Glue.Native.comparison_action_cancellation F S V Γ P Q η ε u α x y e b (d₁ ≫ d₂ ≫ d₃) hα
      (by simpa only [Category.assoc] using hβ)

end WeilConjectures.TraceFormula.Glue.Native

namespace WeilConjectures.TraceFormula.Glue.Native

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) {Y : Scheme.{0}} (σ : Y ⟶ Y) [IsIso σ]


lemma _root_.WeilConjectures.TraceFormula.Glue.Native.nativeSectionsPullbackIso_forget_app (T : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n) :
    (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).map ((WeilConjectures.CurveTrace.CompactFrobenius.nativeSectionsPullbackIso n σ).hom.app T) =
      (WeilConjectures.CurveTrace.CoefficientComplex.nativeSectionsForgetToHomIso Y n).hom.app T ≫
        (WeilConjectures.CurveTrace.Godement.sectionsPullback σ).app ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n).obj T) ≫
        (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y)).map ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n σ).inv.app T) ≫
        (WeilConjectures.CurveTrace.CoefficientComplex.nativeSectionsForgetToHomIso Y n).inv.app ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n σ).obj T) := by
  have h := congrArg (fun t => t.app T) (WeilConjectures.CurveTrace.CompactFrobenius.nativeSectionsPullbackIso_forget n σ)
  simpa only [Functor.whiskeringRight_obj_map, Functor.whiskerRight_app,
    WeilConjectures.CurveTrace.CompactFrobenius.sectionsPullbackForgetIso, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom, Iso.symm_hom,
    Functor.associator_hom_app, Functor.associator_inv_app, asIso_hom,
    Category.id_comp, Category.comp_id] using h


lemma _root_.WeilConjectures.TraceFormula.Glue.Native.godementPull_forget_component (S : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n)
    (β : (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n σ).obj S ⟶ S) (q : ℤ) :
    (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n).map ((WeilConjectures.CurveTrace.Trace.godementPull n σ β).hom.f q) =
      (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n σ).hom.app ((WeilConjectures.CurveTrace.Trace.godementNative n S).X q) ≫
      (FiniteFields.Etale.smallEtalePullback σ).map ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.liftComplexForgetIso Y n (WeilConjectures.CurveTrace.Trace.godementCat n S)).hom.f q) ≫
      (WeilConjectures.CurveTrace.mapExtendIso (FiniteFields.Etale.smallEtalePullback σ) (WeilConjectures.CurveTrace.Godement.Normalized.complex Y ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n).obj S))).hom.f q ≫
      (extendMap (WeilConjectures.CurveTrace.Godement.normalizedComplexBaseChange σ ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n).obj S)) ComplexShape.embeddingUpNat).f q ≫
      (extendMap ((WeilConjectures.CurveTrace.Godement.Normalized.complexFunctor Y).map (WeilConjectures.CurveTrace.Trace.betaAb n σ β)) ComplexShape.embeddingUpNat).f q ≫
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.liftComplexForgetIso Y n (WeilConjectures.CurveTrace.Trace.godementCat n S)).inv.f q := by
  simpa only [Functor.mapHomologicalComplex_map_f, WeilConjectures.CurveTrace.Trace.godementPullAb, HomologicalComplex.comp_f,
    WeilConjectures.CurveTrace.Trace.pullForgetHC, HomologicalComplex.Hom.isoOfComponents_hom_f, Iso.app_hom, Category.assoc] using
    HomologicalComplex.congr_hom (WeilConjectures.CurveTrace.Trace.godementPull_forget n σ β) q

end WeilConjectures.TraceFormula.Glue.Native

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Lam

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves WeilConjectures.Etale.hasDerivedCategoryModuleCat

section N1

variable (n : ℕ) {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k))

end N1

section NdAux

variable {m : ℕ}

end NdAux

section NdCore

variable (n : ℕ) {Y : Scheme.{0}}

set_option Elab.async false in
set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem _root_.solution (σ : Y ⟶ Y) [IsIso σ] (S : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n)
    (β : (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n σ).obj S ⟶ S) :
    (WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient σ ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n).obj S) (WeilConjectures.CurveTrace.Trace.betaAb n σ β)).hom ≫
        (WeilConjectures.TraceFormula.Glue.godementSectionsForgetIso n S).hom =
      (WeilConjectures.TraceFormula.Glue.godementSectionsForgetIso n S).hom ≫
        ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (WeilConjectures.CurveTrace.strictPullbackMap (WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n) (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n σ) (WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n)
            (WeilConjectures.CurveTrace.CompactFrobenius.nativeSectionsPullbackIso n σ).hom (WeilConjectures.CurveTrace.Trace.godementPlus n S) _ _ (Iso.refl _)
            (WeilConjectures.CurveTrace.Trace.godementPull n σ β)).hom := by
  let F := WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n
  let Γ := WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y)
  let V := forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}
  let P := WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n σ
  let Q := FiniteFields.Etale.smallEtalePullback σ
  let K := WeilConjectures.CurveTrace.Trace.godementNative n S
  let L := WeilConjectures.CurveTrace.Godement.Normalized.extended Y (F.obj S)
  let τ := WeilConjectures.CurveTrace.CoefficientComplex.nativeSectionsForgetToHomIso Y n
  let φ := WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.liftComplexForgetIso Y n (WeilConjectures.CurveTrace.Trace.godementCat n S)
  apply HomologicalComplex.hom_ext
  intro q
  have hα := WeilConjectures.TraceFormula.Glue.Native.nativeSectionsPullbackIso_forget_app n σ (K.X q)
  have hβ := WeilConjectures.TraceFormula.Glue.Native.godementPull_forget_component n σ S β q
  have ht := WeilConjectures.TraceFormula.Glue.Native.comparison_action_cancellation_three F (WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n) V Γ P Q τ
    (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n σ) (WeilConjectures.CurveTrace.Godement.sectionsPullback σ)
    (WeilConjectures.CurveTrace.CompactFrobenius.nativeSectionsPullbackIso n σ).hom (K.X q) (L.X q)
    ((HomologicalComplex.eval _ (ComplexShape.up ℤ) q).mapIso φ)
    ((WeilConjectures.CurveTrace.Trace.godementPull n σ β).hom.f q)
    ((WeilConjectures.CurveTrace.mapExtendIso Q (WeilConjectures.CurveTrace.Godement.Normalized.complex Y (F.obj S))).hom.f q)
    ((extendMap (WeilConjectures.CurveTrace.Godement.normalizedComplexBaseChange σ (F.obj S)) ComplexShape.embeddingUpNat).f q)
    ((extendMap ((WeilConjectures.CurveTrace.Godement.Normalized.complexFunctor Y).map (WeilConjectures.CurveTrace.Trace.betaAb n σ β)) ComplexShape.embeddingUpNat).f q) hα
    (by exact hβ)
  have hφ := WeilConjectures.TraceFormula.Glue.Native.fourFactorComparison_hom_component F Γ (WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n) V τ K L φ q
  have hab := WeilConjectures.TraceFormula.Glue.Native.strictPullbackCoefficient_component σ (F.obj S) (WeilConjectures.CurveTrace.Trace.betaAb n σ β) q
  have hn := WeilConjectures.TraceFormula.Glue.Native.strictPullbackMap_refl_component (WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n) P
    (WeilConjectures.CurveTrace.CompactFrobenius.nativeSectionsPullbackIso n σ).hom (WeilConjectures.CurveTrace.Trace.godementPlus n S) (WeilConjectures.CurveTrace.Trace.godementPull n σ β) q
  have hleft := congrArg₂
    (fun (a : Γ.obj (L.X q) ⟶ Γ.obj (L.X q))
      (b : Γ.obj (L.X q) ⟶ V.obj ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n).obj (K.X q))) => a ≫ b) hab hφ
  have hright := congrArg₂
    (fun (a : Γ.obj (L.X q) ⟶ V.obj ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n).obj (K.X q)))
      (b : V.obj ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n).obj (K.X q)) ⟶ V.obj ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n).obj (K.X q))) => a ≫ b)
    hφ (congrArg (fun (a : (WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n).obj (K.X q) ⟶ (WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n).obj (K.X q)) => V.map a) hn)
  have hmid := ht.trans hright.symm
  have hwhole := hleft.trans hmid
  exact hwhole

end NdCore

section Nd

end Nd

end WeilConjectures.TraceFormula.Glue

end

end
