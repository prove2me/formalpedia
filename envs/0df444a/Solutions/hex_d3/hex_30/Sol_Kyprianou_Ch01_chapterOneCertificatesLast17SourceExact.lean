-- Prove2me | solution 1 for Kyprianou.Ch01.chapterOneCertificatesLast17SourceExact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-16T20:10:57.135046+00:00
-- url     : https://prove2.me/submissions/56203d43-55d4-4dc1-a19d-6563bc8ea6f8

import Definitions.hex_ce.hex_62.Def_Kyprianou_Ch01_All67CertificatesTargetedV3
import Theorems.hex_6a.hex_1c.Thm_Kyprianou_Ch01_branchingOneAncestorGeneratorFromRates
import Theorems.hex_06.hex_59.Thm_Kyprianou_Ch01_levyTripletExponentSignBridgeTargetedV2
import Theorems.hex_5f.hex_06.Thm_Kyprianou_Ch01_continuousRepresentativeForAlmostSurePaths
import Theorems.hex_ef.hex_fb.Thm_ProbabilityTheory_IsLevyProcess_isInfinitelyDivisible_marginal
import Theorems.hex_e9.hex_7f.Thm_ProbabilityTheory_IsLevyProcess_charFun_eq_exp_mul
import Theorems.hex_09.hex_20.Thm_ProbabilityTheory_IsPoissonProcess_isLevyProcess
import Theorems.hex_54.hex_d4.Thm_levy_foundations_poissonLaw_infinitelyDivisible
import Theorems.hex_74.hex_d4.Thm_ProbabilityTheory_compoundPoisson_ae_isCadlag
import Theorems.hex_e2.hex_a8.Thm_levy_foundations_compoundPoissonMarginalInfinitelyDivisible
import Theorems.hex_51.hex_8f.Thm_MarkovProcess_isBrownianReal_brownianMotion
import Theorems.hex_9f.hex_a7.Thm_Kyprianou_Ch01_brownianRealExponentialMartingale
import Theorems.hex_09.hex_9c.Thm_Kyprianou_Ch01_brownianDiscountedUpperPassage
import Theorems.hex_56.hex_23.Thm_Kyprianou_Ch01_firstUpperPassageNaturalRightStoppingContinuousV2
import Theorems.hex_41.hex_10.Thm_Kyprianou_Ch01_stableGammaIntegralComplexExtensionV2
import Theorems.hex_17.hex_f9.Thm_Kyprianou_Ch01_inverseGaussianFullLevyTripletV2
import Theorems.hex_27.hex_af.Thm_Kyprianou_Ch01_brownianFirstPassageStableParametersV2
import Theorems.hex_98.hex_3f.Thm_Kyprianou_Ch01_mg1IdleJointLawsExercise19vV2
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

set_option maxRecDepth 4000
open Kyprianou.Ch01
set_option autoImplicit false
universe u v

theorem solution :
    certificate_branchingOneAncestorGeneratorFromRates ∧
    certificate_levyTripletExponentSignBridgeReviewed ∧
    certificate_continuousRepresentativeForAlmostSurePaths.{u} ∧
    certificate_reuse_ProbabilityTheory_IsLevyProcess_isInfinitelyDivisible_marginal.{u, v} ∧
    certificate_reuse_ProbabilityTheory_IsLevyProcess_charFun_eq_exp_mul.{u, v} ∧
    certificate_reuse_ProbabilityTheory_IsPoissonProcess_isLevyProcess.{u} ∧
    certificate_reuse_levy_foundations_poissonLaw_infinitelyDivisible ∧
    certificate_reuse_ProbabilityTheory_compoundPoisson_ae_isCadlag.{u} ∧
    certificate_reuse_levy_foundations_compoundPoissonMarginalInfinitelyDivisible.{u} ∧
    certificate_reuse_MarkovProcess_isBrownianReal_brownianMotion ∧
    certificate_brownianRealExponentialMartingale.{u} ∧
    certificate_brownianDiscountedUpperPassage.{u} ∧
    certificate_firstUpperPassageNaturalRightStoppingContinuousV2.{u} ∧
    certificate_stableGammaIntegralComplexExtensionV2 ∧
    certificate_inverseGaussianFullLevyTripletV2 ∧
    certificate_brownianFirstPassageStableParametersV2.{u} ∧
    certificate_mg1IdleJointLawsExercise19vV2.{u} := by
  exact ⟨
    @branchingOneAncestorGeneratorFromRates, @levyTripletExponentSignBridgeTargetedV2,
    @continuousRepresentativeForAlmostSurePaths,
    @ProbabilityTheory.IsLevyProcess.isInfinitelyDivisible_marginal,
    @ProbabilityTheory.IsLevyProcess.charFun_eq_exp_mul,
    @ProbabilityTheory.IsPoissonProcess.isLevyProcess,
    @levy_foundations_poissonLaw_infinitelyDivisible,
    @ProbabilityTheory.compoundPoisson_ae_isCadlag,
    @levy_foundations_compoundPoissonMarginalInfinitelyDivisible,
    @MarkovProcess.isBrownianReal_brownianMotion, @brownianRealExponentialMartingale,
    @brownianDiscountedUpperPassage, @firstUpperPassageNaturalRightStoppingContinuousV2,
    @stableGammaIntegralComplexExtensionV2, @inverseGaussianFullLevyTripletV2,
    @brownianFirstPassageStableParametersV2, @mg1IdleJointLawsExercise19vV2
  ⟩
