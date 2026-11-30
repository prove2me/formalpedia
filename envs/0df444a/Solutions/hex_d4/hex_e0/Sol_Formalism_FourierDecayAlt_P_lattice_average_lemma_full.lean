-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.lattice_average_lemma_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:43:03.307554+00:00
-- url     : https://prove2.me/submissions/a6f35630-8108-4bf0-81ef-c5cdacb4a843

import Definitions.hex_ae.hex_a9.Def_Formalism_HermitianCurvature_ThetaExistenceInductiveFromPieces
import Definitions.hex_73.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TripleForm
import Definitions.hex_68.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ColumnOperationTripleForm
import Definitions.hex_79.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CharacterOrthogonalityDual
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Definitions.hex_27.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelPropertiesOfHypotheses
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_38.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelExplicitFormula
import Definitions.hex_08.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LatticeAverageIdentity
import Definitions.hex_ca.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelProperties
import Definitions.hex_3d.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondVanishingOffRing
import Definitions.hex_80.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialMeansOrthogonal
import Definitions.hex_46.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PosSemidefEntryBound
import Definitions.hex_f7.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralLatticeRefinementIdentity
import Definitions.hex_6b.hex_71.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModulusLocallyConstant
import Definitions.hex_14.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EqZeroOfIdealCompact
import Definitions.hex_25.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaussSumModulusOfLattice
import Definitions.hex_85.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaussIndexIndependentOfChoice
import Definitions.hex_81.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramKernelHermitian
import Definitions.hex_46.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PadicChangeOfVariables
import Definitions.hex_db.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AveragedVectorChoices
import Definitions.hex_af.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AveragedKernelSums
import Definitions.hex_d9.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdicNeighbourhood
import Definitions.hex_db.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubmoduleMultiplication
import Definitions.hex_5e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralReduction
import Definitions.hex_eb.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoBlockPoint
import Definitions.hex_49.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelScalingBack
import Definitions.hex_53.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HenselRootsBounded
import Definitions.hex_1c.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HessianScalingIntegrals
import Definitions.hex_44.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermSumLattices
import Definitions.hex_6c.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeanPositiveSemidefinite
import Definitions.hex_a1.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FiniteClassesPositiveSums
import Definitions.hex_03.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeanNormSquaredBound
import Definitions.hex_70.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealPowerIdentities
import Definitions.hex_1a.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermExpansionOfSteps
import Definitions.hex_d7.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FiniteSumSwap
import Definitions.hex_b9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermExpansionMatrixFunction
import Theorems.hex_fa.hex_c2.Thm_Formalism_FourierDecayAlt_P_gauss_hessian_index_exists
import Theorems.hex_4b.hex_c0.Thm_Formalism_FourierDecayAlt_P_padic_stationary_phase
import Theorems.hex_3a.hex_3d.Thm_Formalism_FourierDecayAlt_P_germ_expansion_matrix_function
import Theorems.hex_56.hex_8d.Thm_Formalism_FourierDecayAlt_P_germ_expansion_with_head
import Theorems.hex_f6.hex_72.Thm_Formalism_FourierDecayAlt_P_germ_kernel_expansion
import Theorems.hex_f5.hex_9f.Thm_Formalism_FourierDecayAlt_P_germ_identity_bis
import Theorems.hex_14.hex_2f.Thm_Formalism_FourierDecayAlt_P_theta_omega_bound
import Theorems.hex_b7.hex_22.Thm_Formalism_FourierDecayAlt_P_lattice_average_induction
import Theorems.hex_60.hex_0b.Thm_Formalism_FourierDecayAlt_P_added_block_kernel_block_diagonal
import Theorems.hex_bb.hex_49.Thm_Formalism_FourierDecayAlt_P_added_block_kernel_support
import Theorems.hex_01.hex_20.Thm_Formalism_FourierDecayAlt_P_admissible_gauss_sum_small
import Theorems.hex_0d.hex_b5.Thm_Formalism_FourierDecayAlt_P_annihilatorCharacters
import Theorems.hex_c1.hex_b1.Thm_Formalism_FourierDecayAlt_P_averageBound
import Theorems.hex_6b.hex_10.Thm_Formalism_FourierDecayAlt_P_averaged_kernel_parseval
import Theorems.hex_81.hex_36.Thm_Formalism_FourierDecayAlt_P_averaged_kernel_periodic_psd
import Theorems.hex_26.hex_87.Thm_Formalism_FourierDecayAlt_P_averaged_vector_choices_exist
import Theorems.hex_1f.hex_5b.Thm_Formalism_FourierDecayAlt_P_averaged_vector_norm_bound
import Theorems.hex_d9.hex_14.Thm_Formalism_FourierDecayAlt_P_boundedSubsequence
import Theorems.hex_6b.hex_c2.Thm_Formalism_FourierDecayAlt_P_characterMean
import Theorems.hex_c8.hex_96.Thm_Formalism_FourierDecayAlt_P_characterOrthogonality
import Theorems.hex_01.hex_6f.Thm_Formalism_FourierDecayAlt_P_characterOrthogonalityDual
import Theorems.hex_16.hex_36.Thm_Formalism_FourierDecayAlt_P_cokernel_card_inverse_modulus
import Theorems.hex_1e.hex_9b.Thm_Formalism_FourierDecayAlt_P_compactOpenChoice
import Theorems.hex_ca.hex_12.Thm_Formalism_FourierDecayAlt_P_crossTermsVanish
import Theorems.hex_05.hex_a0.Thm_Formalism_FourierDecayAlt_P_cut_posSemidef
import Theorems.hex_d2.hex_2a.Thm_Formalism_FourierDecayAlt_P_doubleMeanSplit
import Theorems.hex_91.hex_ec.Thm_Formalism_FourierDecayAlt_P_finite_family_truncation_module
import Theorems.hex_3a.hex_95.Thm_Formalism_FourierDecayAlt_P_first_kernel_explicit_formula
import Theorems.hex_15.hex_88.Thm_Formalism_FourierDecayAlt_P_first_kernel_gram_property
import Theorems.hex_56.hex_bb.Thm_Formalism_FourierDecayAlt_P_first_kernel_parseval
import Theorems.hex_6b.hex_38.Thm_Formalism_FourierDecayAlt_P_first_kernel_periodic
import Theorems.hex_bf.hex_74.Thm_Formalism_FourierDecayAlt_P_first_theta_equals_first_kernel
import Theorems.hex_9f.hex_7a.Thm_Formalism_FourierDecayAlt_P_first_theta_kernel_equality
import Theorems.hex_50.hex_0c.Thm_Formalism_FourierDecayAlt_P_gauss_index_independent_of_choice
import Theorems.hex_4a.hex_ee.Thm_Formalism_FourierDecayAlt_P_gauss_sum_modulus_of_lattice
import Theorems.hex_c6.hex_74.Thm_Formalism_FourierDecayAlt_P_gramKernelHermitian
import Theorems.hex_0e.hex_73.Thm_Formalism_FourierDecayAlt_P_gramRealisation
import Theorems.hex_89.hex_db.Thm_Formalism_FourierDecayAlt_P_gram_equality_of_vectors
import Theorems.hex_e8.hex_72.Thm_Formalism_FourierDecayAlt_P_head_reduction_lemma
import Theorems.hex_14.hex_76.Thm_Formalism_FourierDecayAlt_P_head_size_add_block
import Theorems.hex_76.hex_01.Thm_Formalism_FourierDecayAlt_P_head_size_one_in_GL
import Theorems.hex_3d.hex_07.Thm_Formalism_FourierDecayAlt_P_heads_distinct_determinant_orthogonal
import Theorems.hex_b8.hex_20.Thm_Formalism_FourierDecayAlt_P_integral_field_refinement
import Theorems.hex_dd.hex_f9.Thm_Formalism_FourierDecayAlt_P_integral_lattice_refinement_identity
import Theorems.hex_e7.hex_36.Thm_Formalism_FourierDecayAlt_P_integral_points_finite
import Theorems.hex_9c.hex_3f.Thm_Formalism_FourierDecayAlt_P_kernel_as_coset_sum
import Theorems.hex_91.hex_75.Thm_Formalism_FourierDecayAlt_P_kernel_block_diagonal_by_modulus
import Theorems.hex_02.hex_f2.Thm_Formalism_FourierDecayAlt_P_kernel_gram_property
import Theorems.hex_f8.hex_36.Thm_Formalism_FourierDecayAlt_P_lattice_average_identity
import Theorems.hex_63.hex_40.Thm_Formalism_FourierDecayAlt_P_lattice_average_lemma_from_parts
import Theorems.hex_7d.hex_84.Thm_Formalism_FourierDecayAlt_P_lattice_family_finite
import Theorems.hex_d6.hex_18.Thm_Formalism_FourierDecayAlt_P_modulusLocallyConstant
import Theorems.hex_24.hex_25.Thm_Formalism_FourierDecayAlt_P_modulus_positive_multiplicative
import Theorems.hex_ed.hex_6f.Thm_Formalism_FourierDecayAlt_P_morseLemma
import Theorems.hex_e4.hex_70.Thm_Formalism_FourierDecayAlt_P_nonStationary
import Theorems.hex_97.hex_94.Thm_Formalism_FourierDecayAlt_P_orbital_integral_change_of_variables
import Theorems.hex_95.hex_29.Thm_Formalism_FourierDecayAlt_P_orthogonalMeanNorm
import Theorems.hex_e0.hex_c1.Thm_Formalism_FourierDecayAlt_P_orthogonal_lattice_properties
import Theorems.hex_20.hex_11.Thm_Formalism_FourierDecayAlt_P_oscillatory_integral_invariant
import Theorems.hex_1e.hex_a7.Thm_Formalism_FourierDecayAlt_P_padic_change_of_variables
import Theorems.hex_68.hex_a0.Thm_Formalism_FourierDecayAlt_P_parsevalGroup_statement
import Theorems.hex_c6.hex_8c.Thm_Formalism_FourierDecayAlt_P_partialMeansOrthogonal
import Theorems.hex_16.hex_9e.Thm_Formalism_FourierDecayAlt_P_phase_difference_estimate
import Theorems.hex_e1.hex_a7.Thm_Formalism_FourierDecayAlt_P_phase_hessian_determinant
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_phase_locally_constant
import Theorems.hex_76.hex_ae.Thm_Formalism_FourierDecayAlt_P_posSemidefClosed
import Theorems.hex_2d.hex_85.Thm_Formalism_FourierDecayAlt_P_posSemidefEntryBound
import Theorems.hex_ae.hex_b0.Thm_Formalism_FourierDecayAlt_P_rootCorrection
import Theorems.hex_9a.hex_23.Thm_Formalism_FourierDecayAlt_P_rootCutStable
import Theorems.hex_75.hex_45.Thm_Formalism_FourierDecayAlt_P_rootStableExhaustion
import Theorems.hex_6f.hex_10.Thm_Formalism_FourierDecayAlt_P_rootsFinite
import Theorems.hex_05.hex_47.Thm_Formalism_FourierDecayAlt_P_rootsSeparated
import Theorems.hex_a4.hex_04.Thm_Formalism_FourierDecayAlt_P_second_gram_and_vanishing
import Theorems.hex_57.hex_18.Thm_Formalism_FourierDecayAlt_P_second_gram_property
import Theorems.hex_2c.hex_27.Thm_Formalism_FourierDecayAlt_P_second_vanishing_off_ring
import Theorems.hex_39.hex_50.Thm_Formalism_FourierDecayAlt_P_shiftSmall_statement
import Theorems.hex_09.hex_f2.Thm_Formalism_FourierDecayAlt_P_shiftUnit_statement
import Theorems.hex_37.hex_44.Thm_Formalism_FourierDecayAlt_P_smallModules
import Theorems.hex_a1.hex_41.Thm_Formalism_FourierDecayAlt_P_smallUnits
import Theorems.hex_db.hex_11.Thm_Formalism_FourierDecayAlt_P_square_near_unit
import Theorems.hex_44.hex_dc.Thm_Formalism_FourierDecayAlt_P_thetaAverageLower
import Theorems.hex_e0.hex_52.Thm_Formalism_FourierDecayAlt_P_tripleForm
import Theorems.hex_ff.hex_07.Thm_Formalism_FourierDecayAlt_P_triple_form_end_identity
import Theorems.hex_32.hex_2c.Thm_Formalism_FourierDecayAlt_P_truncated_average_norm_formula
import Theorems.hex_52.hex_2a.Thm_Formalism_FourierDecayAlt_P_volume_scaling_identity
import Theorems.hex_c7.hex_75.Thm_Formalism_FourierDecayAlt_P_zero_kernel_all_ones


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.A5 Formalism.FourierDecayAlt.A6
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.A5.LemmaA := by
  have h := lattice_average_lemma_from_parts
  unfold Formalism.FourierDecayAlt.A5.LemmaAAssemble at h
  apply h <;> clear h <;> try (first
      | exact a6x_kpGram_proof
      | exact kernel_gram_property
      | exact a6x_modMul_proof
      | exact modulus_positive_multiplicative
      | exact a6x_tripleForm_proof
      | exact tripleForm
      | exact a6x_avgClaim_proof
      | exact lattice_average_identity
      | exact a6x_tTEnd_proof
      | exact triple_form_end_identity
      | exact a6x_a2_proof
      | exact second_gram_and_vanishing
      | exact a6x_n1Formula_proof
      | exact first_kernel_explicit_formula
      | exact a6x_intFinite_proof
      | exact integral_points_finite
      | exact a6x_charOrthDual_proof
      | exact characterOrthogonalityDual
      | exact a6x_charOrth_proof
      | exact characterOrthogonality
      | exact a6x_cokerCard_proof
      | exact cokernel_card_inverse_modulus
      | exact a6x_a2Gram_proof
      | exact second_gram_property
      | exact a6x_n1Periodic_proof
      | exact first_kernel_periodic
      | exact a6x_n1Gram_proof
      | exact first_kernel_gram_property
      | exact a6x_n1Parseval_proof
      | exact first_kernel_parseval
      | exact a6x_nsSupport_proof
      | exact added_block_kernel_support
      | exact a6x_nsBlockDiag_proof
      | exact added_block_kernel_block_diagonal
      | exact a6x_n0Ones_proof
      | exact zero_kernel_all_ones
      | exact a6x_th1Eq_proof
      | exact first_theta_kernel_equality
      | exact a6x_a13OneEq_proof
      | exact first_theta_equals_first_kernel
      | exact a6x_a13Step_proof
      | exact lattice_average_induction
      | exact a6x_lemmaA_proof
      | exact solution
      | exact doubleMeanSplit
      | exact a5x_meanSplit_proof
      | exact partialMeansOrthogonal
      | exact a5x_pOrth_proof
      | exact orthogonalMeanNorm
      | exact a5x_orthNorm_proof
      | exact averageBound
      | exact a5x_avgBound_proof
      | exact gauss_sum_modulus_of_lattice
      | exact a5x_gaussModulus_proof
      | exact gauss_index_independent_of_choice
      | exact a5x_gaussIndep_proof
      | exact phase_hessian_determinant
      | exact a5x_hessDet_proof
      | exact volume_scaling_identity
      | exact a5x_volScale_proof
      | exact gauss_hessian_index_exists
      | exact a5x_gaussHess_proof
      | exact admissible_gauss_sum_small
      | exact a5x_gaussAdmSmall_proof
      | exact gramRealisation
      | exact gram_realise_cut
      | exact padic_stationary_phase
      | exact a5x_stationaryPhase_proof
      | exact germ_expansion_matrix_function
      | exact a5x_germPhi_proof
      | exact germ_expansion_with_head
      | exact a5x_germ_proof
      | exact germ_kernel_expansion
      | exact a5x_germKernel_proof
      | exact germ_identity_bis
      | exact a5x_germIdentity_proof
      | exact theta_omega_bound
      | exact a5x_thOm_proof
      | exact nonStationary
      | exact a5x_nonStationary_proof
      | exact morseLemma
      | exact a5x_morseLemma_proof
      | exact integral_field_refinement
      | exact a5x_intKRefine_proof
      | exact rootsFinite
      | exact a5x_rootsFinite_proof
      | exact compactOpenChoice
      | exact a5x_latChoice_proof
      | exact orthogonal_lattice_properties
      | exact a5x_perpLat_proof
      | exact modulusLocallyConstant
      | exact a5x_modLocConst_proof
      | exact oscillatory_integral_invariant
      | exact a5x_oscInvariant_proof
      | exact rootsSeparated
      | exact a5x_rootsSeparated_proof
      | exact smallModules
      | exact a5x_smallModules_proof
      | exact lattice_family_finite
      | exact a5x_latFinite_proof
      | exact finite_family_truncation_module
      | exact a5x_supportModule_proof
      | exact head_size_one_in_GL
      | exact a5x_cSizeOne_proof
      | exact rootStableExhaustion
      | exact a5x_exhaust_proof
      | exact posSemidefEntryBound
      | exact a5x_pSDEntryBound_proof
      | exact posSemidefClosed
      | exact a5x_pSDClosed_proof
      | exact boundedSubsequence
      | exact a5x_boundedSubseq_proof
      | exact parsevalGroup_statement
      | exact a5x_parsevalGroup_proof
      | exact orbital_integral_change_of_variables
      | exact a5x_oscReduction_proof
      | exact head_reduction_lemma
      | exact a5x_headReduction_proof
      | exact kernel_as_coset_sum
      | exact a5x_kpFromBB_proof
      | exact gramKernelHermitian
      | exact a5x_kpHerm_proof
      | exact a6x_a2Vanish_proof
      | exact second_vanishing_off_ring
      | exact shiftUnit_statement
      | exact a5x_shiftUnit_proof
      | exact shiftSmall_statement
      | exact a5x_shiftSmall_proof
      | exact rootCutStable
      | exact a5x_cutSame_proof
      | exact rootCorrection
      | exact a5x_rootCorr_proof
      | exact square_near_unit
      | exact a5x_squareNear_proof
      | exact phase_difference_estimate
      | exact a5x_phaseDiff_proof
      | exact phase_locally_constant
      | exact a5x_locConst_proof
      | exact integral_lattice_refinement_identity
      | exact a5x_intLatRefine_proof
      | exact padic_change_of_variables
      | exact a5x_changeVar_proof
      | exact crossTermsVanish
      | exact a5x_crossVanish_proof
      | exact averaged_vector_choices_exist
      | exact a5x_avgDataExists_proof
      | exact smallUnits
      | exact a5x_smallUnits_proof
      | exact gram_equality_of_vectors
      | exact a5x_uGramEq_proof
      | exact averaged_vector_norm_bound
      | exact a5x_uNormBound_proof
      | exact cut_posSemidef
      | exact a5x_cutPSD_proof
      | exact heads_distinct_determinant_orthogonal
      | exact a5x_uBlock_proof
      | exact head_size_add_block
      | exact a5x_cSizeAddBlock_proof
      | exact a6x_kpBlockDiag_proof
      | exact kernel_block_diagonal_by_modulus
      | exact annihilatorCharacters
      | exact a5x_perpDual_proof
      | exact characterMean
      | exact a5x_charMean_proof
      | exact truncated_average_norm_formula
      | exact a5x_cutNormEval_proof
      | exact thetaAverageLower
      | exact a5x_thxLower_proof
      | exact averaged_kernel_periodic_psd
      | exact a5x_thxBasic_proof
      | exact averaged_kernel_parseval
      | exact a5x_thxSum_proof)
end Formalism.FourierDecayAlt.P
