-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusCh.adCent_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:09:51.513652+00:00
-- url     : https://prove2.me/submissions/46c50a53-839d-4626-88c0-10bc27c41542

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_b5.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSdot
import Definitions.hex_5d.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCyclicVectorOfSeparableStatement
import Definitions.hex_d3.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteOfCommuteCyclicMatrixStatement
import Definitions.hex_94.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutePolynomialOfMemCentralizerStatement
import Definitions.hex_0e.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPolynomialProjectionInvariantStatement
import Definitions.hex_74.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveIdempotentsSeparatingStatement
import Definitions.hex_bc.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLatticeDecompositionStatement
import Definitions.hex_f7.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvolutionAdjoinNormStatement
import Definitions.hex_ea.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RangeIsotropicIffInvolutionMulZeroStatement
import Definitions.hex_86.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LambdaInvolutionNegStatement
import Definitions.hex_70.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeMulIdempotentRangeStatement
import Definitions.hex_10.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogAbsEqLogIdeleModuleStatement
import Definitions.hex_2b.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnLambdaSubgroupStatement
import Definitions.hex_57.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEpsilonCentralizerBoundStatement
import Definitions.hex_b2.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralizerCompactReductionStatement
import Definitions.hex_ba.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AevalTranspose
import Theorems.hex_7e.hex_59.Thm_GlobalTheory_CompanionTheory_TorusCh_commute_of_mem
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9e.hex_ad.Thm_GlobalTheory_T_commute_of_commute_cyclic_matrix
import Theorems.hex_7c.hex_03.Thm_GlobalTheory_T_exists_cyclic_vector_of_separable
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.TorusCh
theorem _root_.solution (d : GL (Fin n) E) (hd : IsRegD d) (t t' : GA E n) (ht : t ∈ adCent d) (ht' : t' ∈ adCent d) :
    t * t' = t' * t := by
  obtain ⟨v, hv⟩ := GlobalTheory.T.exists_cyclic_vector_of_separable E n (nrm d).val hd
  have hγ : IsPol (nrm d).val (nrm d).val := ⟨X, (aeval_X _).symm⟩
  exact Units.ext (GlobalTheory.T.commute_of_commute_cyclic_matrix E (Ad E) n (nrm d).val v hv t.val t'.val
    (commute_of_mem d t ht _ hγ) (commute_of_mem d t' ht' _ hγ))
end GlobalTheory.CompanionTheory.TorusCh
