-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CV.LocP.theta_phiU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:12:03.444426+00:00
-- url     : https://prove2.me/submissions/c7902bc6-7f71-407a-ba59-a426b25e7bba

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_17.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormOneMulCompactOfTwistedNormCompact
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_df.hex_b4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DensityPointOfCornerSimple
import Definitions.hex_0e.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_IsCompactEntryBall
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_00.hex_64.Thm_GlobalTheory_Tw_Model_Phi_conjTranspose
import Theorems.hex_95.hex_97.Thm_PositivityTheory_Rg_BcB_thetaR_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open scoped Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV PositivityTheory.Rg.BcB.CV.LocP
variable {n : ℕ}
namespace PositivityTheory.Rg.BcB.CV.LocP
theorem _root_.solution : thetaR (starRingEnd ℂ) n (phiU n) = phiU n := by
  apply Units.ext
  rw [thetaR_val]
  change (((GlobalTheory.Tw.Phi n ℂ)ᵀ).map (starRingEnd ℂ))ᵀ = GlobalTheory.Tw.Phi n ℂ
  have h := GlobalTheory.Tw.Model.Phi_conjTranspose (n := n) (R := ℂ)
  have h2 : ((GlobalTheory.Tw.Phi n ℂ)ᵀ).map (starRingEnd ℂ) = (GlobalTheory.Tw.Phi n ℂ)ᵀ := h
  rw [h2, Matrix.transpose_transpose]
end PositivityTheory.Rg.BcB.CV.LocP
