-- Prove2me | Theorems.hex_14.hex_36.Thm_GlobalTheory_CompanionTheory_EulerThree_HalfWt_unr_inv
-- name    : GlobalTheory.CompanionTheory.EulerThree.HalfWt.unr_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:55.181476+00:00
-- url     : https://prove2.me/theorems/143650b7-c6a6-552e-90fa-de09dce43fbb
-- title:
--   Half Wt: unr inv
-- statement:
--   The Half Wt construction uses the unr inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLFactorRankThreeUnramified.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLFactorRankThreeUnramified.lean#L22-L26

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
import Definitions.hex_97.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorRankThreeUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerThree GlobalTheory.CompanionTheory.EulerThree.HalfWt
open GlobalTheory.CompanionTheory.EulerThree

theorem GlobalTheory.CompanionTheory.EulerThree.HalfWt.unr_inv {v : Pl} {μ : (Qv v)ˣ →* ℂˣ} (hμ : IsUnramifiedChar μ) :
    IsUnramifiedChar μ⁻¹ := by sorry
