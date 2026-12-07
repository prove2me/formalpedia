-- Prove2me | Theorems.hex_04.hex_58.Thm_GlobalTheory_CompanionTheory_Unfolding_tsum_cosets
-- name    : GlobalTheory.CompanionTheory.Unfolding.tsum_cosets
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:51.059836+00:00
-- url     : https://prove2.me/theorems/04588ff3-6d26-5d67-92af-151bd8bc1129
-- title:
--   Unfolding: tsum cosets
-- statement:
--   The Unfolding construction uses the tsum cosets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepresentsTransferOneOne.lean#L288-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepresentsTransferOneOne.lean#L288-L314

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_08.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepresentsTransferOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory CongruenceSubgroup Filter Topology ModularGroup
open scoped MatrixGroups ModularForm Modular ENNReal
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Unfolding
variable {L : ℕ}

theorem GlobalTheory.CompanionTheory.Unfolding.tsum_cosets (hL : 2 ≤ L) {γ : Idx L → SL(2, ℤ)}
    (hγ : ∀ p, γ p 1 0 = L * p.1.2 ∧ γ p 1 1 = p.1.1) {F : ℍ → ℂ}
    (hF : ∀ z, F ((1 : ℝ) +ᵥ z) = F z) (w : ℍ)
    (hs : Summable fun g : Gamma0 L => strip.indicator F ((g : SL(2, ℤ)) • w)) :
    ∑' g : Gamma0 L, strip.indicator F ((g : SL(2, ℤ)) • w) = 2 * ∑' p, F (γ p • w) := by sorry
