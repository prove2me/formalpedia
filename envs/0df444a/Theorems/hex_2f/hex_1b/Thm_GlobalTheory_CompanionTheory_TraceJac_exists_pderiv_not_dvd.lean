-- Prove2me | Theorems.hex_2f.hex_1b.Thm_GlobalTheory_CompanionTheory_TraceJac_exists_pderiv_not_dvd
-- name    : GlobalTheory.CompanionTheory.TraceJac.exists_pderiv_not_dvd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:59:02.072676+00:00
-- url     : https://prove2.me/theorems/2f1b66ae-7c60-47fc-9383-388f16d8fc10
-- title:
--   Trace Jac: exists pderiv not dvd
-- statement:
--   The Trace Jac construction uses the exists pderiv not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPderivNotDvd.lean#L8-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPderivNotDvd.lean#L8-L60

import Mathlib
import Definitions.hex_92.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FaithfulIntegralClosure
import Definitions.hex_2b.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPderivNotDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceJac
open MvPolynomial

theorem GlobalTheory.CompanionTheory.TraceJac.exists_pderiv_not_dvd {K σ : Type*} [Field K] [CharZero K] (π : MvPolynomial σ K)
    (hπ : Prime π) : ∃ j, ¬ π ∣ pderiv j π := by sorry
