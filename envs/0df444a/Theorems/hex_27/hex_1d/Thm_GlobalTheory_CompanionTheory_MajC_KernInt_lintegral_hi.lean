-- Prove2me | Theorems.hex_27.hex_1d.Thm_GlobalTheory_CompanionTheory_MajC_KernInt_lintegral_hi
-- name    : GlobalTheory.CompanionTheory.MajC.KernInt.lintegral_hi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:30:10.913524+00:00
-- url     : https://prove2.me/theorems/271de191-bdb3-505c-a51d-84a80dd14539
-- title:
--   Kern Int: lintegral hi
-- statement:
--   The Kern Int construction uses the lintegral hi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelUniformBound.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelUniformBound.lean#L27-L41

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC GlobalTheory.CompanionTheory.MajC.KernInt

theorem GlobalTheory.CompanionTheory.MajC.KernInt.lintegral_hi {s T : ℝ} (hs : 0 < s) (hT : 0 < T) :
    ∫⁻ r in Ioi T, ENNReal.ofReal (r ^ (-s - 1) * T ^ s) = ENNReal.ofReal (1 / s) := by sorry
