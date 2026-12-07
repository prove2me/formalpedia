-- Prove2me | Theorems.hex_04.hex_49.Thm_GlobalTheory_CompanionTheory_MajC_KernInt_lintegral_prof_le
-- name    : GlobalTheory.CompanionTheory.MajC.KernInt.lintegral_prof_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:09.415897+00:00
-- url     : https://prove2.me/theorems/04492064-9339-5fa6-9de0-a8734b2e2980
-- title:
--   Kern Int: lintegral prof le
-- statement:
--   The Kern Int construction uses the lintegral prof le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelUniformBound.lean#L69-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelUniformBound.lean#L69-L85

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

theorem GlobalTheory.CompanionTheory.MajC.KernInt.lintegral_prof_le {s T : ℝ} (hs : 0 < s) (hT : 0 < T) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (prof s T r) ≤ ENNReal.ofReal (2 / s) := by sorry
