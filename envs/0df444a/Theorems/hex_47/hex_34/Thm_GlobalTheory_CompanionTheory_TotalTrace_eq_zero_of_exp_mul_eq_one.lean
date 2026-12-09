-- Prove2me | Theorems.hex_47.hex_34.Thm_GlobalTheory_CompanionTheory_TotalTrace_eq_zero_of_exp_mul_eq_one
-- name    : GlobalTheory.CompanionTheory.TotalTrace.eq_zero_of_exp_mul_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T17:41:53.095395+00:00
-- url     : https://prove2.me/theorems/4734bc6e-1502-56e7-bb2e-3a49d21d1cbb
-- title:
--   Total Trace: eq zero of exp mul eq one
-- statement:
--   The Total Trace construction uses the eq zero of exp mul eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LimitTwistBound.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LimitTwistBound.lean#L11-L18

import Mathlib
import Definitions.hex_28.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_BlockTypes
import Definitions.hex_53.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceEopEqOfHasInfCharGL
import Definitions.hex_61.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitTwistBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC MeasureTheory PositivityTheory.S2.Clozel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TotalTrace

theorem GlobalTheory.CompanionTheory.TotalTrace.eq_zero_of_exp_mul_eq_one {c : ℂ} (h : ∀ t : ℝ, Complex.exp (c * t) = 1) : c = 0 := by sorry
