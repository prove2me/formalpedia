-- Prove2me | Theorems.hex_3c.hex_42.Thm_GlobalTheory_CompanionTheory_FourierMatrix_traceForm_nondegenerate
-- name    : GlobalTheory.CompanionTheory.FourierMatrix.traceForm_nondegenerate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:42.22531+00:00
-- url     : https://prove2.me/theorems/3c4249af-5d3d-57d0-8b74-96bf0a7d17dc
-- title:
--   Fourier Matrix: trace Form nondegenerate
-- statement:
--   The Fourier Matrix construction uses the trace Form nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzFourierTransformMatrix.lean#L54-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzFourierTransformMatrix.lean#L54-L78

import Mathlib
import Definitions.hex_28.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_ExistsEquivInnerOfNondegenerate
import Definitions.hex_30.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFourierTransformMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix SchwartzMap FourierTransform RealInnerProductSpace
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FourierMatrix

theorem GlobalTheory.CompanionTheory.FourierMatrix.traceForm_nondegenerate (m n : ℕ) (s : ℂ) (hs : s ≠ 0) (u : Fin m → Fin n → ℂ)
    (h : ∀ v, traceForm m n s u v = 0) : u = 0 := by sorry
