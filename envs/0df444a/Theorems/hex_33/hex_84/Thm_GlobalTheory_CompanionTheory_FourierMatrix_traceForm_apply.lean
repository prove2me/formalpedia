-- Prove2me | Theorems.hex_33.hex_84.Thm_GlobalTheory_CompanionTheory_FourierMatrix_traceForm_apply
-- name    : GlobalTheory.CompanionTheory.FourierMatrix.traceForm_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:40.328203+00:00
-- url     : https://prove2.me/theorems/33841469-e244-5690-a5ad-937fedb12d9d
-- title:
--   Fourier Matrix: trace Form apply
-- statement:
--   The Fourier Matrix construction uses the trace Form apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzFourierTransformMatrix.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzFourierTransformMatrix.lean#L51-L52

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

theorem GlobalTheory.CompanionTheory.FourierMatrix.traceForm_apply (m n : ℕ) (s : ℂ) (u v : Fin m → Fin n → ℂ) :
    traceForm m n s u v = (s * Matrix.trace ((Matrix.of u)ᴴ * Matrix.of v)).re := by sorry
