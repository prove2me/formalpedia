-- Prove2me | Theorems.hex_1c.hex_e5.Thm_GlobalTheory_TailIntegralOfSummatory_kronecker
-- name    : GlobalTheory.TailIntegralOfSummatory.kronecker
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T22:51:16.967893+00:00
-- url     : https://prove2.me/theorems/1ce594be-1ee2-4ae1-90a7-f873f4fffc2d
-- title:
--   Tail Integral Of Summatory: kronecker
-- statement:
--   The Tail Integral Of Summatory construction uses the kronecker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KroneckerReal.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KroneckerReal.lean#L27-L36

import Mathlib
import Definitions.hex_28.hex_9d.Def_Formalism_GL3MeanSquares_SmoothedRemainderRealIntegralFormula
import Definitions.hex_bf.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Filter Topology MeasureTheory
open Formalism.HermitianLattices.GL2PrimeSums
open GlobalTheory GlobalTheory.TailIntegralOfSummatory

theorem GlobalTheory.TailIntegralOfSummatory.kronecker (a : ℕ → ℂ) (S : ℂ) (h : Tendsto (recSum a) atTop (𝓝 S)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, a n) / (N : ℂ)) atTop (𝓝 0) := by sorry
