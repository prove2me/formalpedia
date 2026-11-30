-- Prove2me | Theorems.hex_19.hex_95.Thm_GlobalTheory_IdealSum_finite_support_dilate
-- name    : GlobalTheory.IdealSum.finite_support_dilate
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T17:04:01.901219+00:00
-- url     : https://prove2.me/theorems/19955602-c066-4d9a-a58a-429f40c6a0d4
-- title:
--   Ideal Sum: finite support dilate
-- statement:
--   The Ideal Sum construction uses the finite support dilate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IdealSumPeriodicDilate.lean#L51-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IdealSumPeriodicDilate.lean#L51-L73

import Mathlib
import Definitions.hex_83.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LatticeSumDilateHaarAsymptoticStatement
import Definitions.hex_ff.hex_04.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdealSumPeriodicDilate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain NumberField.mixedEmbedding MeasureTheory Complex Classical
open scoped ContDiff nonZeroDivisors
open GlobalTheory GlobalTheory.IdealSum

theorem GlobalTheory.IdealSum.finite_support_dilate (K : Type) [Field K] [NumberField K] (f : mixedSpace K → ℂ)
    (hf : HasCompactSupport f) (t : ℝ) (ht : 0 < t) :
    {α : 𝓞 K | f (t • mixedEmbedding K (α : K)) ≠ 0}.Finite := by sorry
