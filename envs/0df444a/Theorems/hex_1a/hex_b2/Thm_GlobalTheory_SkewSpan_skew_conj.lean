-- Prove2me | Theorems.hex_1a.hex_b2.Thm_GlobalTheory_SkewSpan_skew_conj
-- name    : GlobalTheory.SkewSpan.skew_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:21:11.037075+00:00
-- url     : https://prove2.me/theorems/1ab290de-e9d0-52f7-bd6c-5840d042af4e
-- title:
--   Skew Span: skew conj
-- statement:
--   The Skew Span construction uses the skew conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealComplexSpanOrthonormalSkewFamily.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealComplexSpanOrthonormalSkewFamily.lean#L7-L11

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_6a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealComplexSpanOrthonormalSkewFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.SkewSpan

theorem GlobalTheory.SkewSpan.skew_conj {n : ℕ} (ε : Fin n → Bool) {B : Matrix (Fin n) (Fin n) ℂ}
    (h : Formalism.REAL.inG ε B) : Formalism.REAL.Jm ε * Bᴴ * Formalism.REAL.Jm ε = -B := by sorry
