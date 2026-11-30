-- Prove2me | Theorems.hex_2f.hex_18.Thm_GlobalTheory_Tube_tendsto_div_pow_of_sandwich
-- name    : GlobalTheory.Tube.tendsto_div_pow_of_sandwich
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:09:17.878128+00:00
-- url     : https://prove2.me/theorems/2f187b57-06d0-5741-877b-6177a715fd3a
-- title:
--   Tube: tendsto div pow of sandwich
-- statement:
--   The Tube construction uses the tendsto div pow of sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThinUnitaryTubeVolumeLimitArith.lean#L8-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThinUnitaryTubeVolumeLimitArith.lean#L8-L49

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_9f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThinUnitaryTubeVolumeLimitArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Tube
open scoped InnerProductSpace ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.Tube

theorem GlobalTheory.Tube.tendsto_div_pow_of_sandwich (k : ℕ) (C : ℝ≥0∞) (hC : C ≠ ⊤) (F F' : ℝ → ℝ≥0∞)
    (hFF : ∀ t s : ℝ, 0 < t → t < s → F t ≤ F' t ∧ F' t ≤ F s)
    (h : Tendsto (fun t : ℝ => F t / ENNReal.ofReal (t ^ k)) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun t : ℝ => F' t / ENNReal.ofReal (t ^ k)) (𝓝[>] 0) (𝓝 C) := by sorry
