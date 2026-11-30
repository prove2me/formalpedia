-- Prove2me | Theorems.hex_24.hex_7c.Thm_GlobalTheory_Chamber_DampedCone_wall_pos_iff
-- name    : GlobalTheory.Chamber.DampedCone.wall_pos_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:02:55.044264+00:00
-- url     : https://prove2.me/theorems/247c0e5b-2880-4092-bb45-ed152124d513
-- title:
--   Damped Cone: wall pos iff
-- statement:
--   The Damped Cone construction uses the wall pos iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L281-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L281-L298

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
variable {P S R : Finset (SV k)}

theorem GlobalTheory.Chamber.DampedCone.wall_pos_iff (hSP : S ⊆ P) (hRS : R ⊆ S) (Y H : A0 k) :
    (∀ i, 0 < ⟪wall P S R i, H - (pr S Y - pr R Y)⟫_ℝ) ↔
      (∀ u ∈ P \ S, 0 < ⟪rt P u, H⟫_ℝ) ∧ ∀ u ∈ S \ R, 0 < ⟪wt R u, H - Y⟫_ℝ := by sorry
