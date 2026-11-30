-- Prove2me | Theorems.hex_3c.hex_01.Thm_GlobalTheory_FamilyFourier_Decay_norm_ch
-- name    : GlobalTheory.FamilyFourier.Decay.norm_ch
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:41:23.169368+00:00
-- url     : https://prove2.me/theorems/3c014f69-abdc-4de2-8992-73aadc44663a
-- title:
--   Decay: norm ch
-- statement:
--   The Decay construction uses the norm ch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoefficientExponentialDecayLocal.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoefficientExponentialDecayLocal.lean#L11-L15

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_04.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormLeTsumOfCubeFourierCoeffLe
import Definitions.hex_43.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoefficientExponentialDecayLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FamilyFourier GlobalTheory.FamilyFourier.Decay

theorem GlobalTheory.FamilyFourier.Decay.norm_ch {g : ℕ} (n : Fin g → ℤ) (z : Fin g → ℂ) :
    ‖ch n z‖ = Real.exp (-(2 * π * ∑ i, (n i : ℝ) * (z i).im)) := by sorry
