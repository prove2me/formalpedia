-- Prove2me | Theorems.hex_30.hex_b9.Thm_GlobalTheory_LeviIso_IsRadial_comp_measurableEquiv
-- name    : GlobalTheory.LeviIso.IsRadial.comp_measurableEquiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:31:50.370498+00:00
-- url     : https://prove2.me/theorems/30b90fe0-6f42-5172-bfd3-4d80a98b3eec
-- title:
--   Is Radial: comp measurable Equiv
-- statement:
--   The Is Radial construction uses the comp measurable Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EuclideanBallAsymptoticsFinitePi.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EuclideanBallAsymptoticsFinitePi.lean#L9-L15

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_b0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasEuclideanBallVolumeSublevelAsymptoticsProdStatement
import Definitions.hex_e0.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EuclideanBallAsymptoticsFinitePi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open GlobalTheory GlobalTheory.LeviIso

theorem GlobalTheory.LeviIso.IsRadial.comp_measurableEquiv {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) {q : X → ℝ} {p : Y → ℝ} {d : ℕ}
    (hq : ∀ x, q x = p (e x)) (h : IsRadial ν p d) : IsRadial μ q d := by sorry
