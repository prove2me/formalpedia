-- Prove2me | Theorems.hex_1b.hex_a4.Thm_GlobalTheory_LeviIso_SublevelLe_mono
-- name    : GlobalTheory.LeviIso.SublevelLe.mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:15:56.094161+00:00
-- url     : https://prove2.me/theorems/1ba483ad-b795-54dd-8114-e26f319f55b7
-- title:
--   Sublevel Le: mono
-- statement:
--   The Sublevel Le construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasEuclideanBallVolumeSublevelAsymptoticsProd.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasEuclideanBallVolumeSublevelAsymptoticsProd.lean#L13-L16

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_27.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasEuclideanBallVolumeSublevelAsymptoticsProd
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.LeviIso

theorem GlobalTheory.LeviIso.SublevelLe.mono {X X' : Type} [MeasurableSpace X] [MeasurableSpace X'] {c : ℝ≥0∞}
    {T T' : ℝ} {μ : Measure X} {q : X → ℝ} {μ' : Measure X'} {q' : X' → ℝ}
    (h : SublevelLe c T μ q μ' q') (hT : T' ≤ T) : SublevelLe c T' μ q μ' q' := by sorry
