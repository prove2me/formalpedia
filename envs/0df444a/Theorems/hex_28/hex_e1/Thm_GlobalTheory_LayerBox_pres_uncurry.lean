-- Prove2me | Theorems.hex_28.hex_e1.Thm_GlobalTheory_LayerBox_pres_uncurry
-- name    : GlobalTheory.LayerBox.pres_uncurry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:28:49.144358+00:00
-- url     : https://prove2.me/theorems/28e13416-6ba8-568f-9c61-4140bfa746d3
-- title:
--   Layer Box: pres uncurry
-- statement:
--   The Layer Box construction uses the pres uncurry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeProductOverGradingLayers.lean#L7-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeProductOverGradingLayers.lean#L7-L20

import Mathlib
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IpLEqZeroOfMemSpan
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeProductOverGradingLayers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.LayerBox

theorem GlobalTheory.LayerBox.pres_uncurry (ι κ : Type) [Fintype ι] [Fintype κ] :
    MeasurePreserving (fun (x : ι → κ → ℝ) (p : ι × κ) => x p.1 p.2) volume volume := by sorry
