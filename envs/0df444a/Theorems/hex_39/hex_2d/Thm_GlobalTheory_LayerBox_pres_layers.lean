-- Prove2me | Theorems.hex_39.hex_2d.Thm_GlobalTheory_LayerBox_pres_layers
-- name    : GlobalTheory.LayerBox.pres_layers
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:28:52.085542+00:00
-- url     : https://prove2.me/theorems/392d490a-fbcf-5da3-aaf3-51adac2cc6f3
-- title:
--   Layer Box: pres layers
-- statement:
--   The Layer Box construction uses the pres layers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeProductOverGradingLayers.lean#L22-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeProductOverGradingLayers.lean#L22-L54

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

theorem GlobalTheory.LayerBox.pres_layers (ι : Type) [Fintype ι] (d m : ℕ) (deg : Fin d → ℕ) (h : ι → ∀ i, deg i < m) :
    MeasurePreserving (fun (y : ∀ c : Fin m, ι → {i : Fin d // deg i = c} → ℝ) (p : ι × Fin d) =>
      y ⟨deg p.2, h p.1 p.2⟩ p.1 ⟨p.2, rfl⟩) volume volume := by sorry
