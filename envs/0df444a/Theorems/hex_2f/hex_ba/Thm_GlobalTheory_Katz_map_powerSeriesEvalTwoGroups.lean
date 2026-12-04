-- Prove2me | Theorems.hex_2f.hex_ba.Thm_GlobalTheory_Katz_map_powerSeriesEvalTwoGroups
-- name    : GlobalTheory.Katz.map_powerSeriesEvalTwoGroups
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:37:59.664104+00:00
-- url     : https://prove2.me/theorems/2fba1a6d-d824-518b-9987-82337ddaebea
-- title:
--   Katz: map power Series Eval Two Groups
-- statement:
--   The Katz construction uses the map power Series Eval Two Groups property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCommFormalGroupLawMap.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCommFormalGroupLawMap.lean#L9-L20

import Mathlib
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_fa.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCommFormalGroupLawMap
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.Katz
variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {d : ℕ} {τ : Type}

theorem GlobalTheory.Katz.map_powerSeriesEvalTwoGroups (c : MvPowerSeries (Fin d ⊕ Fin d) R) {u v : Fin d → MvPowerSeries τ R}
    (hu : ∀ i, constantCoeff (u i) = 0) (hv : ∀ i, constantCoeff (v i) = 0) :
    MvPowerSeries.map σ (at2 c u v) =
      at2 (MvPowerSeries.map σ c) (fun i => MvPowerSeries.map σ (u i))
        (fun i => MvPowerSeries.map σ (v i)) := by sorry
