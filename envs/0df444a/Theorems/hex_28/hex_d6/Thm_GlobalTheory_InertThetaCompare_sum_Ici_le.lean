-- Prove2me | Theorems.hex_28.hex_d6.Thm_GlobalTheory_InertThetaCompare_sum_Ici_le
-- name    : GlobalTheory.InertThetaCompare.sum_Ici_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:11:40.440644+00:00
-- url     : https://prove2.me/theorems/28d61f03-7fb5-508c-8673-a0c5af2f0323
-- title:
--   Inert Theta Compare: sum Ici le
-- statement:
--   The Inert Theta Compare construction uses the sum Ici le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L35-L44

import Mathlib
import Definitions.hex_25.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertPlaceSetting
import Definitions.hex_dd.hex_75.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_SphericalThetaInertPlaces
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.InertThetaCompare

theorem GlobalTheory.InertThetaCompare.sum_Ici_le {n : ℕ} {μ : Fin n → ℤ} (hμ : Antitone μ) (k : Fin n) (S : Finset (Fin n))
    (hS : (Finset.Ici k).card = S.card) : ∑ i ∈ Finset.Ici k, μ i ≤ ∑ i ∈ S, μ i := by sorry
