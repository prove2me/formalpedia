-- Prove2me | Theorems.hex_17.hex_04.Thm_GlobalTheory_ColPeriod_volq_lower
-- name    : GlobalTheory.ColPeriod.volq_lower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:09:32.926479+00:00
-- url     : https://prove2.me/theorems/170413d8-4aa7-57b6-ac04-e36b9e234067
-- title:
--   Col Period: volq lower
-- statement:
--   The Col Period construction uses the volq lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/VolqExistsPow.lean#L73-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/VolqExistsPow.lean#L73-L90

import Mathlib
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_60.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_VolqExistsPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColPeriod
open NumberField IsDedekindDomain Formalism.L2.Col GlobalTheory.TopStep
variable {k : Type} [CommRing k] {n c : ℕ}

theorem GlobalTheory.ColPeriod.volq_lower {r : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k)} (hr : r ∈ Loc.N1 k n c) (i : ℕ) :
    ∀ v ∈ Loc.Ufl k n c (i + 1), r v - v ∈ Loc.Ufl k n c i := by sorry
