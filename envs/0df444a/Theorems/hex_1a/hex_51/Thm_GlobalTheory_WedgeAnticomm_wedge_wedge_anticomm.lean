-- Prove2me | Theorems.hex_1a.hex_51.Thm_GlobalTheory_WedgeAnticomm_wedge_wedge_anticomm
-- name    : GlobalTheory.WedgeAnticomm.wedge_wedge_anticomm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:04:44.404482+00:00
-- url     : https://prove2.me/theorems/1a51f8d0-efb5-4c29-a74f-9e71f069236a
-- title:
--   Wedge Anticomm: wedge wedge anticomm
-- statement:
--   The Wedge Anticomm construction uses the wedge wedge anticomm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeWedgeAnticomm.lean#L21-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeWedgeAnticomm.lean#L21-L40

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.WedgeAnticomm

theorem GlobalTheory.WedgeAnticomm.wedge_wedge_anticomm : ∀ {m : ℕ} (i k : Fin m) (w : Ext m),
    wedge i (wedge k w) = -wedge k (wedge i w) := by sorry
