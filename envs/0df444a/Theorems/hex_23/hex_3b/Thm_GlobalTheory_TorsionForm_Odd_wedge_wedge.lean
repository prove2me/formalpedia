-- Prove2me | Theorems.hex_23.hex_3b.Thm_GlobalTheory_TorsionForm_Odd_wedge_wedge
-- name    : GlobalTheory.TorsionForm.Odd.wedge_wedge
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:00:22.278545+00:00
-- url     : https://prove2.me/theorems/233b6210-d9b9-4d6c-9393-698a0dbd038c
-- title:
--   Odd: wedge wedge
-- statement:
--   The Odd construction uses the wedge wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnWedgeAnticomm.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnWedgeAnticomm.lean#L35-L46

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_d6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticomm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Odd

theorem GlobalTheory.TorsionForm.Odd.wedge_wedge {m : ℕ} (i k : Fin m) (w : Ext m) :
    wedge i (wedge k w) = -wedge k (wedge i w) := by sorry
