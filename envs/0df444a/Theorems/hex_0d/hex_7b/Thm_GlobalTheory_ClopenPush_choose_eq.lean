-- Prove2me | Theorems.hex_0d.hex_7b.Thm_GlobalTheory_ClopenPush_choose_eq
-- name    : GlobalTheory.ClopenPush.choose_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:29:54.26948+00:00
-- url     : https://prove2.me/theorems/0d7b34b5-2e5a-5857-8116-3def9449f5f1
-- title:
--   Clopen Push: choose eq
-- statement:
--   The Clopen Push construction uses the choose eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSecOfNot.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSecOfNot.lean#L44-L45

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSecOfNot
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open Set Topology
open ReciprocityTheory.AnForm.M (LocPot)
open GlobalTheory GlobalTheory.ClopenPush
open scoped Classical
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (u : Y → X)
variable {u}
omit [TopologicalSpace X] [TopologicalSpace Y]

theorem GlobalTheory.ClopenPush.choose_eq (hi : Function.Injective u) {y : Y} (h : u y ∈ range u) : h.choose = y := by sorry
