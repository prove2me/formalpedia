-- Prove2me | Theorems.hex_12.hex_1c.Thm_GlobalTheory_HkB_isDC_of_mem_doubleCoset
-- name    : GlobalTheory.HkB.isDC_of_mem_doubleCoset
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:06:14.191612+00:00
-- url     : https://prove2.me/theorems/121c2e48-016b-5efe-ba15-b1837658863f
-- title:
--   Hk B: is DC of mem double Coset
-- statement:
--   The Hk B construction uses the is DC of mem double Coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsDCOfMemDoubleCoset.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsDCOfMemDoubleCoset.lean#L10-L18

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsDCOfMemDoubleCoset
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HkB
open Formalism.IndefR.Bridge

theorem GlobalTheory.HkB.isDC_of_mem_doubleCoset {G : Type} [Group G] {J : Subgroup G} {x x' : G} {A : Finset G}
    (hA : IsDC J x' A) (hx : ∃ k₁ k₂ : J, x' = (k₁ : G) * x * k₂) : IsDC J x A := by sorry
