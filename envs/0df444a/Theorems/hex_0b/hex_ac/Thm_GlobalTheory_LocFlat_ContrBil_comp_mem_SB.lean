-- Prove2me | Theorems.hex_0b.hex_ac.Thm_GlobalTheory_LocFlat_ContrBil_comp_mem_SB
-- name    : GlobalTheory.LocFlat.ContrBil.comp_mem_SB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:22:45.044952+00:00
-- url     : https://prove2.me/theorems/0bacc2a6-de77-57a9-8027-e4e455923d79
-- title:
--   Contr Bil: comp mem SB
-- statement:
--   The Contr Bil construction uses the comp mem SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsContrBilinear.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsContrBilinear.lean#L10-L14

import Mathlib
import Definitions.hex_f1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContrFactor
import Definitions.hex_fc.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastColumnDatumTensorMemSchwartzBruhat
import Definitions.hex_25.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsContrBilinear
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a7.hex_75.Thm_GlobalTheory_Orb_comp_mem_SB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix ValuativeRel GlobalTheory.SplitWeil
noncomputable section
open GlobalTheory GlobalTheory.LocFlat GlobalTheory.LocFlat.ContrBil
open GlobalTheory.LocFlat.LastColumn

theorem GlobalTheory.LocFlat.ContrBil.comp_mem_SB {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] {f : Y → ℂ} (hf : f ∈ SB Y)
    {i : X → Y} (hi : Continuous i) {r : Y → X} (hr : Continuous r) (hri : ∀ x, r (i x) = x) :
    (fun x => f (i x)) ∈ SB X := by sorry
