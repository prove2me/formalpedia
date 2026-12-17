-- Prove2me | Theorems.hex_30.hex_dc.Thm_P2M_GlobalTheory_ClopenPush_pot___up_010bd44c7013
-- name    : P2M_GlobalTheory_ClopenPush_pot___up_010bd44c7013
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:32:49.406437+00:00
-- url     : https://prove2.me/theorems/30dc7f36-e230-5926-bb0f-2c3a615d4d50
-- title:
--   P2 M Global Theory Clopen Push pot   up 010bd44c7013: P2 M Global Theory Clopen Push pot   up 010bd44c7013
-- statement:
--   The P2 M Global Theory Clopen Push pot   up 010bd44c7013 construction uses the P2 M Global Theory Clopen Push pot   up 010bd44c7013 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSecOfNot.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSecOfNot.lean#L53-L57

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
variable (hu : IsOpenEmbedding u) (hc : IsClosed (range u)) (P : LocPot Y) (s : Y → Y → ℂ)

theorem P2M_GlobalTheory_ClopenPush_pot___up_010bd44c7013 (y y' : Y) : (pot u hu hc P).φ (u y) (u y') = P.φ y y' := by sorry

alias «GlobalTheory».«ClopenPush».«pot_φ_up» := P2M_GlobalTheory_ClopenPush_pot___up_010bd44c7013
