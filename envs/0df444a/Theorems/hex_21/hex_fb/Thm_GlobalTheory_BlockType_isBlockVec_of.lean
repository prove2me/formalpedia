-- Prove2me | Theorems.hex_21.hex_fb.Thm_GlobalTheory_BlockType_isBlockVec_of
-- name    : GlobalTheory.BlockType.isBlockVec_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:52:05.455838+00:00
-- url     : https://prove2.me/theorems/21fb8a4c-1244-5c4c-9671-90dc2e878e5c
-- title:
--   Block Type: is Block Vec of
-- statement:
--   The Block Type construction uses the is Block Vec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValLeOneOfMemKO.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValLeOneOfMemKO.lean#L69-L73

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLeOneOfMemKO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockType
open GlobalTheory.SplitWeil ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.BlockType.isBlockVec_of {r t : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W] (χ : kˣ →* ℂˣ)
    (π : Representation ℂ (GL (Fin (r + t)) k) W) (v : W)
    (hv : ∀ h ∈ blockGrp k r t, π h v = blockChar χ h • v) : GlobalTheory.SplitRead.IsBlockVec χ π v := by sorry
