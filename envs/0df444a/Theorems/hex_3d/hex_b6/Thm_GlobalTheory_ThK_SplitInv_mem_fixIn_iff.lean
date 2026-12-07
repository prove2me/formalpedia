-- Prove2me | Theorems.hex_3d.hex_b6.Thm_GlobalTheory_ThK_SplitInv_mem_fixIn_iff
-- name    : GlobalTheory.ThK.SplitInv.mem_fixIn_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:10:29.967475+00:00
-- url     : https://prove2.me/theorems/3db6814e-bf78-5d59-a40c-8dd640c98043
-- title:
--   Split Inv: mem fix In iff
-- statement:
--   The Split Inv construction uses the mem fix In iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdmissibleCompletelyReducible.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdmissibleCompletelyReducible.lean#L7-L8

import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_53.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdmissibleCompletelyReducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.SplitInv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitInv

theorem GlobalTheory.ThK.SplitInv.mem_fixIn_iff {H : Type} [Group H] (S : Submodule ℂ (H → ℂ)) (K : Subgroup H) (φ : H → ℂ) :
    φ ∈ fixIn S K ↔ φ ∈ S ∧ ∀ k ∈ K, rt k φ = φ := by sorry
