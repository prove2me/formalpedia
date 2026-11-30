-- Prove2me | Theorems.hex_44.hex_11.Thm_GlobalTheory_OrbitUnfold_mem_stabilizer_conj_iff
-- name    : GlobalTheory.OrbitUnfold.mem_stabilizer_conj_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:47:30.801131+00:00
-- url     : https://prove2.me/theorems/44114728-5ebe-5e09-b762-a36145360f77
-- title:
--   Orbit Unfold: mem stabilizer conj iff
-- statement:
--   The Orbit Unfold construction uses the mem stabilizer conj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitSumsOverConjugacyClasses.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitSumsOverConjugacyClasses.lean#L71-L74

import Mathlib
import Definitions.hex_32.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitsEqFinsumConjClasses
import Definitions.hex_b9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumsOverConjugacyClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MulAction
open GlobalTheory GlobalTheory.OrbitUnfold
variable {Γ Y : Type} [Group Γ] [MulAction Γ Y]

theorem GlobalTheory.OrbitUnfold.mem_stabilizer_conj_iff (η x : Γ) (y : Y) :
    x ∈ stabilizer Γ y ↔ η * x * η⁻¹ ∈ stabilizer Γ (η • y) := by sorry
