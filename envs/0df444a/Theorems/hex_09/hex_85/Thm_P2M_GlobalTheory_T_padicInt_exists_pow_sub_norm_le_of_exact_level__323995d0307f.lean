-- Prove2me | Theorems.hex_09.hex_85.Thm_P2M_GlobalTheory_T_padicInt_exists_pow_sub_norm_le_of_exact_level__323995d0307f
-- name    : P2M_GlobalTheory_T_padicInt_exists_pow_sub_norm_le_of_exact_level__323995d0307f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:22:02.455133+00:00
-- url     : https://prove2.me/theorems/0985146d-77b9-54f8-aa44-d77342ba5370
-- title:
--   P2 M Global Theory T padic Int exists pow sub norm le of exact level  323995d0307f: P2 M Global Theory T padic Int exists pow sub norm le of exact level  323995d0307f
-- statement:
--   The P2 M Global Theory T padic Int exists pow sub norm le of exact level  323995d0307f construction uses the P2 M Global Theory T padic Int exists pow sub norm le of exact level  323995d0307f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PadicIntExistsPowSubNormLeOfExactLevelStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PadicIntExistsPowSubNormLeOfExactLevelStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntExistsPowSubNormLeOfExactLevel
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_24.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntExistsPowSubNormLeOfExactLevelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_padicInt_exists_pow_sub_norm_le_of_exact_level__323995d0307f : ∀ (l : ℕ) [Fact l.Prime] (u v : ℤ_[l]) (m : ℕ), 1 ≤ m → ‖u - 1‖ = ‖((l : ℕ) : ℤ_[l])‖ ^ m → ‖v - 1‖ ≤ ‖((l : ℕ) : ℤ_[l])‖ ^ m → ∃ i : ℕ, ‖u ^ i - v‖ ≤ ‖((l : ℕ) : ℤ_[l])‖ ^ (m + 1) := by sorry

alias «GlobalTheory».«T».«padicInt_exists_pow_sub_norm_le_of_exact_level'» := P2M_GlobalTheory_T_padicInt_exists_pow_sub_norm_le_of_exact_level__323995d0307f
