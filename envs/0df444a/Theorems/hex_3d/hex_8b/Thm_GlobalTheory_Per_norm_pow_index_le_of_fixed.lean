-- Prove2me | Theorems.hex_3d.hex_8b.Thm_GlobalTheory_Per_norm_pow_index_le_of_fixed
-- name    : GlobalTheory.Per.norm_pow_index_le_of_fixed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:35:02.998568+00:00
-- url     : https://prove2.me/theorems/3d8bf602-b5cc-54f4-9aff-b4ef6f4a3aa7
-- title:
--   Per: norm pow index le of fixed
-- statement:
--   The Per construction uses the norm pow index le of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormPowIndexLeOfFixed.lean#L9-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormPowIndexLeOfFixed.lean#L9-L32

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_bf.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowIndexLeOfFixed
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
open GlobalTheory GlobalTheory.Per

theorem GlobalTheory.Per.norm_pow_index_le_of_fixed : ∀ (l : ℕ) [Fact l.Prime] (H : Subgroup (GQ l)), H.index ≠ 0 → ∀ x : Om l, (∀ g ∈ H, g x = x) → ‖x‖ < 1 → ‖x‖ ^ H.index ≤ ‖((l : ℕ) : Om l)‖ := by sorry
