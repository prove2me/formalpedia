-- Prove2me | Theorems.hex_1c.hex_d8.Thm_GlobalTheory_InertiaMove_norm_natCast_le_one
-- name    : GlobalTheory.InertiaMove.norm_natCast_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T12:46:01.819038+00:00
-- url     : https://prove2.me/theorems/1cd813f7-be5e-561e-a7f6-fa1d9c294018
-- title:
--   Inertia Move: norm nat Cast le one
-- statement:
--   The Inertia Move construction uses the norm nat Cast le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormInertiaPowPrimePowSubLe.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormInertiaPowPrimePowSubLe.lean#L27-L28

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_87.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormGeomSumGaloisLe
import Definitions.hex_bf.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowIndexLeOfFixed
import Definitions.hex_8b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLt
import Definitions.hex_6b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormInertiaPowPrimePowSubLe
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
open GlobalTheory GlobalTheory.InertiaMove

theorem GlobalTheory.InertiaMove.norm_natCast_le_one (l : ℕ) [Fact l.Prime] : ‖((l : ℕ) : Om l)‖ ≤ 1 := by sorry
