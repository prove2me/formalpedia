-- Prove2me | Theorems.hex_15.hex_8a.Thm_GlobalTheory_CrysPrism_LTo0_single
-- name    : GlobalTheory.CrysPrism.LTo0_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:44.729414+00:00
-- url     : https://prove2.me/theorems/158a03cf-ccde-52c1-834e-aaa985fb656c
-- title:
--   Crys Prism: LTo0 single
-- statement:
--   The Crys Prism construction uses the LTo0 single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedTwoVariableSubringSubsetGeneratorSet.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedTwoVariableSubringSubsetGeneratorSet.lean#L22-L23

import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastNeZeroPs
import Definitions.hex_3f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedTwoVariableSubringSubsetGeneratorSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrysPrism
variable {l : ℕ} [Fact l.Prime] {a : ℕ} [NeZero a]

theorem GlobalTheory.CrysPrism.LTo0_single : LTo0 l (fun p : ℕ × ℕ => if p = (0, 0) then (1 : Wq l a) else 0) := by sorry
