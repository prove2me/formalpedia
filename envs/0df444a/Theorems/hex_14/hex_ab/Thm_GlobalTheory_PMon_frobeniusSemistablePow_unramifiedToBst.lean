-- Prove2me | Theorems.hex_14.hex_ab.Thm_GlobalTheory_PMon_frobeniusSemistablePow_unramifiedToBst
-- name    : GlobalTheory.PMon.frobeniusSemistablePow_unramifiedToBst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:48:25.156957+00:00
-- url     : https://prove2.me/theorems/14abcdb2-6955-5415-8088-2b417e36792c
-- title:
--   PMon: frobenius Semistable Pow unramified To Bst
-- statement:
--   The PMon construction uses the frobenius Semistable Pow unramified To Bst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodMatrixRestrictionScalarsBlockDiagonal.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodMatrixRestrictionScalarsBlockDiagonal.lean#L17-L25

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_05.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToMatrixRepOf
import Definitions.hex_95.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodMatrixRestrictionScalarsBlockDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PMon

theorem GlobalTheory.PMon.frobeniusSemistablePow_unramifiedToBst {l : ℕ} [Fact l.Prime] (P : LocPrime l) (m : ℕ) (c : ↥(MaximalUnramifiedExtension l)) :
    (phiSt P ^ m) (ks P c) = ks P (fr l m c) := by sorry
