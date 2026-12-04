-- Prove2me | Theorems.hex_02.hex_17.Thm_GlobalTheory_PMon_frobeniusSemistablePow_galoisAction_comm
-- name    : GlobalTheory.PMon.frobeniusSemistablePow_galoisAction_comm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:48:20.041133+00:00
-- url     : https://prove2.me/theorems/0217f286-394d-59fc-bcdf-aca8a2685ff0
-- title:
--   PMon: frobenius Semistable Pow galois Action comm
-- statement:
--   The PMon construction uses the frobenius Semistable Pow galois Action comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodMatrixRestrictionScalarsBlockDiagonal.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodMatrixRestrictionScalarsBlockDiagonal.lean#L27-L31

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

theorem GlobalTheory.PMon.frobeniusSemistablePow_galoisAction_comm {l : ℕ} [Fact l.Prime] (P : LocPrime l) (g : GQ l) (m : ℕ) (b : Bst P) :
    (phiSt P ^ m) (actSt P g b) = actSt P g ((phiSt P ^ m) b) := by sorry
