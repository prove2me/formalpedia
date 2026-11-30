-- Prove2me | Theorems.hex_3d.hex_55.Thm_GlobalTheory_Alc_comm_rowDiv_of_comm_rowE
-- name    : GlobalTheory.Alc.comm_rowDiv_of_comm_rowE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:13:34.990632+00:00
-- url     : https://prove2.me/theorems/3d551ef7-4f81-5d87-b975-de50e3827535
-- title:
--   Alc: comm row Div of comm row E
-- statement:
--   The Alc construction uses the comm row Div of comm row E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CommRowDivOfCommRowE.lean#L23-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CommRowDivOfCommRowE.lean#L23-L40

import Mathlib
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_67.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_CapelliOps
import Definitions.hex_80.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CommRowDivOfCommRowE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
open GlobalTheory GlobalTheory.Alc

theorem GlobalTheory.Alc.comm_rowDiv_of_comm_rowE : ∀ (r n : ℕ) (T : Module.End ℚ (MvPolynomial (Fin r × Fin n) ℚ)),
    (∀ a b, T * rowE ℚ r n a b = rowE ℚ r n a b * T) →
      ∀ a b k f, T (rowDiv ℚ a b k f) = rowDiv ℚ a b k (T f) := by sorry
