-- Prove2me | Theorems.hex_47.hex_cd.Thm_PI_UnitaryGroupMassFormula_CntFormula_DetGa_det_updateRow_last_single
-- name    : PI.UnitaryGroupMassFormula.CntFormula.DetGa.det_updateRow_last_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:28:17.316581+00:00
-- url     : https://prove2.me/theorems/47cd07bc-9ac8-5de1-b3e5-ca393f30a0d8
-- title:
--   Det Ga: det update Row last single
-- statement:
--   The Det Ga construction uses the det update Row last single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GoodRDet.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GoodRDet.lean#L17-L28

import Mathlib
import Definitions.hex_4c.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GzNeOfTotPos
import Definitions.hex_5a.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.DetGa
open Matrix
variable {R : Type*} [CommRing R] {k : ℕ}

theorem PI.UnitaryGroupMassFormula.CntFormula.DetGa.det_updateRow_last_single (A : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    (A.updateRow (Fin.last k) (Pi.single (Fin.last k) 1)).det = (A.submatrix Fin.castSucc Fin.castSucc).det := by sorry
