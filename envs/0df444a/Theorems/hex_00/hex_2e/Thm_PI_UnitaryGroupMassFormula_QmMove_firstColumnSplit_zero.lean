-- Prove2me | Theorems.hex_00.hex_2e.Thm_PI_UnitaryGroupMassFormula_QmMove_firstColumnSplit_zero
-- name    : PI.UnitaryGroupMassFormula.QmMove.firstColumnSplit_zero
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:45:50.665951+00:00
-- url     : https://prove2.me/theorems/002ec603-75c1-40e6-838f-bb33d64b557a
-- title:
--   Qm Move: first Column Split zero
-- statement:
--   The Qm Move construction uses the first Column Split zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CovariantVectorMove/SumPermEqSumFirstColumnSplit.lean#L60-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CovariantVectorMove/SumPermEqSumFirstColumnSplit.lean#L60-L61

import Definitions.hex_62.hex_cd.Def_Formalism_PeriodIntegrals_QmDefs
import Definitions.hex_15.hex_3a.Def_Formalism_PeriodIntegrals_QmMove
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_c4.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovariantVectorMove_SumPermEqSumFirstColumnSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.REAL
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.QmMove

theorem PI.UnitaryGroupMassFormula.QmMove.firstColumnSplit_zero (m : ℕ) (j : Fin (m + 1)) (ρ : Equiv.Perm (Fin m)) : phi0 m (j, ρ) 0 = j := by sorry
