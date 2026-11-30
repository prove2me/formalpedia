-- Prove2me | Theorems.hex_3b.hex_7c.Thm_PI_UnitaryGroupMassFormula_ScXuExists_pr_add_left
-- name    : PI.UnitaryGroupMassFormula.ScXuExists.pr_add_left
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:46:58.546957+00:00
-- url     : https://prove2.me/theorems/3b7cdc61-79f5-41dc-84cb-85ae4736e8cf
-- title:
--   Sc Xu Exists: pr add left
-- statement:
--   The Sc Xu Exists construction uses the pr add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeAutomorphismApprox/LinBase.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeAutomorphismApprox/LinBase.lean#L14-L17

import Mathlib
import Definitions.hex_97.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismApprox_LinDefs
import Definitions.hex_78.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismApprox_LinBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScXuExists
open Matrix
variable {K : Type} [Field K] {n : ℕ} (P : Matrix (Fin n) (Fin n) K)

theorem PI.UnitaryGroupMassFormula.ScXuExists.pr_add_left (β β' x : Fin n → K) : pr P (β + β') x = pr P β x + pr P β' x := by sorry
