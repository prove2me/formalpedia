-- Prove2me | Theorems.hex_00.hex_a8.Thm_PI_UnitaryDimensionFormula_NormCutK_fmat_inv_mul
-- name    : PI.UnitaryDimensionFormula.NormCutK.fmat_inv_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:46:33.586156+00:00
-- url     : https://prove2.me/theorems/00a87c7a-467d-54c7-b794-617b85bb88ac
-- title:
--   Norm Cut K: fmat inv mul
-- statement:
--   The Norm Cut K construction uses the fmat inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IsUnitDetLeviM.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IsUnitDetLeviM.lean#L53-L54

import Mathlib
import Definitions.hex_69.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_MemMLOfInAt
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Theorems.hex_ca.hex_2e.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_fmat_inv_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  PI.UnitaryDimensionFormula.unitaryCongruence
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.NormCutK
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem PI.UnitaryDimensionFormula.NormCutK.fmat_inv_mul (x : X.B.I.Gf) : X.B.I.fmat x⁻¹ * X.B.I.fmat x = 1 := by sorry
