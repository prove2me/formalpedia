-- Prove2me | Theorems.hex_48.hex_32.Thm_PI_UnitaryDimensionFormula_FrameX_congruence_on_idempotent
-- name    : PI.UnitaryDimensionFormula.FrameX.congruence_on_idempotent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:25:12.495155+00:00
-- url     : https://prove2.me/theorems/48322eb2-0f33-57b9-b1c5-25ce23d60cec
-- title:
--   Frame X: congruence on idempotent
-- statement:
--   The Frame X construction uses the congruence on idempotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxDcvFrame.lean#L82-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxDcvFrame.lean#L82-L91

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_86.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvAlg
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_5e.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_Transp
import Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
  PI.UnitaryDimensionFormula.unitaryCongruence PI.UnitaryDimensionFormula.NormCutK
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.FrameX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
variable {X}

theorem PI.UnitaryDimensionFormula.FrameX.congruence_on_idempotent (hJ : IdxDJacE) {e : Af X.B.I.F} (hE : EgProp X.B.I.F X.B.g e) {δ : VA X.B.I}
    (h : InAt X.B.I X.B.g X.B.g δ) : E1 X e • δ ∈ mL X.B.I X.B.g := by sorry
