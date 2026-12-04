-- Prove2me | Theorems.hex_09.hex_6e.Thm_PI_UnitaryDimensionFormula_FrameX_Qv_perp
-- name    : PI.UnitaryDimensionFormula.FrameX.Qv_perp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:26:15.797983+00:00
-- url     : https://prove2.me/theorems/096ee342-813f-59f9-8393-7c5d4e99bbd3
-- title:
--   Frame X: Qv perp
-- statement:
--   The Frame X construction uses the Qv perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxDcvFrame.lean#L167-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxDcvFrame.lean#L167-L184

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

theorem PI.UnitaryDimensionFormula.FrameX.Qv_perp (hS : IdxDSig) {e : Af X.B.I.F} (he : e * e = e) (u : D.what₂.Word) (y : VA X.B.I) :
    (∀ b, hA X.B.I (eh X e b) (Qv X e u y) = 0) ∧ (∀ b, hA X.B.I (fh X e b) (Qv X e u y) = 0) ∧
      hA X.B.I (zh X e u) (Qv X e u y) = 0 := by sorry
