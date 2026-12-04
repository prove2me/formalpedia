-- Prove2me | Theorems.hex_3c.hex_7e.Thm_PI_UnitaryDimensionFormula_idxDMat_of
-- name    : PI.UnitaryDimensionFormula.idxDMat_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:02:02.125081+00:00
-- url     : https://prove2.me/theorems/3c7e5329-ea6e-549c-88a4-b4f43dcf0f82
-- title:
--   Unitary Dimension Formula: idx DMat of
-- statement:
--   The Unitary Dimension Formula construction uses the idx DMat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxDMatP.lean#L86-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxDMatP.lean#L86-L165

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_fa.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDMatP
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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open PI PI.UnitaryDimensionFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryDimensionFormula.idxDMat_of (hJ : IdxDJacE) : IdxDMat := by sorry
