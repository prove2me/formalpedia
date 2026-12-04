-- Prove2me | Theorems.hex_0a.hex_d9.Thm_PI_UnitaryDimensionFormula_frGram
-- name    : PI.UnitaryDimensionFormula.frGram
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:54.230646+00:00
-- url     : https://prove2.me/theorems/0ad9cc6d-5e14-544f-bfe0-7584b83fd08e
-- title:
--   Unitary Dimension Formula: fr Gram
-- statement:
--   The Unitary Dimension Formula construction uses the fr Gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxAFrG.lean#L56-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxAFrG.lean#L56-L90

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_fe.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxAJacE
import Definitions.hex_3f.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxAFrG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open PI PI.UnitaryDimensionFormula

theorem PI.UnitaryDimensionFormula.frGram : FrGram := by sorry
