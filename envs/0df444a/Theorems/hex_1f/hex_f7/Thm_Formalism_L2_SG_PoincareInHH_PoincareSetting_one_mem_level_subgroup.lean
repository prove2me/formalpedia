-- Prove2me | Theorems.hex_1f.hex_f7.Thm_Formalism_L2_SG_PoincareInHH_PoincareSetting_one_mem_level_subgroup
-- name    : Formalism.L2.SG.PoincareInHH.PoincareSetting.one_mem_level_subgroup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:35:08.640689+00:00
-- url     : https://prove2.me/theorems/1ff792bc-44a4-55de-a654-fd50de93d7ee
-- title:
--   Poincare Setting: one mem level subgroup
-- statement:
--   The Poincare Setting construction uses the one mem level subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/PoincareInHH.lean#L220-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/PoincareInHH.lean#L220-L226

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_55.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_ColsDim
import Definitions.hex_88.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_FoldBound
import Definitions.hex_2f.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareSeriesSquareIntegrable
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH
open Formalism.L2.SG.PoincareInHH.PoincareSetting
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem Formalism.L2.SG.PoincareInHH.PoincareSetting.one_mem_level_subgroup : (1 : X.B.I.Gf) ∈ X.K2 := by sorry
