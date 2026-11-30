-- Prove2me | Theorems.hex_2f.hex_9f.Thm_CompanionTheory_D_LK_low_K_type_multiplicity_one_of
-- name    : CompanionTheory.D.LK.low_K_type_multiplicity_one_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:02:06.94045+00:00
-- url     : https://prove2.me/theorems/2f9fc20b-3742-5f89-a702-d0149ff8eac0
-- title:
--   LK: low K type multiplicity one of
-- statement:
--   The LK construction uses the low K type multiplicity one of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/LowKTypeMultiplicity/EigenspaceCyclicDensity/Bridge.lean#L7-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/LowKTypeMultiplicity/EigenspaceCyclicDensity/Bridge.lean#L7-L7

import Definitions.hex_f7.hex_db.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOneP
import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
import Definitions.hex_b1.hex_77.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DiscreteSeriesUnitary
import Definitions.hex_cf.hex_a7.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.D CompanionTheory.D.LK

theorem CompanionTheory.D.LK.low_K_type_multiplicity_one_of (h : LowKMultOneP) : Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOne := by sorry
