-- Prove2me | Theorems.hex_00.hex_bb.Thm_MassDataMassesW_stabFinite_of
-- name    : MassDataMassesW.stabFinite_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:58:49.480049+00:00
-- url     : https://prove2.me/theorems/00bb00c6-f167-5c46-9a95-2092ef7a4ebc
-- title:
--   Mass Data Masses W: stab Finite of
-- statement:
--   The Mass Data Masses W construction uses the stab Finite of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/StabFiniteOf.lean#L14-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/StabFiniteOf.lean#L14-L106

import Definitions.hex_a6.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MeasurePrjFPreimage
import Definitions.hex_68.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsHermNDOfSetting
import Definitions.hex_9a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SplitG
import Definitions.hex_26.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StabFiniteOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.TypedSets
open scoped TensorProduct
open MassDataMassesW

theorem MassDataMassesW.stabFinite_of (hH : HinfCompact) (hK : KCompactOpen) : StabFinite := by sorry
