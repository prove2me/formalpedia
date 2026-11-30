-- Prove2me | Theorems.hex_38.hex_08.Thm_MassDataMassesW_discHF_setting
-- name    : MassDataMassesW.discHF_setting
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:57:19.629507+00:00
-- url     : https://prove2.me/theorems/3808026e-9b61-5556-bd88-73e8301bee64
-- title:
--   Mass Data Masses W: disc HF setting
-- statement:
--   The Mass Data Masses W construction uses the disc HF setting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/IsHermNDOfSetting.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/IsHermNDOfSetting.lean#L21-L23

import Mathlib
import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_91.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExFDStabFin
import Definitions.hex_68.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsHermNDOfSetting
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

theorem MassDataMassesW.discHF_setting {D : D7} (X : HidaSetting D) : DiscreteTopology (HFinIn (AF X.B.I.F) X.B.I.cm.sig X.B.I.J) := by sorry
