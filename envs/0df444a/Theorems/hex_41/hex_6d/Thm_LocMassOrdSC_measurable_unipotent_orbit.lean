-- Prove2me | Theorems.hex_41.hex_6d.Thm_LocMassOrdSC_measurable_unipotent_orbit
-- name    : LocMassOrdSC.measurable_unipotent_orbit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:54:52.913163+00:00
-- url     : https://prove2.me/theorems/416d7d1e-4063-5fb4-9a12-db1d7119fbda
-- title:
--   Loc Mass Ord SC: measurable unipotent orbit
-- statement:
--   The Loc Mass Ord SC construction uses the measurable unipotent orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassOrder/MeasurableConjugateCompact.lean#L221-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassOrder/MeasurableConjugateCompact.lean#L221-L232

import Definitions.hex_3f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
import Definitions.hex_f6.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_MeasurableConjugateCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdSC
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain LocMassOrdW
open scoped TensorProduct Classical

theorem LocMassOrdSC.measurable_unipotent_orbit : MeasUO := by sorry
