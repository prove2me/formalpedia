-- Prove2me | Theorems.hex_1a.hex_c0.Thm_LocMassOrdSC_measurable_conjugate_compact
-- name    : LocMassOrdSC.measurable_conjugate_compact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:39.434702+00:00
-- url     : https://prove2.me/theorems/1ac09f03-1b0e-5c90-9f47-b49a28a3a84e
-- title:
--   Loc Mass Ord SC: measurable conjugate compact
-- statement:
--   The Loc Mass Ord SC construction uses the measurable conjugate compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassOrder/MeasurableConjugateCompact.lean#L217-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassOrder/MeasurableConjugateCompact.lean#L217-L219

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

theorem LocMassOrdSC.measurable_conjugate_compact : MeasConjK := by sorry
