-- Prove2me | Theorems.hex_28.hex_92.Thm_PI_VolStabSW_vcoe
-- name    : PI.VolStabSW.vcoe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T08:06:20.631642+00:00
-- url     : https://prove2.me/theorems/2892291c-284d-56fd-a376-c383132d7b47
-- title:
--   Vol Stab SW: vcoe
-- statement:
--   The Vol Stab SW construction uses the vcoe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensCntRes.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensCntRes.lean#L16-L16

import Mathlib
import Definitions.hex_22.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_UnifVSpec
import Definitions.hex_07.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensCntRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem PI.VolStabSW.vcoe (x : F) : Valued.v (algebraMap F (Fv F v) x) = v.valuation F x := by sorry
