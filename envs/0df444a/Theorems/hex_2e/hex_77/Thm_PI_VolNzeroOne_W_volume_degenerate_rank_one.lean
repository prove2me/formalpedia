-- Prove2me | Theorems.hex_2e.hex_77.Thm_PI_VolNzeroOne_W_volume_degenerate_rank_one
-- name    : PI.VolNzeroOne.W.volume_degenerate_rank_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:31:22.741802+00:00
-- url     : https://prove2.me/theorems/2e77af00-f1bf-4e26-a51e-ef1e5bd078f8
-- title:
--   W: volume degenerate rank one
-- statement:
--   The W construction uses the volume degenerate rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NilpotentVolumeOne/VolumeDegenerateRankOne.lean#L16-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NilpotentVolumeOne/VolumeDegenerateRankOne.lean#L16-L93

import Mathlib
import Definitions.hex_a2.hex_42.Def_Formalism_PeriodIntegrals_VolNzeroOne
import Definitions.hex_df.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NilpotentVolumeOne_LinearIndependentFrameWithNormal
import Definitions.hex_fd.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_SubgroupLocallyCompactHolds
import Definitions.hex_17.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_FundamentalDomainExists
import Definitions.hex_ec.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_DiscAll
import Definitions.hex_a7.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_LocallyCompactAdelicUnitary
import Definitions.hex_b5.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NilpotentVolumeOne_VolumeDegenerateRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolNzeroOne PI.VolNzeroOne.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory Measure
open scoped TensorProduct ENNReal NNReal

theorem PI.VolNzeroOne.W.volume_degenerate_rank_one : PI.VolNzeroOne.VolumeUnipotentOneFrom := by sorry
