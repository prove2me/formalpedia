-- Prove2me | Theorems.hex_22.hex_73.Thm_PI_VolStabS_densLC_of_cosB
-- name    : PI.VolStabS.densLC_of_cosB
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:35:11.442291+00:00
-- url     : https://prove2.me/theorems/227303d8-203d-5a56-b153-f0531761afbe
-- title:
--   Vol Stab S: dens LC of cos B
-- statement:
--   The Vol Stab S construction uses the dens LC of cos B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensVCos.lean#L83-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensVCos.lean#L83-L182

import Mathlib
import Definitions.hex_3c.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVGen
import Definitions.hex_11.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVCos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open MeasureTheory Topology Set Filter
variable {V X Y : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [MeasurableSpace V] [OpensMeasurableSpace V]
  [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
  {μ : Measure V} {f : V → Y} {ι : X → Y} {ν : Measure X}

theorem PI.VolStabS.densLC_of_cosB [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] (U : Set V)
    (B : AddSubgroup V → Prop) (hB : IsCOBasis B) (h : DensCosB B μ f ι ν U) :
    DensOn (IsLCcOn U) μ f ι ν := by sorry
