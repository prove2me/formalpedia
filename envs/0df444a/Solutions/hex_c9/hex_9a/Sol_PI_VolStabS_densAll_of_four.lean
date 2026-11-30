-- Prove2me | solution 1 for PI.VolStabS.densAll_of_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:47:48.20782+00:00
-- url     : https://prove2.me/submissions/6959e727-f9fb-4763-895b-b7a01d03fcaf

import Mathlib
import Definitions.hex_e0.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibOfTens
import Definitions.hex_0d.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibFour
import Theorems.hex_b6.hex_01.Thm_PI_VolStabS_densAll_iff
import Theorems.hex_e3.hex_a5.Thm_PI_VolStabS_densOn_of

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
open MeasureTheory Topology
variable {V X Y : Type} [TopologicalSpace V] [MeasurableSpace V] [TopologicalSpace X]
  [MeasurableSpace X]
namespace PI.VolStabS
theorem _root_.solution [T2Space X] [OpensMeasurableSpace X] {P : (V → ℝ) → Prop}
    {μ : Measure V} {f : V → Y} {ι : X → Y} {χ : Y → X → ℂ} {ν : Measure X}
    [IsFiniteMeasureOnCompacts ν] {U : Set V} (h1 : NSPhase P μ f χ ν) (h2 : InvDens P μ f ι χ ν)
    (h3 : DensApprox P μ f ι ν U) : DensAll μ f ι ν U :=
  (densAll_iff μ f ι ν U).2 (h3 (densOn_of h1 h2))
end PI.VolStabS
