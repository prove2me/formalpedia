-- Prove2me | solution 1 for PI.VolStabS.densOn_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:32:51.644528+00:00
-- url     : https://prove2.me/submissions/739b1636-16e6-4e57-9484-4fb34653a507

import Mathlib
import Definitions.hex_e0.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibOfTens
import Definitions.hex_0d.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibFour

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
theorem _root_.solution [T2Space X] [OpensMeasurableSpace X] {P : (V → ℝ) → Prop} {μ : Measure V}
    {f : V → Y} {ι : X → Y} {χ : Y → X → ℂ} {ν : Measure X} [IsFiniteMeasureOnCompacts ν]
    (h1 : NSPhase P μ f χ ν) (h2 : InvDens P μ f ι χ ν) : DensOn P μ f ι ν := by
  intro φ hφ
  obtain ⟨hc, hS⟩ := h2 φ hφ (h1 φ hφ)
  refine ⟨fun b => (invT μ f ι χ ν φ b).re, Complex.continuous_re.comp hc, fun S hSc => ?_⟩
  have e := hS S hSc
  have hi : IntegrableOn (invT μ f ι χ ν φ) S ν := hc.continuousOn.integrableOn_compact hSc
  have h3 : ∫ b in S, (invT μ f ι χ ν φ b).re ∂ν = (∫ b in S, invT μ f ι χ ν φ b ∂ν).re :=
    integral_re hi
  rw [h3, ← e, integral_complex_ofReal, Complex.ofReal_re]
end PI.VolStabS
