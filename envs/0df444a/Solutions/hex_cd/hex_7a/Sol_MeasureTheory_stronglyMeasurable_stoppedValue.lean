-- Prove2me | solution 1 for MeasureTheory.stronglyMeasurable_stoppedValue
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:24:51.662531+00:00
-- url     : https://prove2.me/submissions/ff246a3c-caca-4528-8928-941076ec1be0

import Definitions.hex_77.hex_68.Def_BrownianMotion_Auxiliary_StoppedValue_F001
import Theorems.hex_10.hex_a9.Thm_MeasureTheory_isSeparable_iUnion_range_of_stronglyMeasurable_of_isRightContinuous


/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

public section

open MeasureTheory

open MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X Y : ι → Ω → E} {τ : Ω → WithTop ι} {ω : Ω} {t : ι}

namespace Filtration

end Filtration

variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  {𝓕 : Filtration ι mΩ} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]

variable [MeasurableSpace ι] [BorelSpace ι]
theorem solution [Nonempty ι]
    (h : IsStronglyProgressive 𝓕 X)
    (hRC : ∀ ω, _root_.IsRightContinuous (X · ω)) (hτ : IsStoppingTime 𝓕 τ) :
    StronglyMeasurable[hτ.measurableSpace] (stoppedValue X τ) := by
  borelize E
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨measurable_stoppedValue h hτ, ?_⟩
  refine (isSeparable_iUnion_range_of_stronglyMeasurable_of_isRightContinuous ?_ hRC).mono ?_
  · intro t
    exact h.stronglyAdapted t |>.mono (𝓕.le t)
  rintro - ⟨ω, rfl⟩
  simp [stoppedValue]
