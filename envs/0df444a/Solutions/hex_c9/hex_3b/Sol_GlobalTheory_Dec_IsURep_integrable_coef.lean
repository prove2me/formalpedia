-- Prove2me | solution 1 for GlobalTheory.Dec.IsURep.integrable_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:03:01.955081+00:00
-- url     : https://prove2.me/submissions/b3baf983-a920-459f-8f83-2857b8bbae38

import Mathlib
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Dec
namespace GlobalTheory.Dec
namespace IsURep
theorem _root_.solution {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {π : G → (H →L[ℂ] H)} (hπ : IsURep π)
    {μ : Measure G} {φ : G → ℂ} (hφ : Integrable φ μ) (x y : H) :
    Integrable (fun g => φ g * ⟪x, π g y⟫_ℂ) μ := by
  have hc : Continuous fun g => ⟪x, π g y⟫_ℂ := continuous_const.inner (hπ.2.2.2 y)
  refine Integrable.mono' (hφ.norm.mul_const (‖x‖ * ‖y‖))
    (hφ.aestronglyMeasurable.mul hc.aestronglyMeasurable) (Filter.Eventually.of_forall fun g => ?_)
  rw [norm_mul]
  gcongr
  calc ‖⟪x, π g y⟫_ℂ‖ ≤ ‖x‖ * ‖π g y‖ := norm_inner_le_norm _ _
    _ = ‖x‖ * ‖y‖ := by rw [hπ.2.2.1]
end IsURep
end GlobalTheory.Dec
