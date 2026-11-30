-- Prove2me | solution 1 for PositivityTheory.ThKF.L2.integrableOn_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:01:18.750902+00:00
-- url     : https://prove2.me/submissions/a636acfa-b371-4a5d-bd67-2bfd536f3c6e

import Mathlib
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.L2
open MeasureTheory
open scoped ComplexConjugate Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {Γ : Subgroup G} [Countable Γ] {𝓕 : Set G}
omit [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [Countable Γ] [IsTopologicalGroup G] [Group G]
namespace PositivityTheory.ThKF.L2
theorem _root_.solution {f g : G → ℂ} (hf : Continuous f) (hg : Continuous g)
    (f2 : IntegrableOn (fun x => ‖f x‖ ^ 2) 𝓕 μ) (g2 : IntegrableOn (fun x => ‖g x‖ ^ 2) 𝓕 μ) :
    IntegrableOn (fun x => conj (f x) * g x) 𝓕 μ := by
  refine Integrable.mono' (f2.add g2) ((Complex.continuous_conj.comp hf).mul hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [norm_mul, Complex.norm_conj, Pi.add_apply]
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖), norm_nonneg (f x), norm_nonneg (g x)]
end PositivityTheory.ThKF.L2
