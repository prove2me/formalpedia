-- Prove2me | solution 1 for PI.Bochner.im_ofR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:50:00.765519+00:00
-- url     : https://prove2.me/submissions/d661b3ae-1335-4990-a31a-98c4cef37caf

import Mathlib
import Definitions.hex_f1.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BochnerTheorem_StepGelfand
import Definitions.hex_1f.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BochnerTheorem_RMKComplex
import Theorems.hex_4d.hex_13.Thm_PI_Bochner_ofR_sub
import Theorems.hex_24.hex_2e.Thm_PI_Bochner_nonneg_ofR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ComplexConjugate ComplexOrder CompactlySupported
open PI PI.Bochner
variable {X : Type*} [TopologicalSpace X]
variable (Λ : C(X, ℂ) →ₗ[ℂ] ℂ) (hΛ : ∀ f : C(X, ℂ), 0 ≤ Λ (star f * f))
include hΛ
namespace PI.Bochner
theorem _root_.solution (g : C(X, ℝ)) : (Λ (ofR g)).im = 0 := by
  have hp : ∀ h : C(X, ℝ), (∀ x, 0 ≤ h x) → (Λ (ofR h)).im = 0 := fun h hh =>
    ((Complex.nonneg_iff.1 (nonneg_ofR Λ hΛ hh)).2).symm
  rw [← posPart_sub_negPart g, ofR_sub, map_sub, Complex.sub_im,
    hp _ (fun x => ContinuousMap.le_def.1 (posPart_nonneg g) x),
    hp _ (fun x => ContinuousMap.le_def.1 (negPart_nonneg g) x), sub_zero]
end PI.Bochner
