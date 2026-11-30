-- Prove2me | solution 1 for GlobalTheory.NormCubical.ddc_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:32:40.990991+00:00
-- url     : https://prove2.me/submissions/caba502a-c5de-4ec8-a88c-b9f8ec86bf63

import Mathlib
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSectionStatement
import Definitions.hex_83.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicDdcZeroStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_0a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalMetricOfFlatMetric
import Theorems.hex_ac.hex_f9.Thm_GlobalTheory_NormCubical_diff_fderiv_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.NormCubical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.NormCubical
theorem _root_.solution {u₁ u₂ : Pt E g → ℝ} {P : Pt E g} (h₁ : ContDiffAt ℝ 2 u₁ P)
    (h₂ : ContDiffAt ℝ 2 u₂ P) (v w : Pt E g) :
    ddc (fun Q => u₁ Q - u₂ Q) P v w = ddc u₁ P v w - ddc u₂ P v w := by
  have ev : ∀ a : Pt E g, (fun Q => fderiv ℝ (fun Q => u₁ Q - u₂ Q) Q a) =ᶠ[nhds P]
      (fun Q => fderiv ℝ u₁ Q a - fderiv ℝ u₂ Q a) := by
    intro a
    filter_upwards [h₁.eventually (by simp), h₂.eventually (by simp)] with Q hQ₁ hQ₂
    exact congrArg (fun f => f a) ((hQ₁.differentiableAt (by norm_num)).hasFDerivAt.sub
      (hQ₂.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  simp only [ddc, (ev _).fderiv_eq]
  have e : ∀ a : Pt E g, fderiv ℝ (fun Q => fderiv ℝ u₁ Q a - fderiv ℝ u₂ Q a) P =
      fderiv ℝ (fun Q => fderiv ℝ u₁ Q a) P - fderiv ℝ (fun Q => fderiv ℝ u₂ Q a) P := fun a =>
    ((diff_fderiv_apply h₁ a).hasFDerivAt.sub (diff_fderiv_apply h₂ a).hasFDerivAt).fderiv
  rw [e, e]
  simp only [ContinuousLinearMap.sub_apply]
  ring
end GlobalTheory.NormCubical
