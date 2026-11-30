-- Prove2me | solution 1 for GlobalTheory.TorsionForm.TranslInv.contDiffOn_per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:23:55.355585+00:00
-- url     : https://prove2.me/submissions/c8e6c707-cb15-4b72-adf9-9bec848fb96d

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_a8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnCompPeriodTranslationStatement
import Definitions.hex_8f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnSquarePeriodFunctionStatement
import Definitions.hex_11.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralAddRight
import Theorems.hex_94.hex_a0.Thm_GlobalTheory_FlatSmooth_analyticOnNhd_of_differentiableOn
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.TranslInv
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.TranslInv
theorem _root_.solution [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ)
    (x : Fl g) : ContDiffOn ℝ ∞ (fun b => per (τ b) x) B := by
  have hτ' : ∀ i k, ContDiffOn ℝ ∞ (fun b => τ b i k) B := fun i k =>
    ((GlobalTheory.FlatSmooth.analyticOnNhd_of_differentiableOn hτ.1 (hτ.2.1 i k)).contDiffOn
      hτ.1.uniqueDiffOn).restrict_scalars ℝ
  refine contDiffOn_pi.2 fun k => ?_
  simp only [per, Pi.add_apply, Matrix.vecMul, dotProduct]
  exact (ContDiffOn.sum fun i _ => contDiffOn_const.mul (hτ' i k)).add contDiffOn_const
end GlobalTheory.TorsionForm.TranslInv
