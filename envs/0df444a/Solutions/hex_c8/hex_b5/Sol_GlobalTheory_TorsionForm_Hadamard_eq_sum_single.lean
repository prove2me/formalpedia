-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Hadamard.eq_sum_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:22:36.644212+00:00
-- url     : https://prove2.me/submissions/84c2a17f-b67f-4477-8dd2-9b06807ad53f

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_a9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothDifferencePeriodDecomposition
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
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm MeasureTheory
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Hadamard
namespace GlobalTheory.TorsionForm.Hadamard
theorem _root_.solution {g : ℕ} (δ : Fin g → ℂ) :
    δ = ∑ a, (δ a).re • (Pi.single a 1 : Fin g → ℂ) + ∑ a, (δ a).im • (Pi.single a Complex.I : Fin g → ℂ) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]
end GlobalTheory.TorsionForm.Hadamard
