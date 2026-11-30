-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.fderiv_real_I_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:55:33.15126+00:00
-- url     : https://prove2.me/submissions/14dc138e-a9c1-4456-9f29-a9888268b36b

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_12.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionIsometry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open Filter Topology Set
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TorsionForm.Gauge
theorem _root_.solution {φ : Pt E g → ℂ} {P : Pt E g} (hφ : DifferentiableAt ℂ φ P) (v : Pt E g) :
    fderiv ℝ φ P (Complex.I • v) = Complex.I * fderiv ℝ φ P v := by
  rw [(hφ.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp
end GlobalTheory.TorsionForm.Gauge
