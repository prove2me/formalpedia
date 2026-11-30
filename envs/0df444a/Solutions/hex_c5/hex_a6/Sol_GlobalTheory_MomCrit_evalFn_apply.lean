-- Prove2me | solution 1 for GlobalTheory.MomCrit.evalFn_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:54:58.502003+00:00
-- url     : https://prove2.me/submissions/7af92138-3bb4-4253-9a6d-832feb24f112

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MomCrit
variable {q : ℕ} [Fact q.Prime] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.MomCrit
theorem _root_.solution (ι : ℂ ≃+* ℂ_[q]) {κ : Type} (P : MvPolynomial κ ℂ) (a : κ → ℤ_[q]) :
    evalFn ι P a = MvPolynomial.eval₂ (ι : ℂ →+* ℂ_[q]) (fun i => zc (a i)) P := by
  show MvPolynomial.eval _ _ = _
  rw [MvPolynomial.eval_map]
end GlobalTheory.MomCrit
