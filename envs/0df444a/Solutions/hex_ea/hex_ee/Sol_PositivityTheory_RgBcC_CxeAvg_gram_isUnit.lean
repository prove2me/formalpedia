-- Prove2me | solution 1 for PositivityTheory.RgBcC.CxeAvg.gram_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:03:25.126255+00:00
-- url     : https://prove2.me/submissions/27cc2cd4-8312-4b58-b709-015877d2d1ef

import Definitions.hex_47.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_IntegralMulRightHaar
import Definitions.hex_d2.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_HasCompactSupportUK
import Theorems.hex_17.hex_c8.Thm_PositivityTheory_RgBcC_CxeAvg_inner_gram
import Theorems.hex_8d.hex_b9.Thm_PositivityTheory_RgBcC_CxeAvg_gram_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.CxeAvg
open PositivityTheory.RgTw (Mat)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.RgBcC.CxeAvg
theorem _root_.solution (hF : MatrixFrechetDerivativeAtZeroLaws) (lam : Fin n → ℤ) : IsUnit (gramQ (n := n) lam) := by
  have hinj : Function.Injective (gramQ (n := n) lam) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have h1 := inner_gram hF lam v
    rw [hv, inner_zero_right] at h1
    have h3 := gram_pos hF lam v hne
    have h4 : (∫ k, ‖Ak lam k v‖ ^ 2 ∂(Measure.haar : Measure (UK n))) = 0 := by exact_mod_cast h1.symm
    linarith
  have hsurj : Function.Surjective (gramQ (n := n) lam) :=
    LinearMap.injective_iff_surjective.mp hinj
  let e := ContinuousLinearEquiv.ofBijective (gramQ (n := n) lam)
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  exact ⟨e.toUnit, ContinuousLinearMap.ext fun _ => rfl⟩
end PositivityTheory.RgBcC.CxeAvg
