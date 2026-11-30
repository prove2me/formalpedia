-- Prove2me | solution 1 for GlobalTheory.TranslFlat.flat_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:50:18.030943+00:00
-- url     : https://prove2.me/submissions/9f0fce34-0d08-4d0a-a6b5-d55fee81c8b7

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm
import Theorems.hex_e5.hex_fb.Thm_GlobalTheory_TranslFlat_flatOf_add_per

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
open GlobalTheory GlobalTheory.TranslFlat
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.TranslFlat
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap B τ) (x : Fl g) {P : Pt E g} (hP : P ∈ cov B g) :
    flat τ (transl τ x P) = flat τ P + x := by
  have hu : IsUnit ((τ P.1).map Complex.im).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (hτ.2.2 P.1 hP.1).2.isUnit
  exact flatOf_add_per _ hu _ _
end GlobalTheory.TranslFlat
