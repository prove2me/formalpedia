-- Prove2me | solution 1 for GlobalTheory.TranslNatural.fderiv_transl_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:29:03.062922+00:00
-- url     : https://prove2.me/submissions/2e28d6a7-255d-4e2f-b34d-e4409f27ff6f

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm
import Definitions.hex_24.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnCompPeriodTranslation
import Theorems.hex_a6.hex_17.Thm_GlobalTheory_TranslNatural_fderiv_transl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TranslNatural
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TranslNatural
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap B τ) (x : Fl g) {P : Pt E g} (hP : P.1 ∈ B) (v : Pt E g) :
    fderiv ℝ (transl τ x) P (Complex.I • v) = Complex.I • fderiv ℝ (transl τ x) P v := by
  rw [fderiv_transl hτ x hP]
  exact (dTransl τ x P.1).map_smul Complex.I v
end GlobalTheory.TranslNatural
