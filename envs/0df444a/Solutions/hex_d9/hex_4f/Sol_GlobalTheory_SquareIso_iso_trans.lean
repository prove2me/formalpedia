-- Prove2me | solution 1 for GlobalTheory.SquareIso.iso_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:36:06.824697+00:00
-- url     : https://prove2.me/submissions/2ef60839-ea29-4b00-814a-7c4e6de6e7db

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_08.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobalStatement
import Definitions.hex_d6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationLocalFactorSystemStatement
import Definitions.hex_33.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareIsomorphism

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
open GlobalTheory GlobalTheory.SquareIso
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
variable {B U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)}
  {j₁ j₂ j₃ j₁' j₂' : Fl g → Pt E g → ℂ} {φ ψ : Pt E g → ℂ}
namespace GlobalTheory.SquareIso
theorem _root_.solution (h₁ : IsBundleIso B τ M j₁ j₂ φ) (h₂ : IsBundleIso B τ M j₂ j₃ ψ) :
    IsBundleIso B τ M j₁ j₃ (fun P => φ P * ψ P) := by
  refine ⟨h₁.1.mul h₂.1, fun P hP => mul_ne_zero (h₁.2.1 P hP) (h₂.2.1 P hP),
    fun l hl P hP => ?_⟩
  have e1 := h₁.2.2 l hl P hP
  have e2 := h₂.2.2 l hl P hP
  linear_combination ψ (transl τ l P) * e1 + φ P * e2
end GlobalTheory.SquareIso
