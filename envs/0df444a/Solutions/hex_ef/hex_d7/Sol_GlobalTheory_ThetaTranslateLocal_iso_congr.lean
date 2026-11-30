-- Prove2me | solution 1 for GlobalTheory.ThetaTranslateLocal.iso_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:44:31.138939+00:00
-- url     : https://prove2.me/submissions/620ac746-154a-40f8-8504-01a203fa58a9

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorOfAutomorphyLogarithmStatement
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalFormStatement
import Definitions.hex_54.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivePeriodExponentLinearStatement
import Definitions.hex_8c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorTrivializationExists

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
open GlobalTheory GlobalTheory.ThetaTranslateLocal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.ThetaTranslateLocal
theorem _root_.solution {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)}
    {j₁ j₂ j₁' j₂' : Fl g → Pt E g → ℂ} {φ : Pt E g → ℂ}
    (e : ∀ l ∈ M, ∀ P ∈ cov U g, j₁ l P = j₂ l P) (e' : ∀ l ∈ M, ∀ P ∈ cov U g, j₁' l P = j₂' l P)
    (h : IsBundleIso U τ M j₁ j₁' φ) : IsBundleIso U τ M j₂ j₂' φ := by
  refine ⟨h.1, h.2.1, fun l hl P hP => ?_⟩
  rw [← e l hl P hP, ← e' l hl P hP]
  exact h.2.2 l hl P hP
end GlobalTheory.ThetaTranslateLocal
