-- Prove2me | solution 1 for GlobalTheory.ThetaTranslateLocal.iso_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:52:46.342345+00:00
-- url     : https://prove2.me/submissions/4cefda0f-fe8a-4571-8e30-302ec1f33419

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorOfAutomorphyLogarithmStatement
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalFormStatement
import Definitions.hex_54.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivePeriodExponentLinearStatement
import Definitions.hex_8c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorTrivializationExists
import Theorems.hex_3e.hex_ff.Thm_GlobalTheory_ThetaTranslateLocal_mem_cov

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
theorem _root_.solution {U B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)}
    {j j' : Fl g → Pt E g → ℂ} {φ : Pt E g → ℂ} (hUB : U ⊆ B)
    (h : IsBundleIso B τ M j j' φ) : IsBundleIso U τ M j j' φ := by
  have hc : cov U g ⊆ cov B g := fun P hP => mem_cov.2 (hUB (mem_cov.1 hP))
  exact ⟨h.1.mono hc, fun P hP => h.2.1 P (hc hP), fun l hl P hP => h.2.2 l hl P (hc hP)⟩
end GlobalTheory.ThetaTranslateLocal
