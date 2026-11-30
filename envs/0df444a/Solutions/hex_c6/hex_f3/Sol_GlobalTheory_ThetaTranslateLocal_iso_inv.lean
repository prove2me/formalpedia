-- Prove2me | solution 1 for GlobalTheory.ThetaTranslateLocal.iso_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:02:39.477364+00:00
-- url     : https://prove2.me/submissions/35759659-4909-47e1-9c24-15bc5ea4658a

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorOfAutomorphyLogarithmStatement
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalFormStatement
import Definitions.hex_54.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivePeriodExponentLinearStatement
import Definitions.hex_8c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorTrivializationExists
import Theorems.hex_83.hex_b2.Thm_GlobalTheory_ThetaTranslateLocal_transl_mem_cov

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
    {j j' : Fl g → Pt E g → ℂ} {φ : Pt E g → ℂ}
    (h : IsBundleIso U τ M j j' φ) : IsBundleIso U τ M j' j (fun P => (φ P)⁻¹) := by
  refine ⟨h.1.inv h.2.1, fun P hP => inv_ne_zero (h.2.1 P hP), fun l hl P hP => ?_⟩
  have e := h.2.2 l hl P hP
  have h1 := h.2.1 _ (transl_mem_cov (x := l) (τ := τ) hP)
  have h2 := h.2.1 P hP
  field_simp
  linear_combination -e
end GlobalTheory.ThetaTranslateLocal
