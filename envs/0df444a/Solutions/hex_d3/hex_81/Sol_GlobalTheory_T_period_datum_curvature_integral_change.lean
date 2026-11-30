-- Prove2me | solution 1 for GlobalTheory.T.period_datum_curvature_integral_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T23:09:47.75542+00:00
-- url     : https://prove2.me/submissions/17909752-9129-4da7-97ee-6c24c014daad

import Mathlib
import Definitions.hex_d4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodDatumCurvatureIntegralChange
import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_b2.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodDatumCurvatureIntegralChangeStatement
import Theorems.hex_8a.hex_8f.Thm_GlobalTheory_TorsionForm_HeatConj_isHeatKernel_kerConj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (M : Submodule ℤ (Fl g)) (γ : Sp g) (j : Fl g → Pt E g → ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (b : E) (u : ℝ) (D : Set (Fl g)) (K : ℝ → (Fin g → ℂ) → (Fin g → ℂ) → Ext (n + n + g) →L[ℂ] Ext (n + n + g)), IsPeriodMap B τ → IsDatum B (fun b => moeb γ (τ b)) (latAct M γ) j h → b ∈ B → IsHeatKernel (fun b => moeb γ (τ b)) (latAct M γ) j h β b u D K → IsHeatKernel τ M (fun l P => j (l ᵥ* (γ⁻¹).mat) (reframe τ γ P)) (fun P => h (reframe τ γ P)) β b u ((fun x : Fl g => x ᵥ* (γ⁻¹).mat) ⁻¹' D) (kerConj n (den γ (τ b)) K) := by
  first | exact @GlobalTheory.TorsionForm.HeatConj.isHeatKernel_kerConj | exact GlobalTheory.TorsionForm.HeatConj.isHeatKernel_kerConj | (intros; apply GlobalTheory.TorsionForm.HeatConj.isHeatKernel_kerConj <;> assumption)
end _root_.GlobalTheory.T
