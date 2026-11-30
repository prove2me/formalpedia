-- Prove2me | solution 1 for GlobalTheory.ThetaTranslateLocal.theta_translate_iso_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:53:42.548743+00:00
-- url     : https://prove2.me/submissions/30e4a84b-ac41-4d5c-ba5d-ed2f73174627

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
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap U τ → ∀ x : Fl g, IsBundleIso U τ (stdLat g) (translPullFactor τ x (fun l P => Complex.exp (2 * π * Complex.I * thetaExp (τ P.1) l P.2))) (fun l P => Complex.exp (2 * π * Complex.I * thetaExp (τ P.1) l P.2) * Complex.exp (2 * π * Complex.I * (-(riem x l : ℂ)))) (fun P => Complex.exp (2 * π * Complex.I * ((fun i => (x (Sum.inl i) : ℂ)) ⬝ᵥ P.2))) := by
  intro g E _ _ U τ hτ x
  refine ⟨?_, fun _ _ => Complex.exp_ne_zero _, fun l hl P hP => ?_⟩
  · apply Differentiable.differentiableOn
    unfold dotProduct
    fun_prop
  · have hsym := (hτ.2.2 P.1 (mem_cov.1 hP)).1
    simp only [translPullFactor, transl]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [thetaExp, per, dotProduct_add]
    set px : Fin g → ℂ := fun i => (x (Sum.inl i) : ℂ)
    set qx : Fin g → ℂ := fun i => (x (Sum.inr i) : ℂ)
    set pl : Fin g → ℂ := fun i => (l (Sum.inl i) : ℂ)
    set ql : Fin g → ℂ := fun i => (l (Sum.inr i) : ℂ)
    have key : (pl ᵥ* τ P.1) ⬝ᵥ px = (px ᵥ* τ P.1) ⬝ᵥ pl := by
      rw [← Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hsym.eq, dotProduct_comm]
    have hr : (riem x l : ℂ) = qx ⬝ᵥ pl - px ⬝ᵥ ql := by
      simp [riem, dotProduct, Finset.sum_sub_distrib, qx, pl, px, ql]
    have hpx : px ⬝ᵥ (pl ᵥ* τ P.1) = (pl ᵥ* τ P.1) ⬝ᵥ px := dotProduct_comm _ _
    have hpl : pl ⬝ᵥ (px ᵥ* τ P.1) = (px ᵥ* τ P.1) ⬝ᵥ pl := dotProduct_comm _ _
    have hqx : pl ⬝ᵥ qx = qx ⬝ᵥ pl := dotProduct_comm _ _
    rw [hr]
    linear_combination (2 * π * Complex.I) * (hpx - hpl + key - hqx)
end GlobalTheory.ThetaTranslateLocal
