-- Prove2me | solution 1 for GlobalTheory.KJInf.substIdentities
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:04:14.025628+00:00
-- url     : https://prove2.me/submissions/444390d2-d3b2-42c6-a383-b7f5c9947386

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_00.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockSubstitutionIdentities
import Theorems.hex_ed.hex_a1.Thm_GlobalTheory_KJInf_eq_zero_of_invertible
import Theorems.hex_1a.hex_70.Thm_GlobalTheory_KJInf_evalAt_lft_eq
import Theorems.hex_79.hex_c7.Thm_GlobalTheory_KJInf_jetL_comp_scale
import Theorems.hex_12.hex_bd.Thm_GlobalTheory_KJInf_lft_lft_comp
import Theorems.hex_f6.hex_51.Thm_GlobalTheory_KJInf_lft_one
import Theorems.hex_03.hex_a6.Thm_GlobalTheory_KJInf_mvZ_mvZ_comp
import Theorems.hex_e6.hex_d6.Thm_GlobalTheory_KJInf_mvZ_one
import Theorems.hex_08.hex_ef.Thm_GlobalTheory_KJInf_mvZ_subY_comp
import Theorems.hex_62.hex_ad.Thm_GlobalTheory_KJInf_subY_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KJInf
variable {ι : Type} [Fintype ι] {a b : ℕ}
theorem solution : ∀ (ι : Type) [Fintype ι] (a b : ℕ) (hab : a ≤ b), (∀ (g : ι → Matrix (Fin a) (Fin a) ℂ) (h y' : ι → Matrix (Fin b) (Fin b) ℂ) (F : PY ι a), mvZ g h (subY hab y' F) = subY hab (fun τ => h τ * y' τ) (lft g F)) ∧ (∀ (g g' : ι → Matrix (Fin a) (Fin a) ℂ) (h h' : ι → Matrix (Fin b) (Fin b) ℂ) (P : FP ι a b), mvZ g h (mvZ g' h' P) = mvZ (fun τ => g' τ * g τ) (fun τ => h τ * h' τ) P) ∧ (∀ P : FP ι a b, mvZ (fun _ => 1) (fun _ => 1) P = P) ∧ (∀ (g g' : ι → Matrix (Fin a) (Fin a) ℂ) (F : PY ι a), lft g (lft g' F) = lft (fun τ => g' τ * g τ) F) ∧ (∀ F : PY ι a, lft (fun _ => 1) F = F) ∧ (∀ (g y : ι → Matrix (Fin a) (Fin a) ℂ) (F : PY ι a), evalAt y (lft g F) = evalAt (fun τ => g τ * y τ) F) ∧ (∀ F : PY ι a, (∀ y, IsInv y → evalAt y F = 0) → F = 0) ∧ ∀ (c t : ι → ℂ) (G : VCx ι a b → ℂ) (y' : ι → Matrix (Fin b) (Fin b) ℂ) (F : PY ι a), jetL c G (subY hab (fun τ => t τ • y' τ) F) = jetL (fun τ => c τ * t τ) G (subY hab y' F) := by
  intro ι _ a b hab
  refine ⟨fun g h y' F => ?_, fun g g' h h' P => ?_, fun P => ?_, fun g g' F => ?_, fun F => ?_,
    fun g y F => evalAt_lft_eq g y F, fun F hF => eq_zero_of_invertible F hF, fun c t G y' F => ?_⟩
  · have := DFunLike.congr_fun (mvZ_subY_comp hab g h y') F
    simpa only [AlgHom.comp_apply] using this
  · have := DFunLike.congr_fun (mvZ_mvZ_comp g g' h h') P
    simpa only [AlgHom.comp_apply] using this
  · rw [mvZ_one, AlgHom.id_apply]
  · have := DFunLike.congr_fun (lft_lft_comp g g') F
    simpa only [AlgHom.comp_apply] using this
  · rw [lft_one, AlgHom.id_apply]
  · rw [subY_smul, AlgHom.comp_apply, ← AlgHom.toLinearMap_apply, ← LinearMap.comp_apply, jetL_comp_scale]
