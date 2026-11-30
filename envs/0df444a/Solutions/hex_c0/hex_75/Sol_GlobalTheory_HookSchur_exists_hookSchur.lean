-- Prove2me | solution 1 for GlobalTheory.HookSchur.exists_hookSchur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:53:25.465838+00:00
-- url     : https://prove2.me/submissions/70093d10-fb14-4ccf-a7de-23a62d637330

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_f0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookDeterminantRatio
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_HookSchur_hs_induct
import Theorems.hex_23.hex_b7.Thm_GlobalTheory_HookSchur_map_hs
import Theorems.hex_e6.hex_31.Thm_GlobalTheory_HookSchur_det_hook

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.HookSchur
namespace GlobalTheory.HookSchur
theorem _root_.solution : ∀ (N k r : ℕ), r < k → k ≤ N → ∃ S : MvPolynomial (Fin N) ℝ, S.IsHomogeneous k ∧ (∀ m, 0 ≤ S.coeff m) ∧ eval (fun _ => 1) S = ((N + k - r - 1).choose k * (k - 1).choose r : ℕ) ∧ Matrix.det (Matrix.of fun i c : Fin N => (X i : MvPolynomial (Fin N) ℝ) ^ hookRho N k r c) = S * Matrix.det (Matrix.of fun i c : Fin N => (X i : MvPolynomial (Fin N) ℝ) ^ rho N c) := by
  intro N k r hr hk
  let x : ℕ → MvPolynomial (Fin N) ℝ := fun i => if h : i < N then X ⟨i, h⟩ else 0
  have hx : ∀ i : Fin N, x i = X i := fun i => by simp [x]
  have ek : k - r + r = k := by omega
  refine ⟨hs x N (k - r) r, ?_, ?_, ?_, ?_⟩
  · have := hs_induct x (fun d p => p.IsHomogeneous d) (fun d => isHomogeneous_zero _ _ d)
      (isHomogeneous_one _ _) (fun d p q hp hq => hp.add hq) (fun d i p hp => by
        have h1 : (x i).IsHomogeneous 1 := by
          simp only [x]
          split_ifs
          · exact isHomogeneous_X _ _
          · exact isHomogeneous_zero _ _ _
        rw [add_comm]
        exact h1.mul hp) N (k - r) r
    rwa [ek] at this
  · refine hs_induct x (fun _ p => ∀ m, 0 ≤ p.coeff m) (fun d m => by simp) (fun m => ?_)
      (fun d p q hp hq m => ?_) (fun d i p hp m => ?_) N (k - r) r
    · rw [coeff_one]; split_ifs <;> norm_num
    · rw [coeff_add]; exact add_nonneg (hp m) (hq m)
    · simp only [x]
      split_ifs
      · rw [coeff_X_mul']
        split_ifs
        · exact hp _
        · exact le_rfl
      · simp
  · rw [map_hs x (eval fun _ => (1 : ℝ)) N (fun i hi => by simp [x, hi]) (k - r) r, ek]
    have : N + (k - r) - 1 = N + k - r - 1 := by omega
    rw [this]
  · have := det_hook x N k r hr hk
    simpa only [hx] using this
end GlobalTheory.HookSchur
