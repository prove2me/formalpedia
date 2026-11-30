-- Prove2me | solution 1 for GlobalTheory.X_sub_X_dvd_of_vanish_on_open_hyperplane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:39:46.334457+00:00
-- url     : https://prove2.me/submissions/b9a47a0c-ba1e-436d-a5aa-01de9b969148

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XSubXDvdOfVanishOnOpenHyperplane
import Theorems.hex_0a.hex_89.Thm_GlobalTheory_mvPolynomial_eq_zero_of_vanish_on_open

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (σ : Type) [Fintype σ] [DecidableEq σ] (a b : σ)
    (P : MvPolynomial σ ℝ) (U : Set (σ → ℝ)) (hab : a ≠ b) (hU : IsOpen U)
    (hne : ∃ x ∈ U, x a = x b) (h : ∀ x ∈ U, x a = x b → eval x P = 0) :
    (X a - X b : MvPolynomial σ ℝ) ∣ P := by
  let s : σ → MvPolynomial σ ℝ := fun i => if i = a then X b else X i
  have hdvd : ∀ Q : MvPolynomial σ ℝ, (X a - X b : MvPolynomial σ ℝ) ∣ Q - bind₁ s Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      rw [map_add, add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X p i hp =>
      rw [map_mul, bind₁_X_right]
      have hi : (X a - X b : MvPolynomial σ ℝ) ∣ X i - s i := by
        by_cases hia : i = a
        · subst hia; simp [s]
        · simp [s, hia]
      have : p * X i - bind₁ s p * s i = (p - bind₁ s p) * X i + bind₁ s p * (X i - s i) := by
        ring
      rw [this]
      exact dvd_add (hp.mul_right _) (hi.mul_left _)
  have hev : ∀ x : σ → ℝ, eval x (bind₁ s P) = eval (Function.update x a (x b)) P := by
    intro x
    have h1 : eval x (bind₁ s P) = eval (fun i => eval x (s i)) P := eval₂Hom_bind₁ _ _ _ _
    rw [h1]
    congr 2
    funext i
    by_cases hia : i = a
    · subst hia; simp [s]
    · simp [s, hia]
  have hzero : bind₁ s P = 0 := by
    have hc : Continuous (fun x : σ → ℝ => Function.update x a (x b)) :=
      continuous_id.update a (continuous_apply b)
    refine mvPolynomial_eq_zero_of_vanish_on_open _ _ (hU.preimage hc) ?_ ?_
    · obtain ⟨x, hx, hxab⟩ := hne
      refine ⟨x, ?_⟩
      simp only [Set.mem_preimage]
      rw [← hxab, Function.update_eq_self]
      exact hx
    · intro x hx
      rw [hev]
      refine h _ hx ?_
      simp [Function.update_of_ne hab.symm]
  simpa [hzero] using hdvd P
end GlobalTheory
