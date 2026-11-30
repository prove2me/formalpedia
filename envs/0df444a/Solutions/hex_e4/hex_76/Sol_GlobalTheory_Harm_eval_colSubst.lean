-- Prove2me | solution 1 for GlobalTheory.Harm.eval_colSubst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:15:34.509244+00:00
-- url     : https://prove2.me/submissions/0bcbdb5f-5721-45fe-8285-bba20392a6b4

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Theorems.hex_4c.hex_e9.Thm_GlobalTheory_Harm_eval_xForm
import Theorems.hex_eb.hex_19.Thm_GlobalTheory_Harm_eval_yForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
variable [Fintype κ] [Fintype κ'] [Fintype κ'']
omit [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution (A : T → Matrix κ κ' R) (B : T → Matrix κ' κ R) (z : Var T p q κ' → R)
    (P : Poly R T p q κ) :
    eval z (colSubst A B P) = eval (fun v => match v with
      | (t, Sum.inl a, k) => (A t *ᵥ fun l => z (xVar t a l)) k
      | (t, Sum.inr b, k) => ((fun l => z (yVar t b l)) ᵥ* B t) k) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [algHom_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P v hP =>
    obtain ⟨t, a | b, k⟩ := v
    · rw [map_mul, map_mul, map_mul, hP, eval_X, colSubst_X_xVar, eval_xForm]; rfl
    · rw [map_mul, map_mul, map_mul, hP, eval_X, colSubst_X_yVar, eval_yForm, dotProduct_comm]; rfl
end GlobalTheory.Harm
