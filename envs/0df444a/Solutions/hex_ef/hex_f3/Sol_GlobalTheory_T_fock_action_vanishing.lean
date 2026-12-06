-- Prove2me | solution 1 for GlobalTheory.T.fock_action_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:22:30.293553+00:00
-- url     : https://prove2.me/submissions/7f8cbedd-73de-4d03-8f91-4eac361205c3

import Mathlib
import Definitions.hex_73.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishing
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishingStatement
import Theorems.hex_65.hex_7b.Thm_GlobalTheory_NoFixOne_Yv_kc
import Theorems.hex_87.hex_0f.Thm_GlobalTheory_NoFixOne_Yv_trace
import Theorems.hex_b0.hex_b6.Thm_GlobalTheory_NoFixOne_act_Yv
import Theorems.hex_56.hex_c6.Thm_GlobalTheory_NoFixOne_chain
import Theorems.hex_a0.hex_55.Thm_GlobalTheory_NoFixOne_exists_ker
import Theorems.hex_4c.hex_ad.Thm_GlobalTheory_NoFixOne_kc_conj
import Theorems.hex_9c.hex_04.Thm_GlobalTheory_NoFixOne_ode
import Theorems.hex_33.hex_ea.Thm_GlobalTheory_NoFixOne_path_deriv
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_NoFixOne_path_eval
import Theorems.hex_ab.hex_fc.Thm_GlobalTheory_NoFixOne_upq_of
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.NoFixOne
open MvPolynomial Formalism.BasicNotions.TH
section Comp
variable {P Q R S : ℕ}
theorem comp (pt : Ix P Q × Ix R S → ℂ) (v u : Fin Q → ℂ) (g : Pol P Q R S)
    (hv : ∀ x : Fin S, ∑ a, v a * pt (Sum.inr a, Sum.inr x) = 0) (huv : ∑ a, v a * u a = 1) :
    aeval (path pt v (fun x => ∑ b, u b * pt (Sum.inr b, Sum.inl x))) (fockAct1 P Q R S (Yv v u) g) =
      Polynomial.C (((S : ℂ) - R) / 2) * aeval (path pt v (fun x => ∑ b, u b * pt (Sum.inr b, Sum.inl x))) g
      - Polynomial.X * Polynomial.derivative
          (aeval (path pt v (fun x => ∑ b, u b * pt (Sum.inr b, Sum.inl x))) g) := by
  set w : Fin R → ℂ := fun x => ∑ b, u b * pt (Sum.inr b, Sum.inl x) with hw
  have h1 : ∀ x : Fin S, aeval (path pt v w) (∑ a, v a • (X (Sum.inr a, Sum.inr x) : Pol P Q R S)) = 0 := by
    intro x
    simp only [map_sum, map_smul, aeval_X, path, dl, map_zero, mul_zero, sub_zero, Polynomial.smul_C,
      smul_eq_mul]
    rw [← map_sum, hv, map_zero]
  have h2 : ∀ x : Fin R, aeval (path pt v w) (∑ b, u b • (X (Sum.inr b, Sum.inl x) : Pol P Q R S)) =
      Polynomial.X * Polynomial.C (w x) := by
    intro x
    simp only [map_sum, map_smul, aeval_X, path, dl, smul_sub, Finset.sum_sub_distrib,
      Polynomial.smul_eq_C_mul]
    have e1 : ∑ b, Polynomial.C (u b) * Polynomial.C (pt (Sum.inr b, Sum.inl x)) = Polynomial.C (w x) := by
      simp only [hw, map_sum, map_mul]
    have e2 : ∑ b, Polynomial.C (u b) * ((1 - Polynomial.X) * Polynomial.C (v b * w x)) =
        (1 - Polynomial.X) * Polynomial.C (w x) := by
      have : Polynomial.C (w x) = Polynomial.C ((∑ a, v a * u a) * w x) := by rw [huv, one_mul]
      rw [this, Finset.sum_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [map_mul]; ring
    rw [e1, e2]; ring
  rw [act_Yv, huv, mul_one, map_add, map_sub, map_sum, map_sum, chain, map_smul, Polynomial.smul_eq_C_mul]
  simp only [map_mul, h1, h2, zero_mul, Finset.sum_const_zero, path_deriv]
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, dl, map_zero, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
    map_sum, map_smul, Polynomial.smul_eq_C_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  have : ∀ x : Fin R, Polynomial.X * Polynomial.C (w x) * ∑ a, Polynomial.C (v a) *
      aeval (path pt v w) (pderiv ((Sum.inr a : Ix P Q), (Sum.inl x : Ix R S)) g) =
      Polynomial.X * ∑ a, aeval (path pt v w) (pderiv ((Sum.inr a : Ix P Q), (Sum.inl x : Ix R S)) g) *
        Polynomial.C (v a * w x) := by
    intro x
    rw [mul_assoc, Finset.mul_sum]
    refine congrArg (fun t => Polynomial.X * t) (Finset.sum_congr rfl fun a _ => ?_)
    rw [map_mul]; ring
  simp only [this]
  ring
end Comp
end GlobalTheory.NoFixOne
end
end
section
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.NoFixOne
open MvPolynomial Formalism.BasicNotions.TH
theorem ext_kc {P Q R S : ℕ} (c : ℂ) (f : Pol P Q R S)
    (h : ∀ Y : Mat P Q, IsKC Y → Y ∈ upq P Q → fockAct1 P Q R S Y f + (c * Y.trace) • f = 0)
    (Y : Mat P Q) (hY : IsKC Y) : fockAct1 P Q R S Y f + (c * Y.trace) • f = 0 := by
  set A : Mat P Q := (1/2 : ℂ) • (Y - Yᴴ) with hAdef
  set B : Mat P Q := (1/(2*Complex.I)) • (Y + Yᴴ) with hBdef
  have hYAB : Y = A + Complex.I • B := by
    rw [hAdef, hBdef, smul_smul]
    have : Complex.I * (1 / (2 * Complex.I)) = 1/2 := by field_simp
    rw [this, ← smul_add]; ext a b; simp; ring
  have hcY := kc_conj Y hY
  have sw : ∀ a b : Ix P Q, ¬ sameBlock a b → ¬ sameBlock b a := by
    intro a b; rcases a with a | a <;> rcases b with b | b <;> simp [sameBlock]
  have hA1 : IsKC A := by intro a b hab; simp [hAdef, hY a b hab, hY b a (sw a b hab)]
  have hB1 : IsKC B := by intro a b hab; simp [hBdef, hY a b hab, hY b a (sw a b hab)]
  have hA2 : Aᴴ = -A := by
    rw [hAdef, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    ext a b; simp; ring
  have hB2 : Bᴴ = -B := by
    rw [hBdef, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    have : star (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
      simp [Complex.ext_iff, div_eq_mul_inv]
    rw [this]; ext a b; simp; ring
  have hA := h A hA1 (upq_of A hA1 hA2)
  have hB := h B hB1 (upq_of B hB1 hB2)
  clear_value A B
  clear hAdef hBdef
  rw [hYAB, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Matrix.trace_add, Matrix.trace_smul]
  calc _ = (fockAct1 P Q R S A f + (c * A.trace) • f) + Complex.I • (fockAct1 P Q R S B f + (c * B.trace) • f) := by
          simp only [smul_eq_mul]; module
    _ = 0 := by rw [hA, hB, smul_zero, add_zero]
end GlobalTheory.NoFixOne
end
end
section
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.NoFixOne
open MvPolynomial Formalism.BasicNotions.TH
theorem no_fixed_fock_polynomial : ∀ (P Q R S : ℕ) (c : ℂ) (f : Formalism.BasicNotions.TH.Pol P Q R S), S < Q → c.re < ((R : ℝ) - S) / 2 →
    (∀ Y : Formalism.BasicNotions.TH.Mat P Q, Formalism.BasicNotions.TH.IsKC Y → Y ∈ Formalism.BasicNotions.TH.upq P Q →
      Formalism.BasicNotions.TH.fockAct1 P Q R S Y f + (c * Y.trace) • f = 0) → f = 0 := by
  intro P Q R S c f hSQ hc h
  apply MvPolynomial.funext
  intro pt
  obtain ⟨v, hv0, hv⟩ := exists_ker hSQ (fun a x => pt (Sum.inr a, Sum.inr x))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  have hi' : v i ≠ 0 := hi
  set u : Fin Q → ℂ := Pi.single i (v i)⁻¹ with hu
  have huv : ∑ a, v a * u a = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [hu, hi']
    · intro b _ hb; simp [hu, hb]
    · simp
  have hY := ext_kc c f h (Yv v u) (Yv_kc v u)
  rw [Yv_trace, huv, mul_one] at hY
  have hc' := comp pt v u f hv huv
  set w : Fin R → ℂ := fun x => ∑ b, u b * pt (Sum.inr b, Sum.inl x) with hw
  have h2 := congrArg (aeval (path pt v w)) hY
  rw [map_add, map_zero, hc', map_smul, Polynomial.smul_eq_C_mul] at h2
  have hψ : aeval (path pt v w) f = 0 := by
    apply ode _ ((((R : ℂ) - S) / 2) - c)
    · have : ((((R : ℂ) - S) / 2) - c).re = ((R : ℝ) - S) / 2 - c.re := by simp
      rw [this]; linarith
    · have e : Polynomial.C ((((R : ℂ) - S) / 2) - c) = -Polynomial.C (((S : ℂ) - R) / 2) - Polynomial.C c := by
        rw [← map_neg, ← map_sub]; congr 1; ring
      rw [e]; linear_combination -h2
  rw [← path_eval pt v w f, hψ]; simp
end GlobalTheory.NoFixOne
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ (P Q R S : ℕ) (c : ℂ) (f : Formalism.BasicNotions.TH.Pol P Q R S), S < Q → c.re < ((R : ℝ) - S) / 2 →
    (∀ Y : Formalism.BasicNotions.TH.Mat P Q, Formalism.BasicNotions.TH.IsKC Y → Y ∈ Formalism.BasicNotions.TH.upq P Q →
      Formalism.BasicNotions.TH.fockAct1 P Q R S Y f + (c * Y.trace) • f = 0) → f = 0 := by
  first | exact @GlobalTheory.NoFixOne.no_fixed_fock_polynomial | exact GlobalTheory.NoFixOne.no_fixed_fock_polynomial | (intros; apply GlobalTheory.NoFixOne.no_fixed_fock_polynomial <;> assumption)
