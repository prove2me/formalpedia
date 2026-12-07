-- Prove2me | solution 1 for SmallBiasPRF.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:12:17.749096+00:00
-- url     : https://prove2.me/submissions/00866a99-7f0f-408d-8605-042f3a0cd22d

import Mathlib
import Definitions.hex_27.hex_f3.Def_SmallBiasPRF_KB

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator Matrix

namespace SB15

open SmallBiasPRF

section bridge
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma nsq (y : ι → ℝ) : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ ι)‖ ^ 2 = y ⬝ᵥ y := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

lemma bridge2 (A : Matrix ι ι ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x : ι → ℝ, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ c ^ 2 * (x ⬝ᵥ x)) : ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc (fun x => ?_)
  have hx := h (WithLp.ofLp x)
  have e1 : ‖x‖ ^ 2 = WithLp.ofLp x ⬝ᵥ WithLp.ofLp x := by
    rw [← nsq]
  have e2 : ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A x‖ ^ 2
      = (A *ᵥ WithLp.ofLp x) ⬝ᵥ (A *ᵥ WithLp.ofLp x) := by
    rw [← nsq]; rfl
  rw [← e1, ← e2, ← mul_pow] at hx
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num) |>.1 hx

end bridge

variable {n m₁ : ℕ}

theorem Lambda_abs {α : Type*} (B : Finset α) (S : α → ZMod 3) : |Lambda B S| ≤ 1 := by
  unfold Lambda
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  have h1 : |∑ ρ : ZMod 3, ∏ a ∈ B, (-1 : ℝ) ^ (S a + ρ).val| ≤ ∑ _ρ : ZMod 3, (1 : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ρ _ => ?_)
    rw [Finset.abs_prod]
    refine le_of_eq (Finset.prod_eq_one fun a _ => ?_)
    rw [abs_pow, abs_neg, abs_one, one_pow]
  have h2 : ∑ _ρ : ZMod 3, (1 : ℝ) = 3 := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card]; norm_num
  rw [h2] at h1
  linarith

theorem DB_norm (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
    (A : Finset (Fin n → ZMod 2)) (B : Finset A) : ‖DB H A B‖ ≤ 1 := by
  unfold DB
  rw [Matrix.l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro S
  rw [Real.norm_eq_abs, abs_pow]
  have := Lambda_abs B (S : A → ZMod 3)
  exact pow_le_one₀ (abs_nonneg _) this

theorem Qx_mulVec (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
    (A : Finset (Fin n → ZMod 2)) (x : Fin m₁) (f : stateSpace H A → ℝ) (S : stateSpace H A) :
    (Qx H A x *ᵥ f) S = (1 / 3 : ℝ) * ∑ ρ : ZMod 3,
      f (S + ρ • (⟨updVec H A x, Submodule.subset_span ⟨x, rfl⟩⟩ : stateSpace H A)) := by
  classical
  set u : stateSpace H A := ⟨updVec H A x, Submodule.subset_span ⟨x, rfl⟩⟩ with hu
  have hQ : ∀ S' : stateSpace H A, Qx H A x S S'
      = (1 / 3 : ℝ) * ∑ ρ : ZMod 3, if S + ρ • u = S' then (1 : ℝ) else 0 := by
    intro S'
    unfold Qx
    congr 1
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have : ((S : A → ZMod 3) + ρ • updVec H A x = (S' : A → ZMod 3)) ↔ S + ρ • u = S' := by
      constructor
      · intro h; exact Subtype.ext h
      · intro h; exact congrArg Subtype.val h
    simp only [this]
  simp only [Matrix.mulVec, dotProduct, hQ]
  simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp

theorem Qx_norm (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
    (A : Finset (Fin n → ZMod 2)) (x : Fin m₁) : ‖Qx H A x‖ ≤ 1 := by
  classical
  refine bridge2 _ 1 zero_le_one (fun f => ?_)
  set u : stateSpace H A := ⟨updVec H A x, Submodule.subset_span ⟨x, rfl⟩⟩ with hu
  rw [one_pow, one_mul]
  simp only [dotProduct, Qx_mulVec]
  have hpt : ∀ S : stateSpace H A,
      ((1 / 3 : ℝ) * ∑ ρ : ZMod 3, f (S + ρ • u)) * ((1 / 3 : ℝ) * ∑ ρ : ZMod 3, f (S + ρ • u))
        ≤ (1 / 3 : ℝ) * ∑ ρ : ZMod 3, f (S + ρ • u) * f (S + ρ • u) := by
    intro S
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod 3)))
      (f := fun ρ => f (S + ρ • u))
    rw [Finset.card_univ, ZMod.card] at h
    have h' : (∑ ρ : ZMod 3, f (S + ρ • u)) ^ 2 ≤ 3 * ∑ ρ : ZMod 3, f (S + ρ • u) ^ 2 := by
      exact_mod_cast h
    simp only [sq] at h'
    nlinarith
  refine le_trans (Finset.sum_le_sum fun S _ => hpt S) ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hshift : ∀ ρ : ZMod 3, ∑ S : stateSpace H A, f (S + ρ • u) * f (S + ρ • u)
      = ∑ S : stateSpace H A, f S * f S := by
    intro ρ
    exact Fintype.sum_equiv (Equiv.addRight (ρ • u)) _ _ (fun S => rfl)
  rw [Finset.sum_congr rfl (fun ρ _ => hshift ρ), Finset.sum_const, Finset.card_univ, ZMod.card]
  rw [nsmul_eq_mul]
  push_cast
  linarith [show (1 / 3 : ℝ) * (3 * ∑ S : stateSpace H A, f S * f S)
    = ∑ S : stateSpace H A, f S * f S by ring]

theorem Qavg_norm [NeZero m₁] (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
    (A : Finset (Fin n → ZMod 2)) : ‖Qavg H A‖ ≤ 1 := by
  unfold Qavg
  rw [norm_smul, Real.norm_eq_abs, Fintype.card_fin]
  have hm : (0 : ℝ) < m₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m₁)
  rw [abs_of_pos (inv_pos.2 hm)]
  have h1 : ‖∑ x, Qx H A x‖ ≤ ∑ _x : Fin m₁, (1 : ℝ) :=
    le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun x _ => Qx_norm H A x)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  calc (m₁ : ℝ)⁻¹ * ‖∑ x, Qx H A x‖ ≤ (m₁ : ℝ)⁻¹ * m₁ :=
        mul_le_mul_of_nonneg_left h1 (inv_pos.2 hm).le
    _ = 1 := inv_mul_cancel₀ hm.ne'

end SB15

open SmallBiasPRF in
theorem solution (n m₁ : ℕ) [NeZero n] [NeZero m₁]
    (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2)) (A : Finset (Fin n → ZMod 2))
    (B : Finset A) (x : Fin m₁) :
    ‖KBx H A B x‖ ≤ 1 ∧ ‖KB H A B‖ ≤ 1 := by
  constructor
  · unfold KBx
    refine le_trans (Matrix.l2_opNorm_mul _ _) ?_
    have h1 := SB15.Qx_norm H A x
    have h2 := SB15.DB_norm H A B
    nlinarith [norm_nonneg (Qx H A x), norm_nonneg (DB H A B)]
  · unfold KB
    refine le_trans (Matrix.l2_opNorm_mul _ _) ?_
    have h1 := SB15.Qavg_norm H A
    have h2 := SB15.DB_norm H A B
    nlinarith [norm_nonneg (Qavg H A), norm_nonneg (DB H A B)]
