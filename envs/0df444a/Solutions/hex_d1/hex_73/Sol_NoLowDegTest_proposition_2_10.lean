-- Prove2me | solution 1 for NoLowDegTest.proposition_2_10
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:33:28.758902+00:00
-- url     : https://prove2.me/submissions/1b2ea204-0a26-4c54-be02-5e78538d15af

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (ℓ : ℕ) (M : Matrix (Fin ℓ) ι (ZMod q)) (t : ℕ) (s : Fin ℓ → ZMod q) :
    ∑ a, ‖(synProj M t s *ᵥ tensorPow (plusState ι) t) a‖ ^ 2 = synProb M t s := by
  have h1 : ∀ a : Fin t → ι, ‖(synProj M t s *ᵥ tensorPow (plusState ι) t) a‖ ^ 2 =
      if M *ᵥ (errVec a : ι → ZMod q) = s then ((Fintype.card ι : ℝ) ^ t)⁻¹ else 0 := by
    intro a
    simp only [synProj, Matrix.mulVec_diagonal, tensorPow, plusState, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    split_ifs with h
    · rw [one_mul, norm_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), ← pow_mul, mul_comm t 2, pow_mul, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _), inv_pow]
    · simp
  rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  unfold synProb
  rw [div_eq_mul_inv]
