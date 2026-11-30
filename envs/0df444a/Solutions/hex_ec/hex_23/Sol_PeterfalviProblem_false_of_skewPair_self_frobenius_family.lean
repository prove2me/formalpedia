-- Prove2me | solution 1 for PeterfalviProblem.false_of_skewPair_self_frobenius_family
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:17:38.841878+00:00
-- url     : https://prove2.me/submissions/7793394a-63a4-4b96-b723-e123d6443fd2

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Theorems.hex_f4.hex_c7.Thm_PeterfalviProblem_SkewPair_self_right_eq_zero
import Theorems.hex_0a.hex_19.Thm_PeterfalviProblem_SkewPair_self_left_eq_zero
import Theorems.hex_ec.hex_20.Thm_PeterfalviProblem_SkewPair_conjPair_of_self
import Theorems.hex_a8.hex_22.Thm_PeterfalviProblem_SkewPair_conjPair_of_self_neg
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_29.hex_35.Thm_PeterfalviProblem_false_of_conjPair_frobenius_family
import Theorems.hex_ae.hex_f6.Thm_PeterfalviProblem_isSquare_or_isSquare_neg_galois
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
import Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
import Theorems.hex_a7.hex_0f.Thm_PeterfalviProblem_normOneVal_mul
import Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
attribute [local simp] PeterfalviProblem.conjGen_def
attribute [local simp] PeterfalviProblem.layerFieldHom_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneVal_inv
attribute [local simp] PeterfalviProblem.normOneVal_mul
attribute [local simp] PeterfalviProblem.normOneVal_pow



set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hq3 : q ≠ 3) (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {A X Y : GaloisField p q} (hA0 : A ≠ 0) (hXY : ¬(X = 0 ∧ Y = 0))
    (hfam : ∀ j : ℕ, SkewPair data e (A ^ p ^ j) (A ^ p ^ j) (X ^ p ^ j) (Y ^ p ^ j)) :
    False := by
  subst hp
  have h00 : SkewPair data e A A X Y := by simpa using hfam 0
  -- the two weights vanish together, so both are non-zero
  have hX0 : X ≠ 0 := by
    intro h0
    exact hXY ⟨h0, SkewPair.self_right_eq_zero (by rwa [h0] at h00)⟩
  have hY0 : Y ≠ 0 := by
    intro h0
    exact hXY ⟨SkewPair.self_left_eq_zero (by rwa [h0] at h00), h0⟩
  rcases isSquare_or_isSquare_neg_galois rfl hqprime.ne_zero hqodd hA0 with hsq | hnsq
  · -- read forwards: the pairs `(X A^{-e}, Y A^{-e})`
    have hfam' : ∀ j : ℕ,
        ConjPair data e ((X * (A ^ e)⁻¹) ^ 3 ^ j) ((Y * (A ^ e)⁻¹) ^ 3 ^ j) := by
      intro j
      have h := SkewPair.conjPair_of_self (hfam j) (hsq.pow _) (pow_ne_zero _ hA0)
      rw [show (X * (A ^ e)⁻¹) ^ 3 ^ j = X ^ 3 ^ j * ((A ^ 3 ^ j) ^ e)⁻¹ by
          rw [mul_pow, inv_pow, pow_right_comm],
        show (Y * (A ^ e)⁻¹) ^ 3 ^ j = Y ^ 3 ^ j * ((A ^ 3 ^ j) ^ e)⁻¹ by
          rw [mul_pow, inv_pow, pow_right_comm]]
      exact h
    exact false_of_conjPair_frobenius_family data rfl hqprime hq3 hqodd he hcube hexp
      (mul_ne_zero hX0 (inv_ne_zero (pow_ne_zero _ hA0))) hfam'
  · -- read backwards: the pairs `(Y (-A)^{-e}, X (-A)^{-e})`
    have hfam' : ∀ j : ℕ,
        ConjPair data e ((Y * ((-A) ^ e)⁻¹) ^ 3 ^ j) ((X * ((-A) ^ e)⁻¹) ^ 3 ^ j) := by
      intro j
      have hodd3j : Odd (3 ^ j : ℕ) := (by decide : Odd (3 : ℕ)).pow
      have hAneg : (-A) ^ 3 ^ j = -(A ^ 3 ^ j) := hodd3j.neg_pow A
      have hAj : IsSquare (-(A ^ 3 ^ j)) := by
        rw [← hAneg]
        exact hnsq.pow _
      have h := SkewPair.conjPair_of_self_neg (hfam j) hAj (pow_ne_zero _ hA0)
      rw [show (Y * ((-A) ^ e)⁻¹) ^ 3 ^ j = Y ^ 3 ^ j * ((-(A ^ 3 ^ j)) ^ e)⁻¹ by
          rw [mul_pow, inv_pow, pow_right_comm, hAneg],
        show (X * ((-A) ^ e)⁻¹) ^ 3 ^ j = X ^ 3 ^ j * ((-(A ^ 3 ^ j)) ^ e)⁻¹ by
          rw [mul_pow, inv_pow, pow_right_comm, hAneg]]
      exact h
    exact false_of_conjPair_frobenius_family data rfl hqprime hq3 hqodd he hcube hexp
      (mul_ne_zero hY0 (inv_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hA0)))) hfam'
end PeterfalviProblem
