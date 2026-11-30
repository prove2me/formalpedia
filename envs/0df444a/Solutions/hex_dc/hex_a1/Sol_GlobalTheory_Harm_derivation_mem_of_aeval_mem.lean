-- Prove2me | solution 1 for GlobalTheory.Harm.derivation_mem_of_aeval_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:30:53.751124+00:00
-- url     : https://prove2.me/submissions/7b56d6a7-09aa-4a91-96c9-fe6d1b98389c

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Theorems.hex_d4.hex_af.Thm_GlobalTheory_Harm_sum_smul_mem_of_sum_pow_smul_mem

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
variable {K V ι : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
namespace GlobalTheory.Harm
theorem _root_.solution {σ : Type*} (W : Submodule K (MvPolynomial σ K))
    (D : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (w : MvPolynomial σ K)
    (h : ∀ s : K, aeval (fun v => X v + s • D (X v)) w ∈ W) : D w ∈ W := by
  classical
  let Φ : MvPolynomial σ K →ₐ[K] Polynomial (MvPolynomial σ K) :=
    aeval fun v => Polynomial.C (X v) + Polynomial.X * Polynomial.C (D (X v))
  have hev (s : K) (P : MvPolynomial σ K) :
      (Φ P).eval (C s) = aeval (fun v => X v + s • D (X v)) P := by
    induction P using MvPolynomial.induction_on with
    | C r => simp [Φ, algHom_C]
    | add P Q hP hQ => simp only [map_add, Polynomial.eval_add, hP, hQ]
    | mul_X P v hP =>
      rw [map_mul, map_mul, Polynomial.eval_mul, hP]
      simp only [Φ, aeval_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, smul_eq_C_mul]
  have hco (P : MvPolynomial σ K) : (Φ P).coeff 0 = P ∧ (Φ P).coeff 1 = D P := by
    induction P using MvPolynomial.induction_on with
    | C r => simp [Φ, algHom_C, Polynomial.coeff_C]
    | add P Q hP hQ => simp only [map_add, Polynomial.coeff_add, hP, hQ, and_self]
    | mul_X P v hP =>
      have e : Φ (P * X v) = Φ P * Polynomial.C (X v) +
          Polynomial.X * (Φ P * Polynomial.C (D (X v))) := by
        rw [map_mul]; simp only [Φ, aeval_X]; ring
      rw [e]
      obtain ⟨h0, h1⟩ := hP
      constructor
      · rw [Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_X_mul_zero, h0, add_zero]
      · rw [Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_X_mul,
          Polynomial.coeff_mul_C, h0, h1, Derivation.leibniz]
        simp only [smul_eq_mul]; ring
  have := sum_smul_mem_of_sum_pow_smul_mem W (Φ w).support id (Φ w).coeff (fun u _ => by
    have := h u
    rw [← hev, Polynomial.eval_eq_sum, Polynomial.sum_def] at this
    simpa [smul_eq_C_mul, mul_comm] using this) (fun n => if n = 1 then 1 else 0)
  rw [← (hco w).2]
  by_cases h1 : 1 ∈ (Φ w).support
  · simpa [ite_smul, h1] using this
  · rw [Polynomial.notMem_support_iff.mp h1]; exact W.zero_mem
end GlobalTheory.Harm
