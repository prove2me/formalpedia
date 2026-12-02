-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P03.garbage_coherence
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:25:27.90531+00:00
-- url     : https://prove2.me/submissions/f81ab68e-ca85-45f5-801f-684780fa0926

import Definitions.hex_59.hex_a7.Def_QAlgorithms_Papers_Independent_Intakethird100_P03
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate Matrix
open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P03

theorem solution {n w : ℕ} (G : Qubits n → Qubits n)
    (g : Qubits n → Qubits w) (c : EuclideanSpace ℂ (Qubits n))
    (hc : IsState c) (hphysical : Function.Injective (fun x => (G x, g x))) :
    traceRight (pureDensity (garbageState G g c)) =
      (∑ x, ∑ y, if g x = g y then
        (c x * conj (c y)) • (fun i j => (ket (G x)) i * conj ((ket (G y)) j)) else 0) ∧
    ((∃ z, ∀ x, g x = z) →
      traceRight (pureDensity (garbageState G g c)) = pureDensity (coherentImage G c)) ∧
    (Function.Injective g → traceRight (pureDensity (garbageState G g c)) =
      ∑ x, (‖c x‖ ^ 2 : ℂ) • pureDensity (ket (G x))) := by
  classical
  have htrace : traceRight (pureDensity (garbageState G g c)) =
      (∑ x, ∑ y, if g x = g y then
        (c x * conj (c y)) • (fun i j => (ket (G x)) i * conj ((ket (G y)) j)) else 0) := by
    ext i j
    simp only [traceRight, pureDensity, garbageState, Matrix.of_apply,
      WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, Pi.smul_apply, Pi.zero_apply, ite_apply, smul_eq_mul, map_sum, map_mul,
      Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      arg 2
      ext h
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hGx : i = G x <;> by_cases hGy : j = G y <;> by_cases hg : g x = g y <;>
      simp [ket, hGx, hGy, hg, eq_comm, mul_ite, ite_mul, mul_assoc]
  refine ⟨htrace, ?_, ?_⟩
  · rintro ⟨z, hg⟩
    rw [htrace]
    simp only [hg, ite_true]
    ext i j
    simp only [pureDensity, coherentImage, Matrix.of_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, Pi.smul_apply, Pi.zero_apply, ite_apply, smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply,
      map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  · intro hg
    rw [htrace]
    simp only [hg.eq_iff, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    apply Finset.sum_congr rfl
    intro x _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rfl
