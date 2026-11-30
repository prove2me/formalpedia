-- Prove2me | solution 1 for ModelDimension.Alg.dense_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:15:07.774418+00:00
-- url     : https://prove2.me/submissions/8fe8c087-468a-43fb-8d05-bc50060f4130

import Mathlib
import Definitions.hex_a5.hex_15.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EventuallyRoot
import Theorems.hex_21.hex_0b.Thm_ModelDimension_Alg_exists_deriv
import Theorems.hex_1e.hex_ef.Thm_ModelDimension_Alg_exists_small

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Filter Topology
open ModelDimension ModelDimension.Alg
variable {K : Type} [NormedField K]
namespace ModelDimension.Alg
theorem _root_.solution [CharZero K] (hH : HenselN K) (hZ : ∀ z : ℤ, ‖(z : K)‖ ≤ 1) (N : ℕ) (hN0 : N ≠ 0)
    (hN : ‖(N : K)‖ < 1)
    (hC : ∀ α : K, ‖α‖ ≤ 1 → ∃ m : ℕ, ∀ δ > 0, ∃ P : ℤ[X], P.Monic ∧ P.natDegree = m ∧ ‖aeval α P‖ < δ) :
    Dense {x : K | IsAlgebraic ℤ x} := by
  have hloc : ∀ α : K, ‖α‖ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ β : K, IsAlgebraic ℤ β ∧ ‖β - α‖ < ε := by
    intro α hα ε hε
    obtain ⟨m, hm⟩ := hC α hα
    have hε' : 0 < min ε 1 := lt_min hε one_pos
    have hfac : 0 < ‖(m.factorial : K)‖ :=
      norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m))
    obtain ⟨δ, hδ, hQ⟩ :=
      ModelDimension.Alg.exists_deriv α (min ε 1) hε' m _ hfac
    obtain ⟨P, hPm, hPd, hPδ⟩ := hm δ hδ
    have hcoeff : P.coeff m = 1 := by
      rw [← hPd]
      exact hPm.coeff_natDegree
    have hDP : derivative^[m] P = C ((m.factorial : ℕ) : ℤ) := by
      have hdeg : (derivative^[m] P).natDegree ≤ 0 := by
        have := natDegree_iterate_derivative P m
        rw [hPd, Nat.sub_self] at this
        exact this
      rw [eq_C_of_natDegree_le_zero hdeg, coeff_iterate_derivative, zero_add,
        Nat.descFactorial_self, hcoeff]
      simp
    have hval : aeval α (derivative^[m] P) = (m.factorial : K) := by
      rw [hDP]
      simp
    obtain ⟨Q, hQ'⟩ := hQ P (le_of_eq (by rw [hval])) hPδ
    have hpos : 0 < ‖aeval α (derivative Q)‖ ^ 2 :=
      (mul_pos_iff_of_pos_left hε').1 (lt_of_le_of_lt (norm_nonneg _) hQ')
    have hev : ∀ y : K, (Q.map (algebraMap ℤ K)).eval y = aeval y Q :=
      fun y => eval_map_algebraMap Q y
    have hev' : (Q.map (algebraMap ℤ K)).derivative.eval α = aeval α (derivative Q) := by
      rw [derivative_map, eval_map_algebraMap]
    have hcoef : ∀ k, ‖(Q.map (algebraMap ℤ K)).coeff k‖ ≤ 1 := fun k => by
      rw [coeff_map]
      simpa using hZ (Q.coeff k)
    have hlt : ‖(Q.map (algebraMap ℤ K)).eval α‖ <
        ‖(Q.map (algebraMap ℤ K)).derivative.eval α‖ ^ 2 := by
      rw [hev, hev']
      exact lt_of_lt_of_le hQ' (mul_le_of_le_one_left (sq_nonneg _) (min_le_right _ _))
    obtain ⟨β, hβ, hβα⟩ := hH _ α hcoef hα hlt
    refine ⟨β, ⟨Q, ?_, ?_⟩, ?_⟩
    · rintro rfl
      simp at hQ'
    · rw [← hev]
      exact hβ
    · calc ‖β - α‖ ≤ ‖(Q.map (algebraMap ℤ K)).eval α‖ /
              ‖(Q.map (algebraMap ℤ K)).derivative.eval α‖ ^ 2 := hβα
        _ = ‖aeval α Q‖ / ‖aeval α (derivative Q)‖ ^ 2 := by rw [hev, hev']
        _ < min ε 1 := (div_lt_iff₀ hpos).2 hQ'
        _ ≤ ε := min_le_left _ _
  rw [Metric.dense_iff]
  intro x r hr
  have hν : ((N : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 hN0
  obtain ⟨M, hM0, hM⟩ :=
    ModelDimension.Alg.exists_small hν hN ({()} : Finset Unit) (fun _ => x)
  have hMx : ‖(N : K) ^ M * x‖ < 1 := hM () (Finset.mem_singleton_self _)
  have htpos : 0 < ‖(N : K) ^ M‖ := norm_pos_iff.2 hM0
  obtain ⟨β, hβ, hβx⟩ := hloc _ hMx.le (r * ‖(N : K) ^ M‖) (mul_pos hr htpos)
  have hNa : IsAlgebraic ℤ ((N : K) ^ M) := (isAlgebraic_natCast N).pow M
  refine ⟨β / (N : K) ^ M, ?_, ?_⟩
  · rw [mem_ball_iff_norm]
    have h : β / (N : K) ^ M - x = (β - (N : K) ^ M * x) / (N : K) ^ M := by
      rw [sub_div, mul_div_cancel_left₀ x hM0]
    rw [h, norm_div, div_lt_iff₀ htpos]
    exact hβx
  · show IsAlgebraic ℤ (β / (N : K) ^ M)
    rw [div_eq_mul_inv]
    exact hβ.mul hNa.inv
end ModelDimension.Alg
