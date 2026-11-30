-- Prove2me | solution 1 for ModelDimension.Alg.exists_root_adic_complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:45:57.91685+00:00
-- url     : https://prove2.me/submissions/59fe8cbc-55f0-4352-bb7a-6926795ae9f4

import Mathlib
import Definitions.hex_dd.hex_71.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsRootAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open ModelDimension ModelDimension.Alg
namespace ModelDimension.Alg
theorem _root_.solution {V : Type} [CommRing V] (I : Ideal V) [IsAdicComplete I V] (e : V) (he : e ∈ I)
    (q : V[X]) : ∃ y ∈ I, e + y + y ^ 2 * q.eval y = 0 := by
  let c : ℕ → V := fun n => Nat.rec 0 (fun _ b => -e - b ^ 2 * q.eval b) n
  have hc : ∀ n, c (n + 1) = -e - c n ^ 2 * q.eval (c n) := fun n => rfl
  have hI : ∀ n, c n ∈ I := by
    intro n
    induction n with
    | zero => exact I.zero_mem
    | succ n ih =>
      rw [hc]
      exact I.sub_mem (I.neg_mem he) (I.mul_mem_right _ (I.pow_mem_of_mem ih 2 (by norm_num)))
  have key : ∀ (y z : V) (n : ℕ), y ∈ I → z ∈ I → y - z ∈ I ^ n →
      y ^ 2 * q.eval y - z ^ 2 * q.eval z ∈ I ^ (n + 1) := by
    intro y z n hy hz h
    obtain ⟨k, hk⟩ := Polynomial.sub_dvd_eval_sub y z q
    have : y ^ 2 * q.eval y - z ^ 2 * q.eval z = (y - z) * ((y + z) * q.eval y + z * (z * k)) := by
      linear_combination z ^ 2 * hk
    rw [this, pow_succ]
    exact Ideal.mul_mem_mul h (I.add_mem (I.mul_mem_right _ (I.add_mem hy hz)) (I.mul_mem_right _ hz))
  have hstep : ∀ n, c (n + 1) - c n ∈ I ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := key _ _ n (hI (n + 1)) (hI n) ih
      have e2 : c (n + 1 + 1) - c (n + 1) =
          -(c (n + 1) ^ 2 * q.eval (c (n + 1)) - c n ^ 2 * q.eval (c n)) := by
        rw [hc (n + 1)]
        linear_combination -(hc n)
      rw [e2]
      exact (I ^ (n + 1)).neg_mem this
  have aux : ∀ m n, m ≤ n → c m ≡ c n [SMOD (I ^ m • ⊤ : Ideal V)] := by
    intro m n hmn
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one, SModEq.sub_mem]
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have : c m - c (n + 1) = (c m - c n) - (c (n + 1) - c n) := by ring
      rw [this]
      exact (I ^ m).sub_mem ih (Ideal.pow_le_pow_right hmn (hstep n))
  obtain ⟨a, ha⟩ := IsPrecomplete.prec' c (aux _ _)
  have ha' : ∀ n, c n - a ∈ I ^ n := fun n => by
    have := ha n
    rwa [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one, SModEq.sub_mem] at this
  have haI : a ∈ I := by
    have h1 := ha' 1
    rw [pow_one] at h1
    have : a = c 1 - (c 1 - a) := by ring
    rw [this]
    exact I.sub_mem (hI 1) h1
  refine ⟨a, haI, IsHausdorff.haus' (I := I) _ fun n => ?_⟩
  rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one, SModEq.zero]
  have h1 := key _ _ n (hI n) haI (ha' n)
  have h2 := ha' (n + 1)
  have : e + a + a ^ 2 * q.eval a = -(c (n + 1) - a) - (c n ^ 2 * q.eval (c n) - a ^ 2 * q.eval a) := by
    rw [hc]; ring
  rw [this]
  exact Ideal.pow_le_pow_right (Nat.le_succ n) ((I ^ (n + 1)).sub_mem ((I ^ (n + 1)).neg_mem h2) h1)
end ModelDimension.Alg
