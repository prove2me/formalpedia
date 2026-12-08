-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.zero_renewal_kernel_has_zero_density
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:32:15.747358+00:00
-- url     : https://prove2.me/submissions/ebcd50df-00fa-4c14-aa4f-bcdf6dcb7851

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Topology.Algebra.InfiniteSum.Basic

open MeasureTheory Set
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (hf : ∀ x > (0 : ℝ), f x = 0) :
    ∃ z : ℝ → ℝ, LoeffenRenaud2010.LogConvex z ∧
      (∀ x ≥ (0 : ℝ),
        Summable (fun n : ℕ => LoeffenRenaud2010.renewalPower f n x) ∧
        IntervalIntegrable z volume 0 x ∧
        (∑' n : ℕ, LoeffenRenaud2010.renewalPower f n x) =
          1 + ∫ s in (0 : ℝ)..x, z s) := by
  refine ⟨fun _ => 0, Or.inl (fun _ _ => rfl), ?_⟩
  intro x hx
  have H (n : ℕ) : LoeffenRenaud2010.renewalPower f (n+1) x = 0 := by
    simp only [LoeffenRenaud2010.renewalPower, if_pos hx]
    rw [intervalIntegral.integral_of_le hx]
    calc
      _ = ∫ y in Ioc 0 x, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro y hy
        change LoeffenRenaud2010.renewalPower f n (x-y) * f y = 0
        rw [hf y hy.1, mul_zero]
      _ = 0 := by simp
  have hNZ : ∀ n : ℕ, n ≠ 0 → LoeffenRenaud2010.renewalPower f n x = 0 := by
    intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => exact H n
  refine ⟨summable_of_ne_finset_zero (s := {0}) (by simpa using hNZ), intervalIntegrable_const, ?_⟩
  rw [tsum_eq_single 0 hNZ]
  simp [LoeffenRenaud2010.renewalPower,hx]
