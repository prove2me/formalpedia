-- Prove2me | Theorems.hex_0e.hex_f0.Thm_SpeedScaling_AVR_allocation_lower_bound
-- name    : SpeedScaling.AVR.allocation_lower_bound
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-19T09:10:33.038004+00:00
-- url     : https://prove2.me/theorems/0ef00057-ab80-5ca1-895b-c61a1d809eec
-- title:
--   Every feasible schedule induces a work allocation with no larger quadratic energy
-- statement:
--   With the same partition, for any piecewise-constant feasible schedule $S$ put $w_{ji}=\int_{\tau_i}^{\tau_{i+1}}\mathrm{execSpeed}_S\,j$ for cells inside $[a_j,b_j]$ and $0$ otherwise. Then $w$ is an admissible allocation and, by Cauchy--Schwarz on each cell, $\sum_i(\sum_j w_{ji})^2/(\tau_{i+1}-\tau_i)\le\int_{t_0}^{t_1}s(t)^2\,dt$.
-- source:
--   child lemma of SpeedScaling.AVR.exists_optimal

import Definitions.hex_06.hex_07.Def_SpeedScaling_AVR_Model
set_option autoImplicit false
open SpeedScaling.AVR

theorem SpeedScaling.AVR.allocation_lower_bound
    {n m : ℕ} (J : Instance n) (τ : Fin (m + 1) → ℝ) (hτ : StrictMono τ)
    (h0 : τ 0 = J.t0) (h1 : τ (Fin.last m) = J.t1)
    (hrefa : ∀ j, ∃ i, τ i = J.a j) (hrefb : ∀ j, ∃ i, τ i = J.b j)
    (S : Schedule n) (hS : IsSchedule J S) (hF : Feasible J S) :
    ∃ w : Fin n → Fin m → ℝ, (∀ j i, 0 ≤ w j i) ∧
      (∀ j i, ¬ (J.a j ≤ τ i.castSucc ∧ τ i.succ ≤ J.b j) → w j i = 0) ∧
      (∀ j, ∑ i, w j i = J.R j) ∧
      ∑ i : Fin m, (∑ j, w j i) ^ 2 / (τ i.succ - τ i.castSucc) ≤ energy (fun x : ℝ => x ^ 2) J S := by sorry
