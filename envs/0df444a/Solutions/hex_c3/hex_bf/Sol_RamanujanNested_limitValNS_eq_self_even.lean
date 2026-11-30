-- Prove2me | solution 1 for RamanujanNested.limitValNS_eq_self_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:07:38.674949+00:00
-- url     : https://prove2.me/submissions/5da82dc6-7f2e-4c6a-b67b-c5373339667b

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
public import Theorems.hex_3c.hex_8d.Thm_RamanujanNested_limitValNS_le
public import Theorems.hex_9e.hex_2a.Thm_RamanujanNested_deficitS_le_ceiling
public import Theorems.hex_41.hex_6c.Thm_RamanujanNested_deficitS_quadratic_lower

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (hne : Even n) {N : ℝ} (hN : 2 ≤ N) :
    limitValNS n N = N := by
  by_contra hne'
  have hlt : limitValNS n N < N := lt_of_le_of_ne (limitValNS_le hn hN) hne'
  have hδ0_pos : 0 < deficitS n N := by unfold deficitS; linarith
  have hN0pos : (0 : ℝ) < N * (N - 1) := by nlinarith
  obtain ⟨j, hj⟩ := exists_nat_gt (N * (N - 1) / deficitS n N - N)
  have hjnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hNj : (2 : ℝ) ≤ N + (j : ℝ) := by linarith
  have hNjm1_pos : (0 : ℝ) < N + (j : ℝ) - 1 := by linarith
  have hlow := deficitS_quadratic_lower hn hne hN j
  have hceil := deficitS_le_ceiling hn hNj
  have hprod : N * (N - 1) < (N + (j : ℝ)) * deficitS n N := by
    have h1 : N * (N - 1) / deficitS n N < N + (j : ℝ) := by linarith
    rwa [div_lt_iff₀ hδ0_pos] at h1
  have hfinal : N + (j : ℝ) - 1 <
      deficitS n N * ((N + (j : ℝ)) * (N + (j : ℝ) - 1)) / (N * (N - 1)) := by
    rw [lt_div_iff₀ hN0pos]
    nlinarith [mul_lt_mul_of_pos_right hprod hNjm1_pos]
  linarith [hlow, hceil, hfinal]
end RamanujanNested
