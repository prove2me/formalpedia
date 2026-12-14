-- Prove2me | solution 1 for GeneralQPA.lemma_S4_21
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T12:57:56.535173+00:00
-- url     : https://prove2.me/submissions/c5b7b6c9-50f5-438f-8008-6e32ade42ee9

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams
set_option autoImplicit false
namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

theorem main : ∃ K : ℝ, ∀ y : ℕ,
      |Real.log (Nat.factorial y : ℝ) - (gEnt y - y)| ≤ K * Real.log ((y : ℝ) + 1) := by
  refine ⟨4, fun y => ?_⟩
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [gEnt]
  have hy0 : y ≠ 0 := hy.ne'
  have hyr : (1:ℝ) ≤ y := by exact_mod_cast hy
  have hlo : √Real.pi ≤ Stirling.stirlingSeq y := Stirling.sqrt_pi_le_stirlingSeq hy0
  have hhi : Stirling.stirlingSeq y ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le (y-1)) |>.trans_eq' (by simp [Nat.sub_add_cancel hy]) |>.trans_eq (by simp)
  rw [Stirling.stirlingSeq_one] at hhi
  have hpi : (1:ℝ) ≤ √Real.pi := by
    rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
  have hs1 : (1:ℝ) ≤ Stirling.stirlingSeq y := hpi.trans hlo
  have hs2 : Stirling.stirlingSeq y ≤ Real.exp 1 := by
    refine hhi.trans ?_
    have : (1:ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    exact div_le_self (Real.exp_pos 1).le this
  have hl0 : 0 ≤ Real.log (Stirling.stirlingSeq y) := Real.log_nonneg hs1
  have hl1 : Real.log (Stirling.stirlingSeq y) ≤ 1 := by
    have := Real.log_le_log (by linarith) hs2
    simpa using this
  have hyp : (0:ℝ) < y := by linarith
  have hfact : (Nat.factorial y : ℝ) = Stirling.stirlingSeq y * (√(2 * y) * ((y:ℝ) / Real.exp 1) ^ y) := by
    unfold Stirling.stirlingSeq
    have : (√(2 * (y:ℝ)) * ((y:ℝ) / Real.exp 1) ^ y) ≠ 0 := by positivity
    field_simp
  have hs0 : 0 < Stirling.stirlingSeq y := by linarith
  have hlog : Real.log (Nat.factorial y : ℝ) = Real.log (Stirling.stirlingSeq y) + (Real.log 2 + Real.log y) / 2 + (y * Real.log y - y) := by
    rw [hfact, Real.log_mul hs0.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (by positivity), Real.log_mul (by norm_num) hyp.ne', Real.log_pow,
      Real.log_div hyp.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have hL2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hmono : Real.log y ≤ Real.log ((y:ℝ)+1) := Real.log_le_log hyp (by linarith)
  have hmono2 : Real.log 2 ≤ Real.log ((y:ℝ)+1) := Real.log_le_log (by norm_num) (by linarith)
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg hyr
  have : gEnt y - y = y * Real.log y - y := by simp [gEnt]
  rw [this, hlog]
  rw [abs_le]
  constructor <;> nlinarith

end GeneralQPA

theorem solution : ∃ K : ℝ, ∀ y : ℕ,
      |Real.log (Nat.factorial y : ℝ) - (GeneralQPA.gEnt y - y)| ≤ K * Real.log ((y : ℝ) + 1) :=
  GeneralQPA.main
