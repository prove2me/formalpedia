-- Prove2me | solution 1 for YangMills.VacuumTransfer.norm_iterate
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T01:56:02.419865+00:00
-- url     : https://prove2.me/submissions/b6712917-2069-4ba9-91e2-3c4fcd8a8deb

import Definitions.hex_fc.hex_fb.Def_YangMillsTransferCore_Defs
import Mathlib
open scoped ComplexConjugate BigOperators
open Filter Topology
open YangMills
open YangMills.VacuumTransfer


theorem solution {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (V : VacuumTransfer H) {r : ℝ} (hr0 : 0 ≤ r)
    (hgap : ∀ x, ‖V.T (V.Q x)‖ ≤ r * ‖V.Q x‖) (n : ℕ) (x : H) :
    ‖V.step n (V.Q x)‖ ≤ r ^ n * ‖V.Q x‖ := by
  induction n with
  | zero => simp [V.step_zero]
  | succ n ih =>
    calc
      ‖V.step (n + 1) (V.Q x)‖ = ‖V.T (V.step n (V.Q x))‖ := by
        rw [V.step_succ]
      _ = ‖V.T (V.Q (V.step n x))‖ :=
        congrArg (fun y => ‖V.T y‖) (V.step_comm n x)
      _ ≤ r * ‖V.Q (V.step n x)‖ := hgap _
      _ = r * ‖V.step n (V.Q x)‖ :=
        congrArg (fun y => r * ‖y‖) (V.step_comm n x).symm
      _ ≤ r * (r ^ n * ‖V.Q x‖) := mul_le_mul_of_nonneg_left ih hr0
      _ = r ^ (n + 1) * ‖V.Q x‖ := by ring
