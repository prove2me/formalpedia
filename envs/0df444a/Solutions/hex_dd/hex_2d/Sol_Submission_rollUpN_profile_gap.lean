-- Prove2me | solution 1 for Submission.rollUpN_profile_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:40:18.343707+00:00
-- url     : https://prove2.me/submissions/3276dace-5305-4205-bb5c-8a340a85f4e0

module
public import Definitions.hex_2f.hex_e3.Def_RamanujanNested
public import Definitions.hex_86.hex_ae.Def_RamanujanNested_Solution
public import Theorems.hex_a6.hex_cc.Thm_Submission_rollUpN_succ
public import Theorems.hex_09.hex_28.Thm_RamanujanNested_rollUpN_profile_gap
public import Theorems.hex_f8.hex_be.Thm_RamanujanNested_rollUpN_succ

section
private theorem rollUpN_eq (n : ℕ) (a : ℕ → ℝ) (T : ℝ) (d : ℕ) :
    Submission.rollUpN n a T d = RamanujanNested.rollUpN n a T d := by
  induction d generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Submission.rollUpN_succ, RamanujanNested.rollUpN_succ, ih]
end

set_option autoImplicit true
@[expose] public section

namespace Submission
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (d : ℕ) (a R : ℕ → ℝ)
    (hR : ∀ k, 1 ≤ R (k + 1))
    (ha : ∀ k, R (k + 1) ^ n = 1 + a (k + 1) * R (k + 2)) :
    0 ≤ R 1 - Submission.rollUpN n a 1 d ∧
      R 1 - Submission.rollUpN n a 1 d ≤
        R 1 * ∏ j ∈ Finset.range d, (1 - 1 / R (j + 1)) := by
  rw [rollUpN_eq]
  obtain ⟨_, h0, h1⟩ := RamanujanNested.rollUpN_profile_gap (by omega) d a R hR ha
  exact ⟨h0, h1⟩
end Submission
