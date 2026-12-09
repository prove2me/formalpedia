-- Prove2me | solution 2 for SignlessLaplacianCore.chebU_mono_and_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:21:28.362305+00:00
-- url     : https://prove2.me/submissions/6969ab16-f9ad-4902-b60e-da70b665f95c

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R
import Theorems.hex_f2.hex_11.Thm_SignlessLaplacianCore_chebU_succ_succ

open SignlessLaplacianCore

theorem solution (k : Nat) :
    chebU k ≤ chebU (k + 1) ∧ chebU k % 2 = 1 ∧ chebU (k + 1) % 2 = 1 := by
  induction k with
  | zero => exact ⟨by decide, rfl, rfl⟩
  | succ j ih =>
    rcases ih with ⟨hle, hodd0, hodd1⟩
    have hrec : chebU (j + 2) = 4 * chebU (j + 1) - chebU j := chebU_succ_succ j
    refine ⟨?_, hodd1, ?_⟩
    · rw [hrec]; omega
    · rw [hrec]; omega
