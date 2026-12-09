-- Prove2me | solution 1 for CoherenceMaintenanceV2.secular_omega0_support_overlap_independent_of_N
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T00:51:48.514723+00:00
-- url     : https://prove2.me/submissions/4e517c6b-c695-4f27-ba08-1aab003dc14c

import Definitions.hex_9e.hex_ac.Def_CoherenceMaintenanceV2_8RZAPN

open CoherenceMaintenanceV2

theorem solution (N : Nat) (hN : 1 ≤ N) :
    (List.range N).count 0 = 1 := by
  cases N with
  | zero => omega
  | succ m =>
    have hmem : ∀ k : Nat, (List.range k).count 0 = if k = 0 then 0 else 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ, List.count_append, ih]
        cases n with
        | zero => rfl
        | succ p => simp
    simp [hmem (m + 1)]
