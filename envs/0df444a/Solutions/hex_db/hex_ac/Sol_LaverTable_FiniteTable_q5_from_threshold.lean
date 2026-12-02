-- Prove2me | solution 1 for LaverTable.FiniteTable.q5_from_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T16:50:53.633394+00:00
-- url     : https://prove2.me/submissions/5ce38911-df87-43ab-98cd-ad9f4f7b57fb

import Definitions.hex_16.hex_57.Def_LaverTable_Period

set_option autoImplicit false

open LaverTable.FiniteTable

theorem solution (family : BinaryFamily) (m : Nat)
    (hm : PeriodAtLeast32 (family m)) : ∃ k, k ≤ m ∧ Q5At family k := by
  suffices h : ∀ n, PeriodAtLeast32 (family n) → ∃ k, k ≤ n ∧ Q5At family k from h m hm
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    classical
    by_cases earlier : ∃ k, k < n ∧ PeriodAtLeast32 (family k)
    · obtain ⟨k, hkn, hk⟩ := earlier
      obtain ⟨j, hjk, hj⟩ := ih k hkn hk
      exact ⟨j, Nat.le_trans hjk (Nat.le_of_lt hkn), hj⟩
    · exact ⟨n, Nat.le_refl n, hn, fun k hkn hk => earlier ⟨k, hkn, hk⟩⟩
