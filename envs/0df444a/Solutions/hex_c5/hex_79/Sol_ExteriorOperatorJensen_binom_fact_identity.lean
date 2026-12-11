-- Prove2me | solution 1 for ExteriorOperatorJensen.binom_fact_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:08:47.665033+00:00
-- url     : https://prove2.me/submissions/4042de57-c2cf-4b5c-ac9a-064813f12c16

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen
theorem solution : ∀ (d r : Nat), r ≤ d →
    choose d r * fact r * fact (d - r) = fact d := by
  intro d
  induction d with
  | zero => intro r hr; cases r <;> simp_all [choose, fact]
  | succ n ih =>
    intro r hr
    cases r with
    | zero => simp [choose, fact]
    | succ r =>
      rcases Nat.lt_or_ge r n with h | h
      · obtain ⟨k, rfl⟩ : ∃ k, n = r + 1 + k := ⟨n - (r + 1), by omega⟩
        have h1 := ih r (by omega)
        have h2 := ih (r + 1) (by omega)
        have e1 : r + 1 + k - r = k + 1 := by omega
        have e2 : r + 1 + k - (r + 1) = k := by omega
        have e3 : r + 1 + k + 1 - (r + 1) = k + 1 := by omega
        rw [e1] at h1; rw [e2] at h2
        rw [e3]
        simp only [choose, fact] at h1 h2 ⊢
        have h1' := congrArg (· * (r + 1)) h1
        have h2' := congrArg (· * (k + 1)) h2
        grind
      · have hr' : r = n := by omega
        subst hr'
        have e3 : r + 1 - (r + 1) = 0 := by omega
        have e4 : r - r = 0 := by omega
        have h1 := ih r (by omega)
        rw [e4] at h1
        simp only [e3, choose, fact] at h1 ⊢
        have c0 : ∀ m, choose m (m + 1) = 0 := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => simp only [choose, ihm, Nat.zero_add]; exact (show choose m (m + 1 + 1) = 0 from by
              have : ∀ m j, m < j → choose m j = 0 := by
                intro m; induction m with
                | zero => intro j hj; cases j; omega; rfl
                | succ m ih2 => intro j hj; cases j with
                  | zero => omega
                  | succ j => simp only [choose]; rw [ih2 j (by omega), ih2 (j+1) (by omega)]
              exact this _ _ (by omega))
        rw [c0]
        grind
