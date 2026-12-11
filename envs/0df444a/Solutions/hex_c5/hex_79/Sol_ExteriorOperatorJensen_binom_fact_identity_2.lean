-- Prove2me | solution 2 for ExteriorOperatorJensen.binom_fact_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:09:15.210518+00:00
-- url     : https://prove2.me/submissions/0f3c365a-c187-4796-8684-2993205eed8d

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution : ∀ (d r : Nat), r ≤ d →
    choose d r * fact r * fact (d - r) = fact d
  | 0, 0, _ => rfl
  | 0, r + 1, h => by omega
  | d + 1, 0, _ => by
      simp [choose, fact]
  | d + 1, r + 1, h => by
      if hle : r + 1 ≤ d then
        have ih1 := solution d r (by omega)
        have ih2 := solution d (r + 1) hle
        have hsub : d + 1 - (r + 1) = d - r := by omega
        have hsub2 : d - r = (d - (r + 1)) + 1 := by omega
        rw [hsub]
        change (choose d r + choose d (r + 1)) * ((r + 1) * fact r) * fact (d - r)
          = (d + 1) * fact d
        rw [Nat.add_mul, Nat.add_mul]
        have a1 : choose d r * ((r + 1) * fact r) * fact (d - r) = (r + 1) * fact d := by
          rw [← ih1]
          have hstep : choose d r * ((r + 1) * fact r) = (r + 1) * (choose d r * fact r) := by
            rw [Nat.mul_left_comm]
          rw [hstep, Nat.mul_assoc]
        have a2 : choose d (r + 1) * ((r + 1) * fact r) * fact (d - r) = (d - r) * fact d := by
          have hf : fact (d - r) = (d - r) * fact (d - (r + 1)) := by
            rw [hsub2]; rfl
          have hr : (r + 1) * fact r = fact (r + 1) := rfl
          rw [hf, hr, ← ih2]
          rw [Nat.mul_left_comm (choose d (r + 1) * fact (r + 1)) (d - r) (fact (d - (r + 1)))]
        rw [a1, a2, ← Nat.add_mul]
        have hsum : r + 1 + (d - r) = d + 1 := by omega
        rw [hsum]
      else
        have heq : r = d := by omega
        rw [heq]
        have hsub : d + 1 - (d + 1) = 0 := by omega
        rw [hsub]
        have hzero : ∀ m, choose m (m + 1) = 0 := by
          intro m
          induction m with
          | zero => rfl
          | succ k ih =>
            change choose k (k + 1) + choose k (k + 2) = 0
            have h0 : ∀ a b, a < b → choose a b = 0 := by
              intro a
              induction a with
              | zero =>
                intro b hb
                cases b with
                | zero => omega
                | succ _ => rfl
              | succ a' iha =>
                intro b hb
                cases b with
                | zero => omega
                | succ b' =>
                  change choose a' b' + choose a' (b' + 1) = 0
                  rw [iha b' (by omega), iha (b' + 1) (by omega)]
            rw [ih, h0 k (k + 2) (by omega)]
        have hdiag : ∀ m, choose m m = 1 := by
          intro m
          induction m with
          | zero => rfl
          | succ m' ihm =>
            change choose m' m' + choose m' (m' + 1) = 1
            rw [ihm, hzero m']
        change (choose d d + choose d (d + 1)) * fact (d + 1) * 1 = fact (d + 1)
        rw [hdiag d, hzero d]
        omega
