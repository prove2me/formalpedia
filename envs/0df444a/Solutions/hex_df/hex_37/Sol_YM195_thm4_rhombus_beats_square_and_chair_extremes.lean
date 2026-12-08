-- Prove2me | solution 1 for YM195.thm4_rhombus_beats_square_and_chair_extremes
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:35:57.409349+00:00
-- url     : https://prove2.me/submissions/cb58fe85-4eb8-4825-851b-357d892d331f

theorem solution :
    (22 * 2 < 5 * 9) ∧
    (5 * 3 < 13 * 2) ∧
    (12 * (32 * 3 - 88) = 32 * 3) ∧
    (15 * (60 - 52) = 2 * 60) ∧
    (48 + 72 = 120) ∧
    (48 + 192 - 32 = 208) ∧
    (48 + 440 - 32 = 456) :=
  ⟨Nat.lt_succ_self 44,
   Nat.lt_trans (Nat.lt_succ_self 15)
     (Nat.lt_trans (Nat.lt_succ_self 16)
       (Nat.lt_trans (Nat.lt_succ_self 17)
         (Nat.lt_trans (Nat.lt_succ_self 18)
           (Nat.lt_trans (Nat.lt_succ_self 19)
             (Nat.lt_trans (Nat.lt_succ_self 20)
               (Nat.lt_trans (Nat.lt_succ_self 21)
                 (Nat.lt_trans (Nat.lt_succ_self 22)
                   (Nat.lt_trans (Nat.lt_succ_self 23)
                     (Nat.lt_trans (Nat.lt_succ_self 24) (Nat.lt_succ_self 25)))))))))),
   rfl, rfl, rfl, rfl, rfl⟩
