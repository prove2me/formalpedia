-- Prove2me | solution 1 for Airr_9NSB7N.stein_weingarten_quadratic_closure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:06:41.12178+00:00
-- url     : https://prove2.me/submissions/bc209c43-5d38-4039-b0fe-15f6208ceb8e

import Theorems.hex_69.hex_d4.Thm_Airr_9NSB7N_my_mul_assoc

open Airr_9NSB7N

theorem solution
    (A_q G_2 b_q u M S : Nat)
    (hquad : A_q * (u * u) <= G_2 + b_q * u)
    (hcert : M * M * G_2 + M * b_q * S < A_q * (S * S)) :
    M * u < S := by
  cases Nat.lt_or_ge (M * u) S with
  | inl hlt => exact hlt
  | inr hge =>
    let x := M * u
    have hrearr : x * x = M * M * (u * u) := by
      have e1 : (M * u) * (M * u) = M * (u * (M * u)) := my_mul_assoc M u (M * u)
      have e2 : u * (M * u) = (u * M) * u := Eq.symm (my_mul_assoc u M u)
      have e3 : (u * M) * u = (M * u) * u := congrArg (fun z => z * u) (Nat.mul_comm u M)
      have e4 : (M * u) * u = M * (u * u) := my_mul_assoc M u u
      have e5 : M * (M * (u * u)) = (M * M) * (u * u) := Eq.symm (my_mul_assoc M M (u * u))
      exact Eq.trans e1 (Eq.trans (congrArg (fun z => M * z) (Eq.trans e2 (Eq.trans e3 e4))) e5)
    have h2 : A_q * (M * M * (u * u)) = M * M * (A_q * (u * u)) := by
      have e1 : A_q * (M * M * (u * u)) = (A_q * (M * M)) * (u * u) := Eq.symm (my_mul_assoc A_q (M * M) (u * u))
      have e2 : A_q * (M * M) = (M * M) * A_q := Nat.mul_comm A_q (M * M)
      have e3 : ((M * M) * A_q) * (u * u) = (M * M) * (A_q * (u * u)) := my_mul_assoc (M * M) A_q (u * u)
      exact Eq.trans e1 (Eq.trans (congrArg (fun z => z * (u * u)) e2) e3)
    have h3 : M * M * (A_q * (u * u)) <= M * M * (G_2 + b_q * u) :=
      Nat.mul_le_mul_left (M * M) hquad
    have h4 : M * M * (G_2 + b_q * u) = M * M * G_2 + M * M * (b_q * u) :=
      Nat.mul_add (M * M) G_2 (b_q * u)
    have h5 : M * M * (b_q * u) = M * b_q * x := by
      have e1 : M * M * (b_q * u) = M * (M * (b_q * u)) := my_mul_assoc M M (b_q * u)
      have e2 : M * (b_q * u) = (M * b_q) * u := Eq.symm (my_mul_assoc M b_q u)
      have e3 : M * ((M * b_q) * u) = (M * (M * b_q)) * u := Eq.symm (my_mul_assoc M (M * b_q) u)
      have e4 : M * (M * b_q) = (M * b_q) * M := Nat.mul_comm M (M * b_q)
      have e5 : ((M * b_q) * M) * u = (M * b_q) * (M * u) := my_mul_assoc (M * b_q) M u
      exact Eq.trans e1 (Eq.trans (congrArg (fun z => M * z) e2) (Eq.trans e3 (Eq.trans (congrArg (fun z => z * u) e4) e5)))
    have hx_le : A_q * (x * x) <= M * M * G_2 + M * b_q * x := by
      have eqL : A_q * (x * x) = M * M * (A_q * (u * u)) :=
        Eq.trans (congrArg (fun z => A_q * z) hrearr) h2
      have eqR : M * M * (G_2 + b_q * u) = M * M * G_2 + M * b_q * x :=
        Eq.trans h4 (congrArg (fun z => M * M * G_2 + z) h5)
      have h3a : A_q * (x * x) <= M * M * (G_2 + b_q * u) :=
        Eq.subst (motive := fun z => z <= M * M * (G_2 + b_q * u)) (Eq.symm eqL) h3
      exact Eq.subst (motive := fun z => A_q * (x * x) <= z) eqR h3a
    have hS1 : S * (A_q * (x * x)) <= S * (M * M * G_2 + M * b_q * x) :=
      Nat.mul_le_mul_left S hx_le
    have hS2 : S * (M * M * G_2 + M * b_q * x) = S * (M * M * G_2) + S * (M * b_q * x) :=
      Nat.mul_add S (M * M * G_2) (M * b_q * x)
    have hS3 : S * (M * M * G_2) <= x * (M * M * G_2) := Nat.mul_le_mul_right (M * M * G_2) hge
    have hS4 : S * (M * b_q * x) = x * (M * b_q * S) := by
      have a1 : S * (M * b_q * x) = (S * (M * b_q)) * x := Eq.symm (my_mul_assoc S (M * b_q) x)
      have a2 : S * (M * b_q) = (M * b_q) * S := Nat.mul_comm S (M * b_q)
      have a3 : ((M * b_q) * S) * x = x * ((M * b_q) * S) := Nat.mul_comm ((M * b_q) * S) x
      exact Eq.trans a1 (Eq.trans (congrArg (fun z => z * x) a2) a3)
    have hS5 : S * (A_q * (x * x)) <= x * (M * M * G_2 + M * b_q * S) := by
      have t0 : S * (M * M * G_2) + S * (M * b_q * x) <= x * (M * M * G_2) + S * (M * b_q * x) :=
        Nat.add_le_add_right hS3 (S * (M * b_q * x))
      have t1 : S * (M * M * G_2) + S * (M * b_q * x) <= x * (M * M * G_2) + x * (M * b_q * S) :=
        Eq.subst (motive := fun z => S * (M * M * G_2) + S * (M * b_q * x) <= x * (M * M * G_2) + z) hS4 t0
      have t2 : x * (M * M * G_2) + x * (M * b_q * S) = x * (M * M * G_2 + M * b_q * S) :=
        Eq.symm (Nat.mul_add x (M * M * G_2) (M * b_q * S))
      have t1' : S * (M * M * G_2 + M * b_q * x) <= x * (M * M * G_2 + M * b_q * S) :=
        Eq.subst (motive := fun z => z <= x * (M * M * G_2 + M * b_q * S)) (Eq.symm hS2)
          (Eq.subst (motive := fun z => S * (M * M * G_2) + S * (M * b_q * x) <= z) t2 t1)
      exact Nat.le_trans hS1 t1'
    have hpos_AS : 0 < A_q * (S * S) := Nat.lt_of_le_of_lt (Nat.zero_le _) hcert
    have hS_pos : 0 < S := by
      cases S with
      | zero =>
        have hz : A_q * (0 * 0) = 0 := Nat.mul_zero A_q
        exact False.elim (Nat.not_lt_zero 0 (Eq.subst (motive := fun z => 0 < z) hz hpos_AS))
      | succ s => exact Nat.succ_pos s
    have hx_pos : 0 < x := Nat.lt_of_lt_of_le hS_pos hge
    have hstrict : x * (M * M * G_2 + M * b_q * S) < x * (A_q * (S * S)) :=
      Nat.mul_lt_mul_of_pos_left hcert hx_pos
    have hchain : S * (A_q * (x * x)) < x * (A_q * (S * S)) := Nat.lt_of_le_of_lt hS5 hstrict
    have hrev : x * (A_q * (S * S)) <= S * (A_q * (x * x)) := by
      have r1 : x * (A_q * (S * S)) = (A_q * (S * x)) * S := by
        have e1 : x * (A_q * (S * S)) = (x * A_q) * (S * S) := Eq.symm (my_mul_assoc x A_q (S * S))
        have e2 : x * A_q = A_q * x := Nat.mul_comm x A_q
        have e3 : (A_q * x) * (S * S) = ((A_q * x) * S) * S := Eq.symm (my_mul_assoc (A_q * x) S S)
        have e4 : (A_q * x) * S = A_q * (x * S) := my_mul_assoc A_q x S
        have e5 : x * S = S * x := Nat.mul_comm x S
        exact Eq.trans e1 (Eq.trans (congrArg (fun z => z * (S * S)) e2)
          (Eq.trans e3 (congrArg (fun z => z * S) (Eq.trans e4 (congrArg (fun z => A_q * z) e5)))))
      have r2 : S * (A_q * (x * x)) = (A_q * (S * x)) * x := by
        have e1 : S * (A_q * (x * x)) = (S * A_q) * (x * x) := Eq.symm (my_mul_assoc S A_q (x * x))
        have e2 : S * A_q = A_q * S := Nat.mul_comm S A_q
        have e3 : (A_q * S) * (x * x) = ((A_q * S) * x) * x := Eq.symm (my_mul_assoc (A_q * S) x x)
        have e4 : (A_q * S) * x = A_q * (S * x) := my_mul_assoc A_q S x
        exact Eq.trans e1 (Eq.trans (congrArg (fun z => z * (x * x)) e2)
          (Eq.trans e3 (congrArg (fun z => z * x) e4)))
      have hle_mul : (A_q * (S * x)) * S <= (A_q * (S * x)) * x :=
        Nat.mul_le_mul_left (A_q * (S * x)) hge
      have hle1 : x * (A_q * (S * S)) <= (A_q * (S * x)) * x :=
        Eq.subst (motive := fun z => z <= (A_q * (S * x)) * x) (Eq.symm r1) hle_mul
      exact Eq.subst (motive := fun z => x * (A_q * (S * S)) <= z) (Eq.symm r2) hle1
    exact False.elim (Nat.not_le_of_gt hchain hrev)
