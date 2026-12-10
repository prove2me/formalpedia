-- Prove2me | solution 2 for YM192Core.thm5_b12_and_b23_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:43:56.254496+00:00
-- url     : https://prove2.me/submissions/5834c0cc-ca18-4a37-b26f-35326b56ff17

import Theorems.hex_94.hex_ae.Thm_YM192Core_add_assoc_c
import Theorems.hex_a5.hex_49.Thm_YM192Core_add_comm_c
import Theorems.hex_f5.hex_e5.Thm_YM192Core_left_distrib_c
import Theorems.hex_ab.hex_57.Thm_YM192Core_mul_assoc_c
import Theorems.hex_b5.hex_bb.Thm_YM192Core_mul_comm_c
import Theorems.hex_cc.hex_47.Thm_YM192Core_one_mul_c
import Theorems.hex_51.hex_8c.Thm_YM192Core_right_distrib_c

open YM192Core

theorem solution (N : Nat) :
    (2 * (2 * (N * N)) = 4 * (N * N))
    ∧ ((N + 2) * (N * (N + 2)) + (N * N + 3 * N + 3) = (N + 1) * ((N + 1) * (N + 3))) :=
  let Q := N * N
  let C := N * Q
  have h1 : 2 * (2 * Q) = 4 * Q := (mul_assoc_c 2 2 Q).symm
  have hN2 : N * (N + 2) = Q + 2 * N :=
    Eq.trans (left_distrib_c N N 2) (congrArg (Q + ·) (mul_comm_c N 2))
  have hN_2N : N * (2 * N) = 2 * Q :=
    calc N * (2 * N)
      _ = (N * 2) * N := (mul_assoc_c N 2 N).symm
      _ = (2 * N) * N := congrArg (· * N) (mul_comm_c N 2)
      _ = 2 * Q := mul_assoc_c 2 N N
  have hL : (N + 2) * (N * (N + 2)) = (C + 4 * Q) + 4 * N :=
    calc (N + 2) * (N * (N + 2))
      _ = (N + 2) * (Q + 2 * N) := congrArg ((N + 2) * ·) hN2
      _ = N * (Q + 2 * N) + 2 * (Q + 2 * N) := right_distrib_c N 2 (Q + 2 * N)
      _ = (C + N * (2 * N)) + (2 * Q + 2 * (2 * N)) :=
          Eq.trans (congrArg (· + 2 * (Q + 2 * N)) (left_distrib_c N Q (2 * N)))
                   (congrArg ((C + N * (2 * N)) + ·) (left_distrib_c 2 Q (2 * N)))
      _ = (C + 2 * Q) + (2 * Q + 4 * N) :=
          Eq.trans (congrArg (fun x => (C + x) + (2 * Q + 2 * (2 * N))) hN_2N)
                   (congrArg (fun x => (C + 2 * Q) + (2 * Q + x)) (mul_assoc_c 2 2 N).symm)
      _ = ((C + 2 * Q) + 2 * Q) + 4 * N := (add_assoc_c (C + 2 * Q) (2 * Q) (4 * N)).symm
      _ = (C + (2 * Q + 2 * Q)) + 4 * N := congrArg (· + 4 * N) (add_assoc_c C (2 * Q) (2 * Q))
      _ = (C + 4 * Q) + 4 * N := congrArg (fun x => (C + x) + 4 * N) (right_distrib_c 2 2 Q).symm
  have h4Q1 : 4 * Q + Q = 5 * Q :=
    calc 4 * Q + Q
      _ = 4 * Q + 1 * Q := congrArg (4 * Q + ·) (one_mul_c Q).symm
      _ = 5 * Q := (right_distrib_c 4 1 Q).symm
  have hN13 : (N + 1) * (N + 3) = (Q + 4 * N) + 3 :=
    calc (N + 1) * (N + 3)
      _ = N * (N + 3) + 1 * (N + 3) := right_distrib_c N 1 (N + 3)
      _ = (Q + N * 3) + (N + 3) :=
          Eq.trans (congrArg (· + 1 * (N + 3)) (left_distrib_c N N 3))
                   (congrArg ((Q + N * 3) + ·) (one_mul_c (N + 3)))
      _ = (Q + 3 * N) + (N + 3) := congrArg (fun x => (Q + x) + (N + 3)) (mul_comm_c N 3)
      _ = ((Q + 3 * N) + N) + 3 := (add_assoc_c (Q + 3 * N) N 3).symm
      _ = (Q + (3 * N + N)) + 3 := congrArg (· + 3) (add_assoc_c Q (3 * N) N)
      _ = (Q + (3 * N + 1 * N)) + 3 := congrArg (fun x => (Q + (3 * N + x)) + 3) (one_mul_c N).symm
      _ = (Q + 4 * N) + 3 := congrArg (fun x => (Q + x) + 3) (right_distrib_c 3 1 N).symm
  have hN_4N : N * (4 * N) = 4 * Q :=
    calc N * (4 * N)
      _ = (N * 4) * N := (mul_assoc_c N 4 N).symm
      _ = (4 * N) * N := congrArg (· * N) (mul_comm_c N 4)
      _ = 4 * Q := mul_assoc_c 4 N N
  have hR : (N + 1) * ((N + 1) * (N + 3)) = ((C + 5 * Q) + 7 * N) + 3 :=
    calc (N + 1) * ((N + 1) * (N + 3))
      _ = (N + 1) * ((Q + 4 * N) + 3) := congrArg ((N + 1) * ·) hN13
      _ = N * ((Q + 4 * N) + 3) + 1 * ((Q + 4 * N) + 3) := right_distrib_c N 1 ((Q + 4 * N) + 3)
      _ = ((C + N * (4 * N)) + N * 3) + ((Q + 4 * N) + 3) :=
          Eq.trans (congrArg (· + 1 * ((Q + 4 * N) + 3))
                    (Eq.trans (left_distrib_c N (Q + 4 * N) 3) (congrArg (· + N * 3) (left_distrib_c N Q (4 * N)))))
                   (congrArg (((C + N * (4 * N)) + N * 3) + ·) (one_mul_c _))
      _ = ((C + 4 * Q) + 3 * N) + ((Q + 4 * N) + 3) :=
          Eq.trans (congrArg (fun x => ((C + x) + N * 3) + ((Q + 4 * N) + 3)) hN_4N)
                   (congrArg (fun x => ((C + 4 * Q) + x) + ((Q + 4 * N) + 3)) (mul_comm_c N 3))
      _ = ((((C + 4 * Q) + 3 * N) + Q) + 4 * N) + 3 :=
          Eq.trans (add_assoc_c ((C + 4 * Q) + 3 * N) (Q + 4 * N) 3).symm
                   (congrArg (· + 3) (add_assoc_c ((C + 4 * Q) + 3 * N) Q (4 * N)).symm)
      _ = (((C + 4 * Q) + (Q + 3 * N)) + 4 * N) + 3 :=
          congrArg (fun x => (x + 4 * N) + 3)
                   (Eq.trans (add_assoc_c (C + 4 * Q) (3 * N) Q) (congrArg ((C + 4 * Q) + ·) (add_comm_c (3 * N) Q)))
      _ = ((((C + 4 * Q) + Q) + 3 * N) + 4 * N) + 3 :=
          congrArg (fun x => (x + 4 * N) + 3) (add_assoc_c (C + 4 * Q) Q (3 * N)).symm
      _ = ((C + 5 * Q) + (3 * N + 4 * N)) + 3 :=
          Eq.trans (congrArg (· + 3) (add_assoc_c ((C + 4 * Q) + Q) (3 * N) (4 * N)))
                   (congrArg (fun x => (x + (3 * N + 4 * N)) + 3)
                             (Eq.trans (add_assoc_c C (4 * Q) Q) (congrArg (C + ·) h4Q1)))
      _ = ((C + 5 * Q) + 7 * N) + 3 :=
          congrArg (fun x => ((C + 5 * Q) + x) + 3) (right_distrib_c 3 4 N).symm
  have h2 : (N + 2) * (N * (N + 2)) + (Q + 3 * N + 3) = (N + 1) * ((N + 1) * (N + 3)) :=
    calc (N + 2) * (N * (N + 2)) + ((Q + 3 * N) + 3)
      _ = ((C + 4 * Q) + 4 * N) + ((Q + 3 * N) + 3) := congrArg (· + ((Q + 3 * N) + 3)) hL
      _ = ((((C + 4 * Q) + 4 * N) + Q) + 3 * N) + 3 :=
          Eq.trans (add_assoc_c ((C + 4 * Q) + 4 * N) (Q + 3 * N) 3).symm
                   (congrArg (· + 3) (add_assoc_c ((C + 4 * Q) + 4 * N) Q (3 * N)).symm)
      _ = (((C + 4 * Q) + (Q + 4 * N)) + 3 * N) + 3 :=
          congrArg (fun x => (x + 3 * N) + 3)
                   (Eq.trans (add_assoc_c (C + 4 * Q) (4 * N) Q) (congrArg ((C + 4 * Q) + ·) (add_comm_c (4 * N) Q)))
      _ = ((((C + 4 * Q) + Q) + 4 * N) + 3 * N) + 3 :=
          congrArg (fun x => (x + 3 * N) + 3) (add_assoc_c (C + 4 * Q) Q (4 * N)).symm
      _ = ((C + 5 * Q) + (4 * N + 3 * N)) + 3 :=
          Eq.trans (congrArg (· + 3) (add_assoc_c ((C + 4 * Q) + Q) (4 * N) (3 * N)))
                   (congrArg (fun x => (x + (4 * N + 3 * N)) + 3)
                             (Eq.trans (add_assoc_c C (4 * Q) Q) (congrArg (C + ·) h4Q1)))
      _ = ((C + 5 * Q) + 7 * N) + 3 :=
          congrArg (fun x => ((C + 5 * Q) + x) + 3) (right_distrib_c 4 3 N).symm
      _ = (N + 1) * ((N + 1) * (N + 3)) := hR.symm
  ⟨h1, h2⟩
