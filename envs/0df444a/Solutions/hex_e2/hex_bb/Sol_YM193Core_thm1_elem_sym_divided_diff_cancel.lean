-- Prove2me | solution 1 for YM193Core.thm1_elem_sym_divided_diff_cancel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:51:50.317246+00:00
-- url     : https://prove2.me/submissions/90c203f8-e6dc-48a4-9a84-d6039f2c0e34

import Theorems.hex_1e.hex_9a.Thm_YM193Core_add_assoc_c
import Theorems.hex_7a.hex_68.Thm_YM193Core_add_comm_c
import Theorems.hex_c5.hex_0a.Thm_YM193Core_add_swap23
import Theorems.hex_4e.hex_f6.Thm_YM193Core_left_distrib_c
import Theorems.hex_a2.hex_79.Thm_YM193Core_mul_assoc_c
import Theorems.hex_70.hex_15.Thm_YM193Core_mul_comm_c
import Theorems.hex_44.hex_f6.Thm_YM193Core_right_distrib_c

open YM193Core

theorem solution (ub d uc Z1 Z2 Z3 : Nat) :
    let ua := ub + d
    let da := Z1 + (ub + uc) * Z2 + (ub * uc) * Z3
    let db := Z1 + (ua + uc) * Z2 + (ua * uc) * Z3
    (db = da + d * (Z2 + uc * Z3))
    ∧ (ua * da = ub * db + d * (Z1 + uc * Z2)) := by
  intro ua da db
  have h1 : db = da + d * (Z2 + uc * Z3) :=
    have s_sum : (ub + d) + uc = (ub + uc) + d :=
      calc (ub + d) + uc
        _ = ub + (d + uc) := add_assoc_c ub d uc
        _ = ub + (uc + d) := congrArg (ub + ·) (add_comm_c d uc)
        _ = (ub + uc) + d := (add_assoc_c ub uc d).symm
    have s_z2 : ((ub + d) + uc) * Z2 = (ub + uc) * Z2 + d * Z2 :=
      Eq.trans (congrArg (· * Z2) s_sum) (right_distrib_c (ub + uc) d Z2)
    have s_z3 : ((ub + d) * uc) * Z3 = (ub * uc) * Z3 + d * (uc * Z3) :=
      calc ((ub + d) * uc) * Z3
        _ = (ub * uc + d * uc) * Z3 := congrArg (· * Z3) (right_distrib_c ub d uc)
        _ = (ub * uc) * Z3 + (d * uc) * Z3 := right_distrib_c (ub * uc) (d * uc) Z3
        _ = (ub * uc) * Z3 + d * (uc * Z3) := congrArg ((ub * uc) * Z3 + ·) (mul_assoc_c d uc Z3)
    calc (Z1 + ((ub + d) + uc) * Z2) + ((ub + d) * uc) * Z3
      _ = (Z1 + ((ub + uc) * Z2 + d * Z2)) + ((ub * uc) * Z3 + d * (uc * Z3)) :=
          Eq.trans (congrArg (fun x => (Z1 + x) + ((ub + d) * uc) * Z3) s_z2)
                   (congrArg ((Z1 + ((ub + uc) * Z2 + d * Z2)) + ·) s_z3)
      _ = ((Z1 + (ub + uc) * Z2) + d * Z2) + ((ub * uc) * Z3 + d * (uc * Z3)) :=
          congrArg (· + ((ub * uc) * Z3 + d * (uc * Z3))) (add_assoc_c Z1 ((ub + uc) * Z2) (d * Z2)).symm
      _ = ((Z1 + (ub + uc) * Z2) + (ub * uc) * Z3) + (d * Z2 + d * (uc * Z3)) :=
          add_swap23 (Z1 + (ub + uc) * Z2) (d * Z2) ((ub * uc) * Z3) (d * (uc * Z3))
      _ = da + d * (Z2 + uc * Z3) :=
          congrArg (da + ·) (left_distrib_c d Z2 (uc * Z3)).symm
  have h2 : ua * da = ub * db + d * (Z1 + uc * Z2) :=
    have h_z1 : ua * Z1 = ub * Z1 + d * Z1 := right_distrib_c ub d Z1
    have h_z2_lhs : ua * ((ub + uc) * Z2) = (ub * (ua + uc)) * Z2 + d * (uc * Z2) :=
      have inner : (ub + d) * (ub + uc) = ub * ((ub + d) + uc) + d * uc :=
        calc (ub + d) * (ub + uc)
          _ = (ub + d) * ub + (ub + d) * uc := left_distrib_c (ub + d) ub uc
          _ = ub * (ub + d) + (ub * uc + d * uc) :=
              Eq.trans (congrArg (· + (ub + d) * uc) (mul_comm_c (ub + d) ub))
                       (congrArg (ub * (ub + d) + ·) (right_distrib_c ub d uc))
          _ = (ub * (ub + d) + ub * uc) + d * uc := (add_assoc_c (ub * (ub + d)) (ub * uc) (d * uc)).symm
          _ = ub * ((ub + d) + uc) + d * uc := congrArg (· + d * uc) (left_distrib_c ub (ub + d) uc).symm
      calc ua * ((ub + uc) * Z2)
        _ = (ua * (ub + uc)) * Z2 := (mul_assoc_c ua (ub + uc) Z2).symm
        _ = (ub * (ua + uc) + d * uc) * Z2 := congrArg (· * Z2) inner
        _ = (ub * (ua + uc)) * Z2 + (d * uc) * Z2 := right_distrib_c (ub * (ua + uc)) (d * uc) Z2
        _ = (ub * (ua + uc)) * Z2 + d * (uc * Z2) := congrArg ((ub * (ua + uc)) * Z2 + ·) (mul_assoc_c d uc Z2)
    have h_z3 : ua * ((ub * uc) * Z3) = ub * ((ua * uc) * Z3) :=
      calc ua * ((ub * uc) * Z3)
        _ = (ua * (ub * uc)) * Z3 := (mul_assoc_c ua (ub * uc) Z3).symm
        _ = ((ua * ub) * uc) * Z3 := congrArg (· * Z3) (mul_assoc_c ua ub uc).symm
        _ = ((ub * ua) * uc) * Z3 := congrArg (fun x => (x * uc) * Z3) (mul_comm_c ua ub)
        _ = (ub * (ua * uc)) * Z3 := congrArg (· * Z3) (mul_assoc_c ub ua uc)
        _ = ub * ((ua * uc) * Z3) := mul_assoc_c ub (ua * uc) Z3
    have h_ub_db : ub * db = (ub * Z1 + (ub * (ua + uc)) * Z2) + ub * ((ua * uc) * Z3) :=
      calc ub * ((Z1 + (ua + uc) * Z2) + (ua * uc) * Z3)
        _ = ub * (Z1 + (ua + uc) * Z2) + ub * ((ua * uc) * Z3) := left_distrib_c ub (Z1 + (ua + uc) * Z2) ((ua * uc) * Z3)
        _ = (ub * Z1 + ub * ((ua + uc) * Z2)) + ub * ((ua * uc) * Z3) :=
            congrArg (· + ub * ((ua * uc) * Z3)) (left_distrib_c ub Z1 ((ua + uc) * Z2))
        _ = (ub * Z1 + (ub * (ua + uc)) * Z2) + ub * ((ua * uc) * Z3) :=
            congrArg (fun x => (ub * Z1 + x) + ub * ((ua * uc) * Z3)) (mul_assoc_c ub (ua + uc) Z2).symm
    calc ua * ((Z1 + (ub + uc) * Z2) + (ub * uc) * Z3)
      _ = ua * (Z1 + (ub + uc) * Z2) + ua * ((ub * uc) * Z3) := left_distrib_c ua (Z1 + (ub + uc) * Z2) ((ub * uc) * Z3)
      _ = (ua * Z1 + ua * ((ub + uc) * Z2)) + ua * ((ub * uc) * Z3) :=
          congrArg (· + ua * ((ub * uc) * Z3)) (left_distrib_c ua Z1 ((ub + uc) * Z2))
      _ = ((ub * Z1 + d * Z1) + ((ub * (ua + uc)) * Z2 + d * (uc * Z2))) + ub * ((ua * uc) * Z3) :=
          Eq.trans (congrArg (fun x => (x + ua * ((ub + uc) * Z2)) + ua * ((ub * uc) * Z3)) h_z1)
                   (Eq.trans (congrArg (fun x => ((ub * Z1 + d * Z1) + x) + ua * ((ub * uc) * Z3)) h_z2_lhs)
                             (congrArg (((ub * Z1 + d * Z1) + ((ub * (ua + uc)) * Z2 + d * (uc * Z2))) + ·) h_z3))
      _ = (((ub * Z1 + (ub * (ua + uc)) * Z2) + (d * Z1 + d * (uc * Z2))) + ub * ((ua * uc) * Z3)) :=
          congrArg (· + ub * ((ua * uc) * Z3))
                   (add_swap23 (ub * Z1) (d * Z1) ((ub * (ua + uc)) * Z2) (d * (uc * Z2)))
      _ = ((ub * Z1 + (ub * (ua + uc)) * Z2) + ((d * Z1 + d * (uc * Z2)) + ub * ((ua * uc) * Z3))) :=
          add_assoc_c (ub * Z1 + (ub * (ua + uc)) * Z2) (d * Z1 + d * (uc * Z2)) (ub * ((ua * uc) * Z3))
      _ = ((ub * Z1 + (ub * (ua + uc)) * Z2) + (ub * ((ua * uc) * Z3) + (d * Z1 + d * (uc * Z2)))) :=
          congrArg ((ub * Z1 + (ub * (ua + uc)) * Z2) + ·)
                   (add_comm_c (d * Z1 + d * (uc * Z2)) (ub * ((ua * uc) * Z3)))
      _ = (((ub * Z1 + (ub * (ua + uc)) * Z2) + ub * ((ua * uc) * Z3)) + (d * Z1 + d * (uc * Z2))) :=
          (add_assoc_c (ub * Z1 + (ub * (ua + uc)) * Z2) (ub * ((ua * uc) * Z3)) (d * Z1 + d * (uc * Z2))).symm
      _ = ub * db + d * (Z1 + uc * Z2) :=
          Eq.trans (congrArg (· + (d * Z1 + d * (uc * Z2))) h_ub_db.symm)
                   (congrArg (ub * db + ·) (left_distrib_c d Z1 (uc * Z2)).symm)
  exact ⟨h1, h2⟩
