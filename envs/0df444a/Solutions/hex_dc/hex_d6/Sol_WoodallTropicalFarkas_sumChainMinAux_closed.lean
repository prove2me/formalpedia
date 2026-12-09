-- Prove2me | solution 1 for WoodallTropicalFarkas.sumChainMinAux_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:54:16.976179+00:00
-- url     : https://prove2.me/submissions/dcfee505-32a3-4551-8e9b-96c36450f8c4

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution (tau : Int) (n : Nat) :
    2 * sumChainMinAux tau n = (n : Int) * ((n : Int) + 1 - 2 * tau) := by
  induction n with
  | zero => simp [sumChainMinAux]
  | succ k ih =>
    simp only [sumChainMinAux, Int.mul_add]
    rw [ih]
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hk]
    have h1 : (k : Int) * ((k : Int) + 1 - 2 * tau) =
              (k : Int) * (k : Int) + (k : Int) - 2 * (k : Int) * tau := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_one]
      have hmul : (k : Int) * (2 * tau) = 2 * (k : Int) * tau := by
        rw [← Int.mul_assoc, Int.mul_comm (k : Int) 2, Int.mul_assoc]
      omega
    have h2 : ((k : Int) + 1) * (((k : Int) + 1) + 1 - 2 * tau) =
              (k : Int) * (k : Int) + 3 * (k : Int) + 2 - 2 * (k : Int) * tau - 2 * tau := by
      rw [Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_one]
      have hmul : (k : Int) * (2 * tau) = 2 * (k : Int) * tau := by
        rw [← Int.mul_assoc, Int.mul_comm (k : Int) 2, Int.mul_assoc]
      omega
    omega
