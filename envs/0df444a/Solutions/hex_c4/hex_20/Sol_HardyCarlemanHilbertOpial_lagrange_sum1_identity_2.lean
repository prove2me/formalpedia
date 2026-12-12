-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.lagrange_sum1_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:35:33.384184+00:00
-- url     : https://prove2.me/submissions/d4860da8-e561-44f1-948f-0b1c6823363f

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H
import Theorems.hex_42.hex_1e.Thm_HardyCarlemanHilbertOpial_lagrange_inner

open HardyCarlemanHilbertOpial

theorem solution (g : Nat → Int) :
    ∀ N : Nat,
      (N : Int) * sum1 (fun k => g k ^ 2) N - (sum1 g N) ^ 2
        = sumPairs (fun i j => (g i - g j) ^ 2) N
  | 0 => by simp [sum1, sumPairs]
  | n + 1 => by
    have ih := solution g n
    simp only [sum1, sumPairs]
    rw [lagrange_inner g (g (n + 1)) n]
    have hcast : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := by omega
    rw [hcast]; grind
