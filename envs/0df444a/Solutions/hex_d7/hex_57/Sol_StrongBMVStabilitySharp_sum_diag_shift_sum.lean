-- Prove2me | solution 1 for StrongBMVStabilitySharp.sum_diag_shift_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:46:38.499336+00:00
-- url     : https://prove2.me/submissions/34fa2e75-3438-4df9-be8f-369f149980f5

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA
import Theorems.hex_1b.hex_91.Thm_StrongBMVStabilitySharp_sumInt_congr
import Theorems.hex_f2.hex_b6.Thm_StrongBMVStabilitySharp_sumInt_const
import Theorems.hex_78.hex_c8.Thm_StrongBMVStabilitySharp_sumInt_reverse

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (d : Nat) (f : Nat → Int) :
    sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun _ => f (d - i)))
      = sumInt (d + 1) (fun s => ((s + 1 : Nat) : Int) * f s) := by
  have h1 : sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun _ => f (d - i)))
          = sumInt (d + 1) (fun i => ((d - i + 1 : Nat) : Int) * f (d - i)) := by
    apply sumInt_congr; intro i _
    exact sumInt_const (d - i + 1) (f (d - i))
  rw [h1]
  have hrev := sumInt_reverse (d + 1) (fun s => ((s + 1 : Nat) : Int) * f s)
  rw [← hrev]
  apply sumInt_congr; intro i hi
  have heq : d + 1 - 1 - i = d - i := by omega
  rw [heq]
