-- Prove2me | solution 1 for TorusFiniteDiffCore.fwdDiff_ipow_vanish
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:36:35.357801+00:00
-- url     : https://prove2.me/submissions/3e28c135-5772-4871-b9e8-a60fbdbe33ae

import Definitions.hex_0e.hex_5f.Def_TorusFiniteDiffCore_8YK9DC
import Theorems.hex_3c.hex_a9.Thm_TorusFiniteDiffCore_fwdDiff_linear
import Theorems.hex_60.hex_f6.Thm_TorusFiniteDiffCore_fwdDiff_succ_inner
import Theorems.hex_33.hex_0d.Thm_TorusFiniteDiffCore_fwdDiff_sumUpTo
import Theorems.hex_7d.hex_5f.Thm_TorusFiniteDiffCore_ipow_shift_sub
import Theorems.hex_90.hex_dc.Thm_TorusFiniteDiffCore_sumUpTo_zero

open TorusFiniteDiffCore

theorem solution (k d : Nat) (hdk : d < k) (x : Int) :
    fwdDiff k (fun t => ipow t d) x = 0 := by
  induction k generalizing d x with
  | zero => omega
  | succ k ih =>
    rw [fwdDiff_succ_inner]
    rcases ipow_shift_sub d with ⟨coeffs, hcoeffs⟩
    have hfun : (fun t => ipow (t + 1) d - ipow t d) =
        (fun t => sumUpTo d (fun j => coeffs j * ipow t j)) := funext hcoeffs
    rw [hfun, fwdDiff_sumUpTo]
    apply sumUpTo_zero
    intro j hj
    have hlin := (fwdDiff_linear k (fun t => ipow t j) (fun _ => 0) (coeffs j) x).2
    rw [hlin, ih j (by omega) x]
    exact Int.mul_zero (coeffs j)
