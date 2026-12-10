-- Prove2me | solution 1 for ZNReflectionPositivity.sumFin_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:24:13.582204+00:00
-- url     : https://prove2.me/submissions/f336e0f1-bf9c-4365-974c-dade55ba1d45

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem solution (N : Nat) (f g : Fin N → Int) :
    sumFin N (fun i => f i - g i) = sumFin N f - sumFin N g := by
  induction N with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega
