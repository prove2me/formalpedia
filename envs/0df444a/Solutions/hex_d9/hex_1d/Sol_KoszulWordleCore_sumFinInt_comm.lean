-- Prove2me | solution 1 for KoszulWordleCore.sumFinInt_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:11:20.759781+00:00
-- url     : https://prove2.me/submissions/301c0128-d62c-44ca-852a-6a8db8b96ef8

import Definitions.hex_b6.hex_d0.Def_KoszulWordleCore_9T0879
import Theorems.hex_00.hex_a0.Thm_KoszulWordleCore_sumFinInt_add
import Theorems.hex_6a.hex_88.Thm_KoszulWordleCore_sumFinInt_zero

open KoszulWordleCore

theorem solution {m k : Nat} (M : Fin m → Fin k → Int) :
    sumFinInt (fun i => sumFinInt (fun j => M i j)) =
      sumFinInt (fun j => sumFinInt (fun i => M i j)) := by
  induction m with
  | zero =>
    change (0 : Int) = sumFinInt (fun _ : Fin k => (0 : Int))
    exact (sumFinInt_zero (fun _ => (0 : Int)) (fun _ => rfl)).symm
  | succ m ih =>
    change sumFinInt (fun i : Fin m => sumFinInt (fun j => M i.castSucc j)) +
           sumFinInt (fun j => M (Fin.last m) j) =
           sumFinInt (fun j => sumFinInt (fun i : Fin m => M i.castSucc j) + M (Fin.last m) j)
    rw [ih (fun i j => M i.castSucc j)]
    exact (sumFinInt_add _ _).symm
