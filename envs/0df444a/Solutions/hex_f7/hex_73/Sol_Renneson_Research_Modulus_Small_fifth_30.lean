-- Prove2me | solution 1 for Renneson.Research.Modulus.Small.fifth_30
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:44:47.147648+00:00
-- url     : https://prove2.me/submissions/fc0eaf8c-ed93-42af-98bd-b83b59b0b022

import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02
/-! The kernel check of `classified m` is split into chunks of the
level-3 anchored prefixes, so that no single declaration holds the whole
enumeration in the kernel's caches. Each chunk is checked by `decide +kernel`. -/

namespace Renneson.Research.Modulus.Small

set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem fifth_30_all_split {α : Type} (l : List α) (f : α → Bool) (c : ℕ) :
    l.all f = ((l.take c).all f && (l.drop c).all f) := by
  rw [← List.all_append, List.take_append_drop]

theorem fifth_30_unfold : classified 30 = (anchored 30 3).all (fun pre : List ℕ => ((List.range' (pre.getLast?.getD 0 + 1) (30 - (pre.getLast?.getD 0 + 1))).filterMap fun x => if accepts 30 (pre ++ [x]) then some (pre ++ [x]) else none).all fun xs => binaryTest 30 xs || !liftTest 30 xs) := by
  unfold classified
  rw [anchored, List.all_flatMap]
theorem fifth_30_part0 : ((anchored 30 3).take 448).all (fun pre : List ℕ => ((List.range' (pre.getLast?.getD 0 + 1) (30 - (pre.getLast?.getD 0 + 1))).filterMap fun x => if accepts 30 (pre ++ [x]) then some (pre ++ [x]) else none).all fun xs => binaryTest 30 xs || !liftTest 30 xs) = true := by decide +kernel
theorem fifth_30_part1 : (((anchored 30 3).drop 448).take 448).all (fun pre : List ℕ => ((List.range' (pre.getLast?.getD 0 + 1) (30 - (pre.getLast?.getD 0 + 1))).filterMap fun x => if accepts 30 (pre ++ [x]) then some (pre ++ [x]) else none).all fun xs => binaryTest 30 xs || !liftTest 30 xs) = true := by decide +kernel
theorem fifth_30_part2 : ((((anchored 30 3).drop 448).drop 448).take 448).all (fun pre : List ℕ => ((List.range' (pre.getLast?.getD 0 + 1) (30 - (pre.getLast?.getD 0 + 1))).filterMap fun x => if accepts 30 (pre ++ [x]) then some (pre ++ [x]) else none).all fun xs => binaryTest 30 xs || !liftTest 30 xs) = true := by decide +kernel
theorem fifth_30_part3 : ((((anchored 30 3).drop 448).drop 448).drop 448).all (fun pre : List ℕ => ((List.range' (pre.getLast?.getD 0 + 1) (30 - (pre.getLast?.getD 0 + 1))).filterMap fun x => if accepts 30 (pre ++ [x]) then some (pre ++ [x]) else none).all fun xs => binaryTest 30 xs || !liftTest 30 xs) = true := by decide +kernel
theorem fifth_30 : classified 30 = true := by
  rw [fifth_30_unfold, fifth_30_all_split (anchored 30 3) _ 448, fifth_30_all_split ((anchored 30 3).drop 448) _ 448, fifth_30_all_split (((anchored 30 3).drop 448).drop 448) _ 448, fifth_30_part0, fifth_30_part1, fifth_30_part2, fifth_30_part3]
  rfl

end Renneson.Research.Modulus.Small

theorem solution : type_of% @Renneson.Research.Modulus.Small.fifth_30 := @Renneson.Research.Modulus.Small.fifth_30
