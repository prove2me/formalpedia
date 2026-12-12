-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.placed_arith_iterate
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:48:46.495352+00:00
-- url     : https://prove2.me/submissions/27b9d3db-a4c5-4f75-99b3-2cb16b8b06a9

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem placed_arith_get (beforeCode code suffix : List ArithmeticInstruction)
    (i : ℕ) (hi : i < code.length) :
    (placedArithBlock beforeCode code suffix)[beforeCode.length + i]? =
      some (relocateArithmetic beforeCode.length code[i]) := by
  unfold placedArithBlock
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    show beforeCode.length + i - beforeCode.length = i by omega]
  rw [List.getElem?_append_left (show i < (code.map _).length by simpa using hi),
    List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

private theorem placed_arith_step (beforeCode code suffix : List ArithmeticInstruction)
    (a : ArithmeticState) (hi : a.pc < code.length) (hh : a.halted = false) :
    arithmeticStep (placedArithBlock beforeCode code suffix) (arithmeticAt beforeCode.length a) =
      arithmeticAt beforeCode.length (arithmeticStep code a) := by
  have hcode := placed_arith_get beforeCode code suffix a.pc hi
  have hc := List.getElem?_eq_getElem (l := code) hi
  cases h : code[a.pc] <;>
    simp [arithmeticStep, arithmeticAt, relocateArithmetic, hh, hcode, hc, h, Nat.add_assoc]
  all_goals split <;> rfl

theorem _root_.solution (beforeCode code suffix : List ArithmeticInstruction)
    (k : ℕ) (a : ArithmeticState)
    (hrunning : ((arithmeticStep code)^[k] a).halted = false) :
    (arithmeticStep (placedArithBlock beforeCode code suffix))^[k]
        (arithmeticAt beforeCode.length a) =
      arithmeticAt beforeCode.length ((arithmeticStep code)^[k] a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let v := (arithmeticStep code)^[k] a
    have ht : arithmeticStep code v = (arithmeticStep code)^[k + 1] a :=
      (Function.iterate_succ_apply' _ _ _).symm
    have hz : (arithmeticStep code v).halted = false := by rw [ht]; exact hrunning
    have hv : v.halted = false := by
      cases h : v.halted with
      | false => rfl
      | true => simp [arithmeticStep, h] at hz
    have hfit : v.pc < code.length := by
      by_contra h
      have hget : code[v.pc]? = none := List.getElem?_eq_none (by omega)
      simp [arithmeticStep, hv, hget] at hz
    rw [Function.iterate_succ_apply', ih hv,
      placed_arith_step beforeCode code suffix v hfit hv]
    simp [v, Function.iterate_succ_apply']

end AdaptiveRefresh.Main.RAMImplementation

end


