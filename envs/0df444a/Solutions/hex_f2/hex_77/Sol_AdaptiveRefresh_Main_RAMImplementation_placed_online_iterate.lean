-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.placed_online_iterate
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:49:29.845129+00:00
-- url     : https://prove2.me/submissions/09fdfb84-c9d7-4337-b94f-cdda03861e1b

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem placed_get (beforeCode suffix : OnlineProgram)
    (code : List ArithmeticInstruction) (i : ℕ) (hi : i < code.length) :
    (placedOnlineBlock beforeCode code suffix)[beforeCode.length + i]? =
      some (.core (relocateArithmetic beforeCode.length code[i])) := by
  unfold placedOnlineBlock
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    show beforeCode.length + i - beforeCode.length = i by omega]
  rw [List.getElem?_append_left (show i < (code.map _).length by simpa using hi), List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

private theorem placed_online_step (beforeCode suffix : OnlineProgram)
    (code : List ArithmeticInstruction) (n m b T : ℕ) (η : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (a : ArithmeticState)
    (hi : a.pc < code.length) (hh : a.halted = false) (hd : s.done = false) :
    onlineStep (placedOnlineBlock beforeCode code suffix) n m b T η G dec S ω
      {s with machine := arithmeticAt beforeCode.length a} =
      {s with machine := arithmeticAt beforeCode.length (arithmeticStep code a), work := s.work + 1} := by
  have hcode := placed_get beforeCode suffix code a.pc hi
  have hc := List.getElem?_eq_getElem (l := code) hi
  cases h : code[a.pc] <;>
    simp [onlineStep, arithmeticStep, arithmeticAt, relocateArithmetic, hd, hh, hcode, hc, h, Nat.add_assoc]
  all_goals split <;> rfl

/-- A completed arithmetic trace can execute inside any online program with
the block placed at the chosen instruction address. This charges its exact
instruction count and preserves the non-machine fields. -/
theorem _root_.solution (beforeCode suffix : OnlineProgram) (code : List ArithmeticInstruction)
    (n m b T k : ℕ) (η : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (a : ArithmeticState) (hd : s.done = false)
    (hrunning : ((arithmeticStep code)^[k] a).halted = false) :
    (onlineStep (placedOnlineBlock beforeCode code suffix) n m b T η G dec S ω)^[k]
      {s with machine := arithmeticAt beforeCode.length a} =
      {s with
        machine := arithmeticAt beforeCode.length ((arithmeticStep code)^[k] a)
        work := s.work + k} := by
  induction k with
  | zero => simp
  | succ k ih =>
    let v := (arithmeticStep code)^[k] a
    have ht : (arithmeticStep code) (v) = (arithmeticStep code)^[k+1] a :=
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
    rw [Function.iterate_succ_apply', ih hv]
    have hstep := placed_online_step beforeCode suffix code n m b T η G dec S ω
      {s with work := s.work + k} v hfit hv hd
    simpa only [v, Nat.add_assoc, Function.iterate_succ_apply'] using hstep

end AdaptiveRefresh.Main.RAMImplementation

end


