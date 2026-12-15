-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.instruction_block_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T20:54:13.790242+00:00
-- url     : https://prove2.me/submissions/39fc44ff-a394-4bf1-b958-fbff4cbde31e

import Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

open private shiftPC eraseOnline from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

namespace AdaptiveRefresh.Main.Reduction

theorem relocateBranch_step (leading block trailing : List ArithmeticInstruction) (s : ArithmeticState)
    (hpc : s.pc < block.length) :
    arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing)
        (shiftPC leading.length s) =
      shiftPC leading.length (arithmeticStep block s) := by
  have hGet : (leading ++ block.map (relocateBranch leading.length) ++ trailing)[leading.length + s.pc]? =
      some (relocateBranch leading.length block[s.pc]) := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa), List.getElem?_map, List.getElem?_eq_getElem hpc]
    rfl
  simp only [List.append_assoc] at hGet
  by_cases h : s.halted = true
  · simp [arithmeticStep, shiftPC, h]
  · have hh : s.halted = false := Bool.eq_false_iff.mpr h
    have hCore := List.getElem?_eq_getElem hpc
    generalize hOp : block[s.pc] = op at hGet hCore
    cases op <;> simp [arithmeticStep, shiftPC, hh, hGet, hCore, relocateBranch, Nat.add_assoc] <;>
      split <;> simp_all

theorem relocateBranch_run (leading block trailing : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (hpc : ∀ i < steps, ((arithmeticStep block)^[i] s).pc < block.length) :
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s) := by
  induction steps with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih (fun j hj => hpc j (hj.trans (Nat.lt_succ_self i)))]
    exact relocateBranch_step leading block trailing _ (hpc i (Nat.lt_succ_self i))

private theorem embeddedCore_step (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (decode : OnlineInstruction → ArithmeticInstruction)
    (hDecode : ∀ op, decode (.core op) = op) (s : ArithmeticState) (hpc : s.pc < block.length) :
    arithmeticStep ((embedCoreBlock leading block trailing).map decode)
        (shiftPC leading.length s) =
      shiftPC leading.length (arithmeticStep block s) := by
  have hMap : (embedCoreBlock leading block trailing).map decode =
      leading.map decode ++ block.map (relocateBranch leading.length) ++ trailing.map decode := by
    simp [embedCoreBlock, List.map_map, Function.comp_def, hDecode]
  rw [hMap]
  simpa only [List.length_map] using
    relocateBranch_step (leading.map decode) block (trailing.map decode) s hpc

theorem embedCoreBlock_step (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (decremental : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hdone : s.done = false) (hhalt : s.machine.halted = false)
    (hpc : s.machine.pc < block.length) :
    onlineStep (embedCoreBlock leading block trailing) n m b T ε G decremental S ω
      {s with machine := shiftPC leading.length s.machine} =
        {s with
          machine := shiftPC leading.length (arithmeticStep block s.machine)
          work := s.work + 1} := by
  have hGet : (embedCoreBlock leading block trailing)[leading.length + s.machine.pc]? =
      some (.core (relocateBranch leading.length block[s.machine.pc])) := by
    rw [embedCoreBlock, List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa), List.getElem?_map,
      List.getElem?_eq_getElem hpc]
    rfl
  unfold onlineStep
  simp only [shiftPC, hdone, hhalt, Bool.false_eq_true, or_self, if_false, hGet]
  congr 1
  have hState : ({
      pc := leading.length + s.machine.pc
      nr := s.machine.nr
      rr := s.machine.rr
      nm := s.machine.nm
      rm := s.machine.rm} : ArithmeticState) = shiftPC leading.length s.machine := by
    simp [shiftPC, hhalt]
  rw [hState]
  exact embeddedCore_step leading block trailing _ (fun _ => rfl) s.machine hpc

theorem embedCoreBlock_run (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (decremental : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hpc : ∀ i < steps, ((arithmeticStep block)^[i] s.machine).pc < block.length)
    (hhalt : ∀ i < steps, ((arithmeticStep block)^[i] s.machine).halted = false) :
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G decremental S ω)^[steps]
      {s with machine := shiftPC leading.length s.machine} =
        {s with
          machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
          work := s.work + steps} := by
  induction steps with
  | zero => simp
  | succ steps ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih (fun j hj => hpc j (hj.trans (Nat.lt_succ_self steps)))
      (fun j hj => hhalt j (hj.trans (Nat.lt_succ_self steps)))]
    exact embedCoreBlock_step leading block trailing n m b T ε G decremental S ω
      {s with machine := (arithmeticStep block)^[steps] s.machine, work := s.work + steps}
      hdone (hhalt steps (Nat.lt_succ_self steps)) (hpc steps (Nat.lt_succ_self steps))

private theorem arithmeticRun_halted (block : List ArithmeticInstruction) (s : ArithmeticState)
    (hh : s.halted = true) (k : ℕ) : (arithmeticStep block)^[k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih, arithmeticStep, hh]

theorem arithmeticRun_live_prefix (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false) :
    ∀ i ≤ steps, ((arithmeticStep block)^[i] s).halted = false := by
  intro i hi
  cases hflag : ((arithmeticStep block)^[i] s).halted with
  | false => rfl
  | true =>
    rw [← Nat.sub_add_cancel hi, Function.iterate_add_apply,
      arithmeticRun_halted _ _ hflag] at h
    simp [hflag] at h

theorem arithmeticRun_live_addresses (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false) :
    ∀ i < steps, ((arithmeticStep block)^[i] s).pc < block.length := by
  have hprefix := arithmeticRun_live_prefix block s steps h
  intro i hi
  by_contra! hout
  have hnext := hprefix (i+1) hi
  rw [Function.iterate_succ_apply'] at hnext
  simp [arithmeticStep, hprefix i hi.le, List.getElem?_eq_none hout] at hnext

theorem relocateBranch_liveRun (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false) :
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s) :=
  relocateBranch_run leading block trailing s steps (arithmeticRun_live_addresses block s steps h)

theorem embedCoreBlock_liveRun (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hlive : ((arithmeticStep block)^[steps] s.machine).halted = false) :
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[steps]
        {s with machine := shiftPC leading.length s.machine} =
      {s with
        machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
        work := s.work + steps} := by
  have hprefix := arithmeticRun_live_prefix block s.machine steps hlive
  apply embedCoreBlock_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdone
  · exact arithmeticRun_live_addresses block s.machine steps hlive
  · exact fun i hi => hprefix i hi.le

theorem relocateOnline_add (x y : ℕ) (op : OnlineInstruction) :
    relocateOnline x (relocateOnline y op) = relocateOnline (x+y) op := by
  cases op with
  | core ins => cases ins <;> simp [relocateOnline,relocateBranch,Nat.add_assoc]
  | _ => rfl

theorem relocateBranch_add (x y : ℕ) (op : ArithmeticInstruction) :
    relocateBranch x (relocateBranch y op) = relocateBranch (x+y) op :=
  OnlineInstruction.core.inj (relocateOnline_add x y (.core op))

private theorem erase_relocate (op : OnlineInstruction) (base : ℕ) :
    eraseOnline (relocateOnline base op) = relocateBranch base (eraseOnline op) := by
  cases op <;> rfl

theorem relocateOnline_step (leading block trailing : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (hpc : s.machine.pc < block.length) :
    onlineStep (leading ++ block.map (relocateOnline leading.length) ++ trailing)
        n m b T ε G dec S ω (relocateInteraction leading.length s) =
      relocateInteraction leading.length (onlineStep block n m b T ε G dec S ω s) := by
  let P := leading ++ block.map (relocateOnline leading.length) ++ trailing
  have hGet : P[leading.length+s.machine.pc]? =
      some (relocateOnline leading.length block[s.machine.pc]) := by
    rw [show P = leading ++ (block.map (relocateOnline leading.length) ++ trailing) by
      simp [P,List.append_assoc]]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa), List.getElem?_map, List.getElem?_eq_getElem hpc]
    rfl
  have hcoreMap : P.map eraseOnline = leading.map eraseOnline ++
      (block.map eraseOnline).map (relocateBranch leading.length) ++ trailing.map eraseOnline := by
    simp [P,List.map_map,Function.comp_def,erase_relocate]
  have hcore : arithmeticStep (P.map eraseOnline) (shiftPC leading.length s.machine) =
      shiftPC leading.length (arithmeticStep (block.map eraseOnline) s.machine) := by
    rw [hcoreMap]
    simpa only [List.length_map] using relocateBranch_step (leading.map eraseOnline)
      (block.map eraseOnline) (trailing.map eraseOnline) s.machine (by simpa)
  change onlineStep P n m b T ε G dec S ω (relocateInteraction leading.length s) = _
  have hLocal := List.getElem?_eq_getElem hpc
  generalize hOp : block[s.machine.pc] = op at hGet hLocal
  cases op <;>
    simp only [onlineStep, relocateInteraction, shiftPC, hGet, hLocal, relocateOnline,
      Nat.add_assoc] <;>
    split <;> simp_all [relocateInteraction, shiftPC, readOutput, eraseOnline]
  all_goals
    first
    | split <;> simp_all [relocateInteraction, shiftPC, readOutput] <;>
        split <;> simp_all [relocateInteraction, shiftPC, readOutput]
    | congr 1
      rw [← hcoreMap] at hcore
      exact hcore

theorem relocateOnline_run (leading block trailing : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (steps : ℕ)
    (hpc : ∀ i < steps, ((onlineStep block n m b T ε G dec S ω)^[i] s).machine.pc < block.length) :
    (onlineStep (leading ++ block.map (relocateOnline leading.length) ++ trailing)
      n m b T ε G dec S ω)^[steps] (relocateInteraction leading.length s) =
      relocateInteraction leading.length ((onlineStep block n m b T ε G dec S ω)^[steps] s) := by
  induction steps with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (fun j hj => hpc j (hj.trans (Nat.lt_succ_self i)))]
    exact relocateOnline_step leading block trailing n m b T ε G dec S ω _ (hpc i (Nat.lt_succ_self i))

private theorem onlineRun_inactive (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (h : s.done = true ∨ s.machine.halted = true) (k : ℕ) :
    (onlineStep P n m b T ε G dec S ω)^[k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply',ih,onlineStep,h]

theorem onlineRun_active_addresses (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hd : ((onlineStep P n m b T ε G dec S ω)^[steps] s).done = false)
    (hh : ((onlineStep P n m b T ε G dec S ω)^[steps] s).machine.halted = false) :
    ∀ i < steps, ((onlineStep P n m b T ε G dec S ω)^[i] s).machine.pc < P.length := by
  let f := onlineStep P n m b T ε G dec S ω
  change (f^[steps] s).done = false at hd
  change (f^[steps] s).machine.halted = false at hh
  have hactive (i : ℕ) (hi : i ≤ steps) : (f^[i] s).done = false ∧ (f^[i] s).machine.halted = false := by
    by_cases h : (f^[i] s).done = true ∨ (f^[i] s).machine.halted = true
    · have hs : f^[steps] s = f^[i] s := by
        rw [← Nat.sub_add_cancel hi, Function.iterate_add_apply]
        exact onlineRun_inactive P n m b T ε G dec S ω _ h (steps-i)
      rw [hs] at hd hh
      simp [hd,hh] at h
    · exact ⟨Bool.eq_false_iff.mpr (fun q => h (Or.inl q)),
        Bool.eq_false_iff.mpr (fun q => h (Or.inr q))⟩
  intro i hi
  obtain ⟨hdi,hhi⟩ := hactive i hi.le
  have hn := (hactive (i+1) hi).2
  by_contra! hpc
  have hf : P[(f^[i] s).machine.pc]? = none := List.getElem?_eq_none hpc
  rw [Function.iterate_succ_apply'] at hn
  have hfhalt : (f (f^[i] s)).machine.halted = true := by
    let t := f^[i] s
    change t.done = false at hdi
    change t.machine.halted = false at hhi
    change P[t.machine.pc]? = none at hf
    change (onlineStep P n m b T ε G dec S ω t).machine.halted = true
    simp only [onlineStep, hdi,hhi,Bool.false_eq_true,or_self,if_false,hf]
  rw [hfhalt] at hn
  contradiction

theorem relocateOnline_activeRun (leading block trailing : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (steps : ℕ)
    (hd : ((onlineStep block n m b T ε G dec S ω)^[steps] s).done = false)
    (hh : ((onlineStep block n m b T ε G dec S ω)^[steps] s).machine.halted = false) :
    (onlineStep (leading ++ block.map (relocateOnline leading.length) ++ trailing)
      n m b T ε G dec S ω)^[steps] (relocateInteraction leading.length s) =
      relocateInteraction leading.length ((onlineStep block n m b T ε G dec S ω)^[steps] s) :=
  relocateOnline_run leading block trailing n m b T ε G dec S ω s steps
    (onlineRun_active_addresses block n m b T ε G dec S ω s steps hd hh)

end AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (leading block trailing : List ArithmeticInstruction) (s : ArithmeticState)
    (hpc : s.pc < block.length),
    arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing)
        (shiftPC leading.length s) =
      shiftPC leading.length (arithmeticStep block s)) ∧
  (∀ (leading block trailing : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (hpc : ∀ i < steps, ((arithmeticStep block)^[i] s).pc < block.length),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) ∧
  (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (decremental : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hdone : s.done = false) (hhalt : s.machine.halted = false)
    (hpc : s.machine.pc < block.length),
    onlineStep (embedCoreBlock leading block trailing) n m b T ε G decremental S ω
      {s with machine := shiftPC leading.length s.machine} =
        {s with
          machine := shiftPC leading.length (arithmeticStep block s.machine)
          work := s.work + 1}) ∧
  (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (decremental : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hpc : ∀ i < steps, ((arithmeticStep block)^[i] s.machine).pc < block.length)
    (hhalt : ∀ i < steps, ((arithmeticStep block)^[i] s.machine).halted = false),
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G decremental S ω)^[steps]
      {s with machine := shiftPC leading.length s.machine} =
        {s with
          machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
          work := s.work + steps}) ∧
  (∀ (block : List ArithmeticInstruction) (s : ArithmeticState)
    (hh : s.halted = true) (k : ℕ),
    (arithmeticStep block)^[k] s = s) ∧
  (∀ (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false),
    ∀ i ≤ steps, ((arithmeticStep block)^[i] s).halted = false) ∧
  (∀ (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false),
    ∀ i < steps, ((arithmeticStep block)^[i] s).pc < block.length) ∧
  (∀ (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) ∧
  (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hlive : ((arithmeticStep block)^[steps] s.machine).halted = false),
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[steps]
        {s with machine := shiftPC leading.length s.machine} =
      {s with
        machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
        work := s.work + steps}) ∧
  (∀ (x y : ℕ) (op : OnlineInstruction),
    relocateOnline x (relocateOnline y op) = relocateOnline (x+y) op) ∧
  (∀ (x y : ℕ) (op : ArithmeticInstruction),
    relocateBranch x (relocateBranch y op) = relocateBranch (x+y) op) ∧
  (∀ (leading block trailing : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (hpc : s.machine.pc < block.length),
    onlineStep (leading ++ block.map (relocateOnline leading.length) ++ trailing)
        n m b T ε G dec S ω (relocateInteraction leading.length s) =
      relocateInteraction leading.length (onlineStep block n m b T ε G dec S ω s)) ∧
  (∀ (leading block trailing : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (steps : ℕ)
    (hpc : ∀ i < steps, ((onlineStep block n m b T ε G dec S ω)^[i] s).machine.pc < block.length),
    (onlineStep (leading ++ block.map (relocateOnline leading.length) ++ trailing)
      n m b T ε G dec S ω)^[steps] (relocateInteraction leading.length s) =
      relocateInteraction leading.length ((onlineStep block n m b T ε G dec S ω)^[steps] s)) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hd : ((onlineStep P n m b T ε G dec S ω)^[steps] s).done = false)
    (hh : ((onlineStep P n m b T ε G dec S ω)^[steps] s).machine.halted = false),
    ∀ i < steps, ((onlineStep P n m b T ε G dec S ω)^[i] s).machine.pc < P.length) ∧
  (∀ (leading block trailing : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (steps : ℕ)
    (hd : ((onlineStep block n m b T ε G dec S ω)^[steps] s).done = false)
    (hh : ((onlineStep block n m b T ε G dec S ω)^[steps] s).machine.halted = false),
    (onlineStep (leading ++ block.map (relocateOnline leading.length) ++ trailing)
      n m b T ε G dec S ω)^[steps] (relocateInteraction leading.length s) =
      relocateInteraction leading.length ((onlineStep block n m b T ε G dec S ω)^[steps] s)) :=
  ⟨@relocateBranch_step,
    @relocateBranch_run,
    @embedCoreBlock_step,
    @embedCoreBlock_run,
    @arithmeticRun_halted,
    @arithmeticRun_live_prefix,
    @arithmeticRun_live_addresses,
    @relocateBranch_liveRun,
    @embedCoreBlock_liveRun,
    @relocateOnline_add,
    @relocateBranch_add,
    @relocateOnline_step,
    @relocateOnline_run,
    @onlineRun_active_addresses,
    @relocateOnline_activeRun⟩

#print axioms solution
