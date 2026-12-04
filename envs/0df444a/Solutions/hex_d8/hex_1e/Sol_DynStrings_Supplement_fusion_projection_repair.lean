-- Prove2me | solution 1 for DynStrings.Supplement.fusion_projection_repair
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-04T00:39:21.376067+00:00
-- url     : https://prove2.me/submissions/9d8a230c-dd0f-4c8e-94b3-02e04f0649e8

import Definitions.hex_c7.hex_42.Def_DynStrings_Supplement_FusionRepair

namespace DynStrings.Supplement

def offsetConfig {w : ℕ} (base : ℕ) (c : Config w) : Config w :=
  { c with pc := base + c.pc }

private theorem lookup_relocated (pre code post : Program) (pc : ℕ) (hpc : pc < code.length) :
    (pre ++ code.map (Instr.relocated pre.length) ++ post)[pre.length + pc]? =
      code[pc]?.map (Instr.relocated pre.length) := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  have hm : pc < (code.map (Instr.relocated pre.length)).length := by simpa using hpc
  rw [Nat.add_sub_cancel_left, List.getElem?_append_left hm, List.getElem?_map]

/-- A relocated instruction has exactly the same register and heap
effect with or without surrounding code. -/
theorem step_relocated {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (c : Config w) (hpc : c.status = .running → c.pc < code.length) :
    step junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
        (offsetConfig pre.length c) =
      offsetConfig pre.length (step junk code ω c) := by
  rcases c with ⟨pc, mem, status⟩
  by_cases hc : status = .running
  · subst status
    have hp : pc < code.length := hpc rfl
    have hf := lookup_relocated pre code post pc hp
    have lookup : code[pc]? = some code[pc] := List.getElem?_eq_getElem hp
    rw [lookup, Option.map_some] at hf
    simp only [step, offsetConfig, ne_eq, eq_self, not_true_eq_false, ↓reduceIte, hf, lookup]
    cases code[pc] <;> simp only [Instr.relocated, Nat.add_assoc]
    all_goals repeat first | rfl | (split <;> (try simp_all [Nat.add_assoc]))
  · simp [step, hc, offsetConfig]

/-- Run a verified fragment inside a larger program, as long as its
running states remain in the fragment. -/
theorem run_relocated {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (c : Config w) (n : ℕ)
    (hpc : ∀ k < n, (run junk code ω c k).status = .running →
      (run junk code ω c k).pc < code.length) :
    run junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
        (offsetConfig pre.length c) n =
      offsetConfig pre.length (run junk code ω c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, Function.iterate_succ_apply']
    change step junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
      (run junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω (offsetConfig pre.length c) n) =
      offsetConfig pre.length (step junk code ω (run junk code ω c n))
    rw [ih (fun k hk => hpc k (hk.trans (Nat.lt_succ_self _)))]
    exact step_relocated junk ω pre code post (run junk code ω c n) (hpc n (Nat.lt_succ_self _))


private theorem lookup_linked (pre code post : Program) (r dst pc : ℕ) (hpc : pc < code.length) :
    (pre ++ code.map (Instr.linked pre.length r dst) ++ post)[pre.length + pc]? =
      some (Instr.linked pre.length r dst code[pc]) := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  have hmap : pc < (code.map (Instr.linked pre.length r dst)).length := by simpa using hpc
  rw [Nat.add_sub_cancel_left, List.getElem?_append_left hmap, List.getElem?_map,
    List.getElem?_eq_getElem hpc]
  rfl

theorem step_linked_before_return {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (r dst : ℕ) (c : Config w) (hp : c.pc < code.length)
    (hbefore : (step junk code ω c).status ≠ .halted) :
    step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
        (offsetConfig pre.length c) =
      offsetConfig pre.length (step junk code ω c) := by
  by_cases hr : c.status = .running
  · have old := List.getElem?_eq_getElem hp
    have hnot : code[c.pc] ≠ .halt := by
      intro hh
      exact hbefore (by simp [step, hr, old, hh])
    have hlink : Instr.linked pre.length r dst code[c.pc] = Instr.relocated pre.length code[c.pc] := by
      cases he : code[c.pc] with
      | halt => exact False.elim (hnot he)
      | _ => rfl
    have new := lookup_linked pre code post r dst c.pc hp
    have relocated := lookup_relocated pre code post c.pc hp
    rw [old, Option.map_some] at relocated
    have same : step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
          (offsetConfig pre.length c) =
        step junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
          (offsetConfig pre.length c) := by
      simp only [step, offsetConfig, new, hlink, relocated]
    exact same.trans (step_relocated junk ω pre code post c (fun _ => hp))
  · simp [step, offsetConfig, hr]

theorem step_linked_return {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (r dst : ℕ) (c : Config w) (hp : c.pc < code.length)
    (hrun : c.status = .running) (hretn : (step junk code ω c).status = .halted)
    (hreg : c.mem.regs r ≠ .word 0) :
    step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
        (offsetConfig pre.length c) = ⟨dst, (step junk code ω c).mem, .running⟩ := by
  have old := List.getElem?_eq_getElem hp
  obtain ⟨ins, hins⟩ : ∃ ins, code[c.pc]? = some ins := ⟨code[c.pc], old⟩
  have hh : ins = .halt := by
    cases ins <;> simp [step, hrun, hins] at hretn ⊢
    all_goals repeat first | (solve | simp_all) | split at hretn
  subst ins
  have hi : code[c.pc] = .halt := Option.some.inj (old.symm.trans hins)
  have new := lookup_linked pre code post r dst c.pc hp
  rw [hi] at new
  simp only [step, offsetConfig, hrun, ne_eq, eq_self, not_true_eq_false, ↓reduceIte,
    hins, new, Instr.linked, if_neg hreg]

/-- Execute an independently verified fragment up to its first halt.
The linked version returns to the caller at that step with the same
memory, register values, and coin position. -/
theorem run_linked_return {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (r dst : ℕ) (c : Config w) (n : ℕ)
    (hpc : ∀ k ≤ n, (run junk code ω c k).pc < code.length)
    (hrun : ∀ k ≤ n, (run junk code ω c k).status = .running)
    (hhalt : (run junk code ω c (n + 1)).status = .halted)
    (hreg : (run junk code ω c n).mem.regs r ≠ .word 0) :
    run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
        (offsetConfig pre.length c) (n + 1) =
      ⟨dst, (run junk code ω c (n + 1)).mem, .running⟩ := by
  have heq (k : ℕ) (hk : k ≤ n) :
      run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
          (offsetConfig pre.length c) k =
        offsetConfig pre.length (run junk code ω c k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [run, Function.iterate_succ_apply']
      change step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
          (run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
            (offsetConfig pre.length c) k) =
          offsetConfig pre.length (step junk code ω (run junk code ω c k))
      rw [ih (Nat.le_of_succ_le hk)]
      exact step_linked_before_return junk ω pre code post r dst _ (hpc k (Nat.le_of_succ_le hk))
        (by
          have hh := hrun (k + 1) hk
          simp only [run, Function.iterate_succ_apply'] at hh
          rw [show (step junk code ω (run junk code ω c k)).status = .running from hh]
          decide)
  simp only [run, Function.iterate_succ_apply']
  change step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
    (run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
      (offsetConfig pre.length c) n) =
      ⟨dst, (step junk code ω (run junk code ω c n)).mem, .running⟩
  rw [heq n le_rfl]
  refine step_linked_return junk ω pre code post r dst _ (hpc n le_rfl) (hrun n le_rfl) ?_ hreg
  simpa only [run, Function.iterate_succ_apply'] using hhalt

/-- The ordinary fall-through and every branch destination stay inside
the fragment until it executes an explicit halt. -/
def Instr.inside (len pc : ℕ) : Instr → Prop
  | .halt => True
  | .bnz _ dst => pc + 1 < len ∧ dst < len
  | _ => pc + 1 < len

def ClosedFragment (code : Program) : Prop :=
  ∀ (pc : ℕ) (h : pc < code.length), code[pc].inside code.length pc

/-- Registers changed by an instruction. Heap writes do not change any
register except the destination of allocation. -/
def Instr.destination : Instr → Option ℕ
  | .const d _ | .mov d _ | .bin _ d _ _ | .msb d _ | .eq d _ _ | .load d _ _ |
    .alloc d _ | .unif d _ => some d
  | _ => none

def PrivateRegister (code : Program) (r : ℕ) : Prop :=
  ∀ ins ∈ code, ins.destination ≠ some r

private theorem step_inside {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} (hsafe : ClosedFragment code) (c : Config w) (h : c.pc < code.length) :
    (step junk code ω c).pc < code.length := by
  rcases c with ⟨pc, m, s⟩
  by_cases hr : s = .running
  · subst s
    change pc < code.length at h
    obtain ⟨ins, old⟩ : ∃ ins, code[pc]? = some ins := ⟨code[pc], List.getElem?_eq_getElem h⟩
    have hi : code[pc] = ins := Option.some.inj ((List.getElem?_eq_getElem h).symm.trans old)
    have hc := hsafe pc h
    rw [hi] at hc
    cases ins <;> simp [step, old, Instr.inside] at hc ⊢
    all_goals repeat first | exact h | exact hc | exact hc.1 | exact hc.2 | split
  · simpa [step, hr] using h

theorem run_closed_relocated {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (c : Config w) (n : ℕ)
    (hsafe : ClosedFragment code) (hc : c.pc < code.length) :
    run junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
        (offsetConfig pre.length c) n =
      offsetConfig pre.length (run junk code ω c n) := by
  apply run_relocated
  have hpos (k : ℕ) : (run junk code ω c k).pc < code.length := by
    induction k with
    | zero => exact hc
    | succ k ih =>
      simp only [run, Function.iterate_succ_apply']
      exact step_inside junk ω hsafe _ ih
  exact fun k _ _ => hpos k

private theorem step_private_register {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} {r : ℕ} (hreg : PrivateRegister code r) (c : Config w) :
    (step junk code ω c).mem.regs r = c.mem.regs r := by
  rcases c with ⟨pc, m, s⟩
  by_cases hr : s = .running
  · subst s
    cases h : code[pc]? with
    | none => simp [step, h]
    | some ins =>
      have hd := hreg ins (List.mem_of_getElem? h)
      cases ins <;> simp [step, h, Instr.destination] at hd ⊢
      all_goals repeat first | rfl | (solve | simp [Mem.setReg, Ne.symm hd, Function.update]) | split
  · simp [step, hr]

theorem run_private_register {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} {r : ℕ} (hreg : PrivateRegister code r) (c : Config w) (k : ℕ) :
    (run junk code ω c k).mem.regs r = c.mem.regs r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run, Function.iterate_succ_apply']
    exact (step_private_register junk ω hreg _).trans ih

private theorem run_stops_permanently {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (code : Program) (c : Config w) (hc : c.status ≠ .running) (n : ℕ) :
    run junk code ω c n = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, Function.iterate_succ_apply']
    change step junk code ω (run junk code ω c n) = c
    rw [ih]
    simp [step, hc]

/-- A closed fragment that halts can be linked from its proven standalone
contract. No instruction in the fragment may write the reserved register. -/
theorem link_halting_fragment {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (r dst T : ℕ) (c : Config w)
    (hpc : c.pc < code.length) (hc : c.status = .running)
    (hsafe : ClosedFragment code) (hpriv : PrivateRegister code r)
    (hnonzero : c.mem.regs r ≠ .word 0) (hhalt : (run junk code ω c T).status = .halted) :
    ∃ t ≤ T,
      run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
          (offsetConfig pre.length c) t =
        ⟨dst, (run junk code ω c T).mem, .running⟩ := by
  let H : Halts junk code ω c := ⟨T, hhalt⟩
  let t := Nat.find H
  have htime : t ≤ T := Nat.find_min' H hhalt
  have hfix : (run junk code ω c t).status = .halted := Nat.find_spec H
  have hrun (k : ℕ) (hk : k < t) : (run junk code ω c k).status = .running := by
    let ck := run junk code ω c k
    by_contra hn
    have hsplit : run junk code ω c t = run junk code ω ck (t - k) := by
      have hsum : k + (t - k) = t := by omega
      conv_lhs => rw [← hsum]
      simp only [ck, run, Function.iterate_add_apply, Nat.add_comm k (t - k)]
    rw [hsplit, run_stops_permanently junk ω code ck hn] at hfix
    exact Nat.not_le_of_lt hk (Nat.find_min' H hfix)
  have hpc' (k : ℕ) : (run junk code ω c k).pc < code.length := by
    induction k with
    | zero => exact hpc
    | succ k ih =>
      simp only [run, Function.iterate_succ_apply']
      exact step_inside junk ω hsafe _ ih
  have hfinal : (run junk code ω c t).mem = (run junk code ω c T).mem := by
    have hsum : t + (T - t) = T := by omega
    conv_rhs => rw [← hsum]
    have hstep : run junk code ω c (t + (T - t)) =
        run junk code ω (run junk code ω c t) (T - t) := by
      simp only [run, Function.iterate_add_apply, Nat.add_comm t (T - t)]
    have hstop : (run junk code ω c t).status ≠ .running := by rw [hfix]; decide
    rw [hstep, run_stops_permanently junk ω code (run junk code ω c t) hstop]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 from by
    intro hzero
    rw [hzero] at hfix
    have hzero' : c.status = .halted := hfix
    rw [hc] at hzero'
    contradiction)
  refine ⟨t, htime, ?_⟩
  rw [← hfinal]
  have hh : (run junk code ω c (k + 1)).status = .halted := by simpa only [hk] using hfix
  simpa only [hk, Nat.succ_eq_add_one] using run_linked_return junk ω pre code post r dst c k
    (fun j _ => hpc' j) (fun j hj => hrun j (by omega)) hh
    (fun Hzero => hnonzero ((run_private_register junk ω hpriv c k).symm.trans Hzero))

end DynStrings.Supplement


namespace DynStrings.Supplement

private instance (len pc : ℕ) (ins : Instr) : Decidable (ins.inside len pc) := by
  cases ins <;> unfold Instr.inside <;> infer_instance

/-- Finite check of branch destinations and the reserved return register. -/
def checkLinkedFragment (code : Program) (ret : ℕ) : Bool :=
  ((List.range code.length).all fun pc =>
    match code[pc]? with
    | some ins => decide (ins.inside code.length pc)
    | none => false) &&
  (code.all fun ins => decide (ins.destination ≠ some ret))

theorem checkLinkedFragment_sound {code : Program} {ret : ℕ}
    (h : checkLinkedFragment code ret = true) : ClosedFragment code ∧ PrivateRegister code ret := by
  unfold checkLinkedFragment at h
  obtain ⟨hpc, hreg⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro pc hk
    have he := List.all_eq_true.mp hpc pc (List.mem_range.mpr hk)
    rw [List.getElem?_eq_getElem hk] at he
    exact of_decide_eq_true he
  · intro ins hi
    exact of_decide_eq_true (List.all_eq_true.mp hreg ins hi)

/-- The compositional time and state certificate of a linked sequence.
Every individual run is the corresponding verified standalone fragment. -/
inductive FragmentSequenceTrace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (ret : ℕ) :
    List Program → ℕ → Mem w → Mem w → Prop where
  | nil (m : Mem w) : FragmentSequenceTrace junk ω ret [] 0 m m
  | cons {code : Program} {rest : List Program} {m out : Mem w} {t T : ℕ}
      (hpc : 0 < code.length) (closed : ClosedFragment code)
      (priv : PrivateRegister code ret) (hreg : m.regs ret ≠ .word 0)
      (halting : (run junk code ω ⟨0, m, .running⟩ t).status = .halted)
      (tail : FragmentSequenceTrace junk ω ret rest T
        (run junk code ω ⟨0, m, .running⟩ t).mem out) :
      FragmentSequenceTrace junk ω ret (code :: rest) (t + T) m out

theorem run_add_steps {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program) (ω : Coins)
    (c : Config w) (a b : ℕ) :
    run junk P ω c (a + b) = run junk P ω (run junk P ω c a) b := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

theorem FragmentSequenceTrace.link {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (ret : ℕ)
    {codes : List Program} {T : ℕ} {m out : Mem w}
    (trace : FragmentSequenceTrace junk ω ret codes T m out)
    (pre post : Program) :
    let fragment := linkSequence ret pre.length codes
    ∃ s ≤ T, run junk (pre ++ fragment ++ post) ω ⟨pre.length, m, .running⟩ s =
      ⟨pre.length + fragment.length, out, .running⟩ := by
  induction trace generalizing pre with
  | nil m =>
    exact ⟨0, Nat.zero_le _, rfl⟩
  | @cons code rest m out t T hp hs hr hreg hhalt tail ih =>
    let head := code.map (Instr.linked pre.length ret (pre.length + code.length))
    let pr := pre ++ head
    let suffix := linkSequence ret pr.length rest
    have hprefix : pr.length = pre.length + code.length := by simp [pr, head]
    obtain ⟨a, ha, hrun⟩ := link_halting_fragment junk ω pre code (suffix ++ post)
      ret (pre.length + code.length) t ⟨0, m, .running⟩ hp rfl hs hr hreg hhalt
    have hrun' : run junk ((pr ++ suffix) ++ post) ω ⟨pre.length, m, .running⟩ a =
        ⟨pr.length, (run junk code ω ⟨0, m, .running⟩ t).mem, .running⟩ := by
      simpa only [List.append_assoc, offsetConfig, Nat.add_zero, pr, head, hprefix] using hrun
    obtain ⟨b, hb, htail⟩ := ih pr
    have hbody : linkSequence ret pre.length (code :: rest) = head ++ suffix := by
      dsimp only [linkSequence, suffix]
      rw [hprefix]
    have hfinal : pr.length + suffix.length =
        pre.length + (linkSequence ret pre.length (code :: rest)).length := by
      rw [hbody]
      simp only [pr, List.length_append, Nat.add_assoc]
    refine ⟨a + b, Nat.add_le_add ha hb, ?_⟩
    have hjoin : pre ++ linkSequence ret pre.length (code :: rest) ++ post =
        pr ++ suffix ++ post := by
      rw [hbody]
      simp only [pr, List.append_assoc]
    rw [hjoin, run_add_steps, hrun', ← hfinal]
    exact htail

/-- Check that every register written by a fragment is below the boundary. -/
def writesBelow (code : Program) (bound : ℕ) : Bool :=
  code.all fun ins => (ins.destination.map (fun i => decide (i < bound))).getD true

theorem writesBelow_private {code : Program} {bound r : ℕ}
    (h : writesBelow code bound = true) (hr : bound ≤ r) :
    PrivateRegister code r := by
  intro ins hi he
  have ht := List.all_eq_true.mp h ins hi
  rw [he, Option.map_some, Option.getD_some, decide_eq_true_eq] at ht
  exact Nat.not_lt_of_ge hr ht

theorem run_preserves_high {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} {bound : ℕ} (h : writesBelow code bound = true)
    (c : Config w) (t : ℕ) (r : ℕ) (hr : bound ≤ r) :
    (run junk code ω c t).mem.regs r = c.mem.regs r :=
  run_private_register junk ω (writesBelow_private h hr) c t

theorem run_stable {w : ℕ} (junk : ℕ → ℕ → BitVec w) (code : Program) (ω : Coins)
    (c : Config w) (h : c.status ≠ .running) (t : ℕ) :
    run junk code ω c t = c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add_steps, ih]
    simpa only [run, Function.iterate_one] using (show step junk code ω c = c by simp [step, h])


theorem FragmentSequenceTrace.append {w : ℕ} {junk : ℕ → ℕ → BitVec w} {ω : Coins} {ret : ℕ}
    {codes next : List Program} {T U : ℕ} {m mid out : Mem w}
    (tr : FragmentSequenceTrace junk ω ret codes T m mid)
    (tail : FragmentSequenceTrace junk ω ret next U mid out) :
    FragmentSequenceTrace junk ω ret (codes ++ next) (T + U) m out := by
  induction tr with
  | nil m => simpa using tail
  | cons hp hs hpriv hreg hhalt tail₁ ih =>
    rw [List.cons_append, Nat.add_assoc]
    exact .cons hp hs hpriv hreg hhalt (ih tail)

/-- Add a final halt and pad the time bound of an independently
verified sequence at any program address. -/
theorem FragmentSequenceTrace.haltAt {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (ret : ℕ)
    {codes : List Program} {T : ℕ} {m out : Mem w}
    (trace : FragmentSequenceTrace junk ω ret codes T m out) (pre : Program) :
    let body := linkSequence ret pre.length codes
    run junk (pre ++ body ++ [.halt]) ω ⟨pre.length, m, .running⟩ (T + 1) =
      ⟨pre.length + body.length, out, .halted⟩ := by
  intro body
  let code := pre ++ body
  obtain ⟨s, hs, he⟩ := trace.link junk ω ret pre [.halt]
  have hstep : step junk (code ++ [.halt]) ω ⟨code.length, out, .running⟩ =
      ⟨code.length, out, .halted⟩ := by
    have hi : (code ++ [.halt])[code.length]? = some .halt := by
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    simp [step, hi]
  have he' : run junk (code ++ [.halt]) ω ⟨pre.length, m, .running⟩ s =
      ⟨code.length, out, .running⟩ := by
    simpa only [code, List.length_append, body] using he
  have hrun : run junk (code ++ [.halt]) ω ⟨pre.length, m, .running⟩ (s + 1) =
      ⟨code.length, out, .halted⟩ := by
    rw [run_add_steps, he']
    exact hstep
  change run junk (code ++ [.halt]) ω ⟨pre.length, m, .running⟩ (T + 1) =
    ⟨pre.length + body.length, out, .halted⟩
  rw [show T + 1 = (s + 1) + ((T + 1) - (s + 1)) by omega, run_add_steps, hrun,
    run_stable _ _ _ _ (by change Status.halted ≠ Status.running; decide)]
  simp only [code, List.length_append]

theorem FragmentSequenceTrace.halt {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (ret : ℕ)
    {codes : List Program} {T : ℕ} {m out : Mem w}
    (trace : FragmentSequenceTrace junk ω ret codes T m out) :
    let code := linkSequence ret 0 codes
    run junk (code ++ [.halt]) ω ⟨0, m, .running⟩ (T + 1) =
      ⟨code.length, out, .halted⟩ := by
  simpa only [List.nil_append, List.length_nil, Nat.zero_add] using trace.haltAt junk ω ret []

end DynStrings.Supplement


namespace DynStrings.Supplement

@[simp] theorem Mem.putWords_heap {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ) :
    (m.putWords start xs).heap = m.heap := by
  induction xs generalizing m start <;> simp [Mem.putWords, *, Mem.setReg]

@[simp] theorem Mem.putWords_next {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ) :
    (m.putWords start xs).next = m.next := by
  induction xs generalizing m start <;> simp [Mem.putWords, *, Mem.setReg]

@[simp] theorem Mem.putWords_coin {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ) :
    (m.putWords start xs).coin = m.coin := by
  induction xs generalizing m start <;> simp [Mem.putWords, *, Mem.setReg]

@[simp] theorem Mem.setReg_self_value {w : ℕ} (m : Mem w) (r : ℕ) :
    m.setReg r (m.regs r) = m := by
  cases m
  simp [Mem.setReg, Function.update_eq_self]

theorem Mem.putWords_existing {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ)
    (h : ∀ i (hi : i < xs.length), m.regs (start + i) = .word (BitVec.ofNat w xs[i])) :
    m.putWords start xs = m := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    have hx := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hx
    have hstart : m.setReg start (.word (BitVec.ofNat w x)) = m := by
      rw [← hx, Mem.setReg_self_value]
    rw [Mem.putWords, hstart]
    apply ih
    intro i hi
    rw [show start + 1 + i = start + (i + 1) by omega]
    exact h (i + 1) (by simpa using hi)

end DynStrings.Supplement


namespace DynStrings.Supplement.FusionFields

theorem pack_bound (width : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, x < 2 ^ width) :
    pack width xs < 2 ^ (width * xs.length) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    have hb : 0 < 2 ^ width := by positivity
    have hx := h x (by simp)
    have hh := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [pack, List.length_cons, Nat.mul_succ, pow_add]
    have hp : 2 ^ width * (pack width xs + 1) ≤ 2 ^ width * 2 ^ (width * xs.length) :=
      Nat.mul_le_mul_left _ hh
    rw [Nat.mul_add, mul_one] at hp
    rw [Nat.mul_comm (2 ^ (width * xs.length))]
    omega

private theorem pack_replicate (width rows x : ℕ) :
    pack width (List.replicate rows x) = x * ones width rows := by
  induction rows with
  | zero => simp [ones, pack]
  | succ r ih =>
    simp only [List.replicate_succ, pack, ih]
    change 2 ^ width * (x * ones width r) + x = x * (2 ^ width * ones width r + 1)
    ring

theorem pack_testBit (width : ℕ) (xs : List ℕ)
    (hbounded : ∀ x ∈ xs, x < 2 ^ width) (i j : ℕ) (hj : j < width) :
    (pack width xs).testBit (width * i + j) = (xs[i]?.getD 0).testBit j := by
  induction xs generalizing i with
  | nil => simp [pack]
  | cons x xs ih =>
    have hx := hbounded x (by simp)
    cases i with
    | zero =>
      simp only [pack, Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero, Option.getD_some,
        Nat.testBit_two_pow_mul_add _ hx, if_pos hj]
    | succ i =>
      have hpos : ¬ width * (i + 1) + j < width := by rw [Nat.mul_succ]; omega
      have hsub : width * (i + 1) + j - width = width * i + j := by rw [Nat.mul_succ]; omega
      simp only [pack, List.getElem?_cons_succ, Nat.testBit_two_pow_mul_add _ hx, if_neg hpos, hsub]
      exact ih (fun a ha => hbounded a (List.mem_cons_of_mem _ ha)) i

private theorem pack_congr₂ (width : ℕ) (hw : 0 < width) (xs ys : List ℕ)
    (hl : xs.length = ys.length) (op : ℕ → ℕ → ℕ) (bitop : Bool → Bool → Bool)
    (hzero : bitop false false = false)
    (hbit : ∀ a b i, (op a b).testBit i = bitop (a.testBit i) (b.testBit i))
    (hx : ∀ x ∈ xs, x < 2 ^ width) (hy : ∀ y ∈ ys, y < 2 ^ width)
    (hxy : ∀ x ∈ xs.zipWith op ys, x < 2 ^ width) :
    op (pack width xs) (pack width ys) = pack width (xs.zipWith op ys) := by
  apply Nat.eq_of_testBit_eq
  intro k
  let i := k / width
  let j := k % width
  have hj : j < width := Nat.mod_lt _ hw
  have hk : k = width * i + j := by
    dsimp [i, j]
    rw [Nat.add_comm, Nat.mod_add_div]
  rw [hk, hbit, pack_testBit _ _ hx i j hj, pack_testBit _ _ hy i j hj,
    pack_testBit _ _ hxy i j hj]
  by_cases hi : i < xs.length
  · have hi' : i < ys.length := hl ▸ hi
    simp only [List.getElem?_zipWith, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      Option.map₂_some_some, Option.getD_some, hbit]
  · have hi' : ys.length ≤ i := hl ▸ Nat.le_of_not_gt hi
    simp only [List.getElem?_zipWith, List.getElem?_eq_none (Nat.le_of_not_gt hi),
      List.getElem?_eq_none hi', Option.map₂_none_left, Option.getD_none, Nat.zero_testBit, hzero]

private theorem mem_zip_values {α β γ : Type*} {op : α → β → γ}
    {xs : List α} {ys : List β} {v : γ} (h : v ∈ xs.zipWith op ys) :
    ∃ x ∈ xs, ∃ y ∈ ys, v = op x y := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rcases List.mem_cons.mp h with he | hm
      · exact ⟨x, by simp, y, by simp, he⟩
      · obtain ⟨u, hu, t, ht, he⟩ := ih hm
        exact ⟨u, List.mem_cons_of_mem _ hu, t, List.mem_cons_of_mem _ ht, he⟩

theorem pack_and (width : ℕ) (hw : 0 < width) (xs ys : List ℕ)
    (hl : xs.length = ys.length) (hx : ∀ x ∈ xs, x < 2 ^ width)
    (hy : ∀ x ∈ ys, x < 2 ^ width) :
    pack width xs &&& pack width ys = pack width (xs.zipWith (· &&& ·) ys) := by
  apply pack_congr₂ width hw xs ys hl (· &&& ·) (· && ·) rfl Nat.testBit_and hx hy
  intro a ha
  obtain ⟨x, hx', y, hy', rfl⟩ := mem_zip_values ha
  exact Nat.and_lt_two_pow x (hy y hy')

theorem pack_xor (width : ℕ) (hw : 0 < width) (xs ys : List ℕ)
    (hl : xs.length = ys.length) (hx : ∀ x ∈ xs, x < 2 ^ width)
    (hy : ∀ x ∈ ys, x < 2 ^ width) :
    pack width xs ^^^ pack width ys = pack width (xs.zipWith (· ^^^ ·) ys) := by
  apply pack_congr₂ width hw xs ys hl (· ^^^ ·) Bool.xor rfl Nat.testBit_xor hx hy
  intro a ha
  obtain ⟨x, hx', y, hy', rfl⟩ := mem_zip_values ha
  exact Nat.xor_lt_two_pow (hx x hx') (hy y hy')

private theorem pack_add_same (width x y : ℕ) (xs ys : List ℕ) :
    pack width (x :: xs) + pack width (y :: ys) =
    2 ^ width * (pack width xs + pack width ys) + (x + y) := by
  simp only [pack]
  ring

theorem pack_add (width : ℕ) (xs ys : List ℕ) (hl : xs.length = ys.length) :
    pack width xs + pack width ys = pack width (xs.zipWith (· + ·) ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all [pack]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have h := ih ys (by simpa using hl)
      rw [pack_add_same, h]
      rfl

private theorem pack_sub_add (width : ℕ) {xs ys : List ℕ} (h : List.Forall₂ (· ≥ ·) xs ys) :
    pack width (xs.zipWith (· - ·) ys) + pack width ys = pack width xs := by
  induction h with
  | nil => simp [pack]
  | cons hxy hrest ih =>
    rw [List.zipWith_cons_cons, pack_add_same, ih, Nat.sub_add_cancel hxy]
    rfl

theorem pack_sub (width : ℕ) {xs ys : List ℕ} (h : List.Forall₂ (· ≥ ·) xs ys) :
    pack width xs - pack width ys = pack width (xs.zipWith (· - ·) ys) := by
  have hh := pack_sub_add width h
  omega

private theorem zip_const_left {α β γ : Type*} (x : α) (ys : List β) (op : α → β → γ) :
    (List.replicate ys.length x).zipWith op ys = ys.map (op x) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.map_cons, ih]

private theorem zip_const_right {α β γ : Type*} (xs : List α) (y : β) (op : α → β → γ) :
    xs.zipWith op (List.replicate xs.length y) = xs.map (fun x => op x y) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.map_cons, ih]

private theorem pack_add_const (r : ℕ) (xs : List ℕ) (u : ℕ) :
    pack r xs + pack r (List.replicate xs.length u) = pack r (xs.map (· + u)) := by
  rw [pack_add _ _ _ (by simp), zip_const_right]

private theorem pack_sub_const (r : ℕ) (xs : List ℕ) (u : ℕ) (h : ∀ x ∈ xs, u ≤ x) :
    pack r xs - pack r (List.replicate xs.length u) = pack r (xs.map (· - u)) := by
  have hp : List.Forall₂ (· ≥ ·) xs (List.replicate xs.length u) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      exact .cons (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
  rw [pack_sub _ hp, zip_const_right]

private theorem highBit_lt (width : ℕ) (hw : 0 < width) : 2 ^ (width - 1) < 2 ^ width :=
  Nat.pow_lt_pow_right (by decide) (by omega)

private theorem width_double (width : ℕ) (hw : 0 < width) :
    2 ^ width = 2 * 2 ^ (width - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel hw]

private theorem isolate_guard (s a : ℕ) :
    (a ^^^ 2 ^ s) &&& 2 ^ s = if a.testBit s then 0 else 2 ^ s := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : s = i
  · subst i
    cases ha : a.testBit s <;> simp [ha, Nat.testBit_two_pow_self]
  · cases ha : a.testBit s <;> simp [ha, Nat.testBit_two_pow_of_ne hi]

private theorem packed_isolate_guard (width : ℕ) (hw : 0 < width) (xs : List ℕ)
    (hx : ∀ a ∈ xs, a < 2 ^ width) :
    ((pack width xs ^^^ guards width xs.length) &&& guards width xs.length) =
      pack width (xs.map fun x => if x.testBit (width - 1) then 0 else 2 ^ (width - 1)) := by
  let H := 2 ^ (width - 1)
  have hH : H < 2 ^ width := highBit_lt width hw
  have hr : ∀ y ∈ List.replicate xs.length H, y < 2 ^ width := by
    simpa using fun _ => hH
  have hxor : ∀ z ∈ xs.map (fun x => x ^^^ H), z < 2 ^ width := by
    intro a ha
    obtain ⟨x, h, rfl⟩ := List.mem_map.mp ha
    exact Nat.xor_lt_two_pow (hx x h) hH
  change (pack width xs ^^^ pack width (List.replicate xs.length H)) &&&
      pack width (List.replicate xs.length H) = _
  rw [pack_xor width hw _ _ (by simp) hx hr, zip_const_right]
  rw [pack_and width hw _ _ (by simp) hxor hr]
  rw [show xs.length = (xs.map (· ^^^ H)).length by simp, zip_const_right, List.map_map]
  apply congrArg (pack width)
  apply List.map_congr_left
  intro x _
  exact isolate_guard _ _

private theorem bound_diff (s query branch care : ℕ) (hc : care < 2 ^ s) :
    (query ^^^ branch) &&& care < 2 ^ s := Nat.and_lt_two_pow _ hc

/-- The arithmetic produces one guard bit for precisely the rows whose
cared-for bits match. The subtraction is fieldwise because the guards
prevent a borrow across a field boundary. -/
theorem match_mask (width query : ℕ) (bs cs : List ℕ) (hw : 0 < width)
    (hl : bs.length = cs.length) (hq : query < 2 ^ (width - 1))
    (hb : ∀ b ∈ bs, b < 2 ^ (width - 1)) (hc : ∀ c ∈ cs, c < 2 ^ (width - 1)) :
    let g := guards width bs.length
    let rep := ones width bs.length
    let e := ((query * rep) ^^^ pack width bs) &&& pack width cs
    (((e + g) - rep) ^^^ g) &&& g =
      pack width (bs.zipWith (fun b c => if rowMatches query b c then 2 ^ (width - 1) else 0) cs) := by
  let H := 2 ^ (width - 1)
  let f := fun b c => (query ^^^ b) &&& c
  let diffs := bs.zipWith f cs
  have hdiff : ∀ u ∈ diffs, u < H := by
    intro u hu
    obtain ⟨b, _, c, hh, rfl⟩ := mem_zip_values hu
    exact bound_diff _ _ _ _ (hc c hh)
  have hH : H < 2 ^ width := highBit_lt width hw
  have hlen : diffs.length = bs.length := by simp [diffs, hl]
  have hdbl : 2 ^ width = 2 * H := width_double width hw
  have hfull : (query * ones width bs.length ^^^ pack width bs) &&& pack width cs = pack width diffs := by
    rw [← pack_replicate, pack_xor width hw _ _ (by simp)]
    · rw [zip_const_left, pack_and width hw _ _ (by simpa using hl)]
      · rw [List.zipWith_map_left]
      · intro z hz
        obtain ⟨b, hh, rfl⟩ := List.mem_map.mp hz
        exact (Nat.xor_lt_two_pow hq (hb b hh)).trans hH
      · exact fun z hz => (hc z hz).trans hH
    · simp only [List.mem_replicate]
      intro z hz
      exact hz.2 ▸ hq.trans hH
    · exact fun z hz => (hb z hz).trans hH
  have hguard : pack width diffs + guards width bs.length =
      pack width (diffs.map (· + H)) := by
    rw [← hlen]
    exact pack_add_const width diffs H
  have hsub : pack width (diffs.map (· + H)) - ones width bs.length =
      pack width (diffs.map (fun u => u + H - 1)) := by
    rw [← hlen]
    have hlength : (diffs.map (· + H)).length = diffs.length := by simp
    unfold ones
    rw [← hlength, pack_sub_const]
    · simp only [List.map_map, Function.comp_def]
    · intro z hz
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
      have hpos : 0 < H := by dsimp [H]; positivity
      omega
  have hbound : ∀ u ∈ diffs.map (fun u => u + H - 1), u < 2 ^ width := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    have hx' := hdiff x hx
    rw [hdbl]
    omega
  have hflag (u : ℕ) (hu : u < H) :
      (if (u + H - 1).testBit (width - 1) then 0 else H) = if u = 0 then H else 0 := by
    by_cases hz : u = 0
    · subst u
      simp [H]
    · have eq : u + H - 1 = 2 ^ (width - 1) + (u - 1) := by omega
      rw [eq, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (show u - 1 < H by omega)]
      simp [hz]
  dsimp only
  rw [hfull, hguard, hsub]
  have hlen' : (diffs.map (fun u => u + H - 1)).length = bs.length := by simp [hlen]
  rw [← hlen', packed_isolate_guard width hw _ hbound, List.map_map]
  simp only [Function.comp_def]
  have hmap : List.map (fun x => if (x + H - 1).testBit (width - 1) then 0 else H) diffs =
      List.map (fun x => if x = 0 then H else 0) diffs :=
    List.map_congr_left fun u hu => hflag u (hdiff u hu)
  rw [hmap]
  simp [diffs, f, H, rowMatches, List.map_zipWith] <;> rfl

/-- The comparison mask is valid before any sortedness assumption.
Each row has its guard bit set exactly when that row is below the query. -/
theorem rank_mask (width query : ℕ) (xs : List ℕ) (hw : 0 < width)
    (hq : query < 2 ^ (width - 1)) (hx : ∀ x ∈ xs, x < 2 ^ (width - 1)) :
    let g := guards width xs.length
    let rep := ones width xs.length
    ((((g + pack width xs) - query * rep) ^^^ g) &&& g) =
      pack width (xs.map fun x => if x < query then 2 ^ (width - 1) else 0) := by
  let H := 2 ^ (width - 1)
  let values := xs.map fun u => u + H - query
  have hmul : ∀ u ∈ xs.map (· + H), query ≤ u := by
    intro u hu
    obtain ⟨x, h, rfl⟩ := List.mem_map.mp hu
    omega
  have hraw : guards width xs.length + pack width xs - query * ones width xs.length =
      pack width values := by
    rw [← pack_replicate, Nat.add_comm, guards, pack_add_const]
    rw [show xs.length = (xs.map (· + H)).length by simp, pack_sub_const _ _ _ hmul]
    simp only [values, List.map_map, Function.comp_def]
  have hbound : ∀ u ∈ values, u < 2 ^ width := by
    intro u hu
    obtain ⟨x, h, rfl⟩ := List.mem_map.mp hu
    rw [width_double width hw]
    have h₁ := hx x h
    omega
  have htest (x : ℕ) (h : x < H) :
      (if (x + H - query).testBit (width - 1) then 0 else H) =
        if x < query then H else 0 := by
    by_cases hxq : x < query
    · have hlt : x + H - query < H := by omega
      simp [Nat.testBit_lt_two_pow hlt, hxq]
    · have he : x + H - query = 2 ^ (width - 1) + (x - query) := by omega
      have hlt : x - query < H := by omega
      rw [he, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
      simp [hxq]
  dsimp only
  rw [hraw, show xs.length = values.length by simp [values],
    packed_isolate_guard width hw _ hbound]
  rw [show values = xs.map (fun u => u + H - query) by rfl, List.map_map]
  apply congrArg (pack width)
  exact List.map_congr_left fun x h => htest x (hx x h)

private def flagWord (width : ℕ) (flags : List Bool) : ℕ :=
  pack width (flags.map fun b => if b then 2 ^ (width - 1) else 0)

private theorem flagWord_bound (width : ℕ) (hw : 0 < width) (flags : List Bool) :
    flagWord width flags < 2 ^ (width * flags.length) := by
  unfold flagWord
  have h : ∀ x ∈ flags.map (fun b => if b then 2 ^ (width - 1) else 0), x < 2 ^ width := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    cases b <;> simp [highBit_lt width hw, Nat.two_pow_pos]
  simpa only [List.length_map] using pack_bound width _ h

private theorem flagWord_bit (width : ℕ) (hw : 0 < width) (flags : List Bool) (i j : ℕ)
    (hj : j < width) :
    (flagWord width flags).testBit (width * i + j) =
      ((flags[i]?.getD false) && (decide (j = width - 1))) := by
  unfold flagWord
  rw [pack_testBit]
  · cases hi : flags[i]? with
    | none => simp [List.getElem?_map, hi]
    | some b =>
      cases b <;> simp [List.getElem?_map, hi, Nat.testBit_two_pow, eq_comm]
  · intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    cases b <;> simp [highBit_lt width hw, Nat.two_pow_pos]
  · exact hj

/-- Interpret a word containing only field guards. Zero means that
all flags are clear. A positive answer identifies the last set flag. -/
theorem selectedRow_correct (width : ℕ) (hw : 0 < width) (flags : List Bool) :
    let k := selectedRow width (flagWord width flags)
    k ≤ flags.length ∧ (∀ i, flags[i]? = some true → i < k) ∧
      (0 < k → flags[k - 1]? = some true) := by
  let bits := flagWord width flags
  change selectedRow width bits ≤ flags.length ∧ (∀ i, flags[i]? = some true →
    i < selectedRow width bits) ∧ (0 < selectedRow width bits →
      flags[selectedRow width bits - 1]? = some true)
  by_cases hbits : bits = 0
  · have hk : selectedRow width bits = 0 := if_pos hbits
    rw [hk]
    refine ⟨Nat.zero_le _, ?_, by omega⟩
    intro i hi
    have hh := flagWord_bit width hw flags i (width - 1) (by omega)
    change bits.testBit (width * i + (width - 1)) = _ at hh
    simp [hbits, hi] at hh
  · let i := bits.log2 / width
    let j := bits.log2 % width
    have hj : j < width := Nat.mod_lt _ hw
    have hjoin : width * i + j = bits.log2 := by
      dsimp [i, j]
      rw [Nat.add_comm, Nat.mod_add_div]
    have hmsb := Nat.testBit_log2 hbits
    have hbit := flagWord_bit width hw flags i j hj
    rw [hjoin] at hbit
    change bits.testBit bits.log2 = _ at hbit
    rw [hmsb] at hbit
    have htrue : flags[i]? = some true := by
      cases h : flags[i]? with
      | none => simp [h] at hbit
      | some b =>
        cases b
        · simp [h] at hbit
        · rfl
    have hi : i < flags.length := by
      by_contra! hge
      rw [List.getElem?_eq_none hge] at htrue
      contradiction
    have hk : selectedRow width bits = i + 1 := by simp [selectedRow, hbits, i]
    rw [hk]
    refine ⟨hi, ?_, fun _ => by simpa using htrue⟩
    intro l hl
    by_contra! hli
    have hh := flagWord_bit width hw flags l (width - 1) (by omega)
    have hlt : bits.log2 < width * l + (width - 1) := by
      have hmul := Nat.mul_le_mul_left width hli
      rw [Nat.mul_succ] at hmul
      omega
    have habs : bits.testBit (width * l + (width - 1)) = false :=
      Nat.testBit_lt_two_pow (by
        have := (Nat.log2_lt hbits).mp hlt
        exact this)
    change bits.testBit _ = _ at hh
    simp [habs, hl] at hh

private theorem run_add {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program) (ω : Coins)
    (c : Config w) (a b : ℕ) :
    run junk P ω c (a + b) = run junk P ω (run junk P ω c a) b := by
  simp only [run, Function.iterate_add_apply, Nat.add_comm a b]

set_option maxHeartbeats 850000 in
private theorem finishRows_trace {w : ℕ} (hwords : 0 < w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (P : Program) (base : ℕ) (m : Mem w)
    (widthReg maskReg width mask : ℕ) (hreg0 : widthReg ≠ 0)
    (hwidth : width < 2 ^ w) (hmask : mask < 2 ^ w)
    (hmWidth : m.regs widthReg = .word (BitVec.ofNat w width))
    (hmMask : m.regs maskReg = .word (BitVec.ofNat w mask))
    (hpc : ∀ n, P[base + n]? = (finishRows base widthReg maskReg)[n]?) :
    let f := run junk P ω ⟨base, m, .running⟩ 8
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (selectedRow width mask)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  have h₀ : P[base]? = some (.bnz maskReg (base + 3)) := by
    have h := hpc 0
    rw [Nat.add_zero] at h
    exact h
  have h₁ : P[base + 1]? = some (.const 0 0) := hpc 1
  have h₂ : P[base + 2]? = some .halt := hpc 2
  have h₃ : P[base + 3]? = some (.msb 0 maskReg) := hpc 3
  have h₄ : P[base + 4]? = some (.bin .udiv 0 0 widthReg) := hpc 4
  have h₅ : P[base + 5]? = some (.const 7 1) := hpc 5
  have h₆ : P[base + 6]? = some (.bin .add 0 0 7) := hpc 6
  have h₇ : P[base + 7]? = some .halt := hpc 7
  by_cases h : mask = 0
  · simp [run, Function.iterate_succ_apply', step, h₀, h₁, h₂, h, hmMask, Mem.setReg,
      Function.update, selectedRow, Nat.add_assoc]
  · have hw0 : w ≠ 0 := hwords.ne'
    have hzero : (BitVec.ofNat w mask) ≠ 0 := by
      intro he
      have hz := congrArg BitVec.toNat he
      simp [Nat.mod_eq_of_lt hmask] at hz
      exact h hz
    have hzero' : BitVec.ofNat w mask ≠ BitVec.ofNat w 0 := hzero
    have hnmod : mask % 2 ^ w ≠ 0 := by rwa [Nat.mod_eq_of_lt hmask]
    have hmsb := (Nat.log2_lt h).mpr hmask
    have hfit : mask.log2 < 2 ^ w := hmsb.trans Nat.lt_two_pow_self
    have hdiv : mask.log2 / width < 2 ^ w := (Nat.div_le_self _ _).trans_lt hfit
    have hquot : BitVec.ofNat w mask.log2 / BitVec.ofNat w width =
        BitVec.ofNat w (mask.log2 / width) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit,
        Nat.mod_eq_of_lt hwidth, Nat.mod_eq_of_lt hdiv]
    have hsum : BitVec.ofNat w (mask.log2 / width) + 1 =
        BitVec.ofNat w (mask.log2 / width + 1) := by
      rw [BitVec.ofNat_add]
      rfl
    simp [run, Function.iterate_succ_apply', step, h₀, h₃, h₄, h₅, h₆, h₇, hmWidth, hmMask,
      hreg0, hzero, hzero', hnmod, hw0, Mem.setReg, Function.update, Nat.add_assoc, BinOp.eval, selectedRow, hquot,
      hsum, h, Nat.mod_eq_of_lt hmask]
    exact hsum

private theorem finishRows_correct {w : ℕ} (hwords : 0 < w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (pre : Program) (m : Mem w)
    (widthReg maskReg width mask : ℕ) (hreg0 : widthReg ≠ 0)
    (hwidth : width < 2 ^ w) (hmask : mask < 2 ^ w)
    (hmWidth : m.regs widthReg = .word (BitVec.ofNat w width))
    (hmMask : m.regs maskReg = .word (BitVec.ofNat w mask)) :
    let f := run junk (pre ++ finishRows pre.length widthReg maskReg) ω ⟨pre.length, m, .running⟩ 8
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (selectedRow width mask)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  apply finishRows_trace hwords junk ω _ pre.length m widthReg maskReg width mask
    hreg0 hwidth hmask hmWidth hmMask
  intro n
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private def matchFlags (query : ℕ) (bs cs : List ℕ) : List Bool :=
  bs.zipWith (fun b c => decide (rowMatches query b c)) cs

private def rankFlags (query : ℕ) (xs : List ℕ) : List Bool :=
  xs.map fun x => decide (x < query)

private theorem match_mask_flags (width query : ℕ) (bs cs : List ℕ) (hw : 0 < width)
    (hl : bs.length = cs.length) (hq : query < 2 ^ (width - 1))
    (hb : ∀ b ∈ bs, b < 2 ^ (width - 1)) (hc : ∀ c ∈ cs, c < 2 ^ (width - 1)) :
    let g := guards width bs.length
    let rep := ones width bs.length
    let e := ((query * rep) ^^^ pack width bs) &&& pack width cs
    (((e + g) - rep) ^^^ g) &&& g = flagWord width (matchFlags query bs cs) := by
  simpa [flagWord, matchFlags, List.map_zipWith] using match_mask width query bs cs hw hl hq hb hc

private theorem rank_mask_flags (width query : ℕ) (xs : List ℕ) (hw : 0 < width)
    (hq : query < 2 ^ (width - 1)) (hx : ∀ x ∈ xs, x < 2 ^ (width - 1)) :
    let g := guards width xs.length
    let rep := ones width xs.length
    ((((g + pack width xs) - query * rep) ^^^ g) &&& g) = flagWord width (rankFlags query xs) := by
  simpa [flagWord, rankFlags, List.map_map, Function.comp_def] using rank_mask width query xs hw hq hx

private theorem pack_full_word_bound (w width : ℕ) (xs : List ℕ)
    (hn : width * xs.length ≤ w) (hx : ∀ x ∈ xs, x < 2 ^ width) :
    pack width xs < 2 ^ w :=
  (pack_bound width xs hx).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn)

private theorem guard_ones (width count : ℕ) (hw : 0 < width) :
    ones width count ≤ guards width count := by
  induction count with
  | zero => rfl
  | succ n ih =>
    change 2 ^ width * ones width n + 1 ≤ 2 ^ width * guards width n + 2 ^ (width - 1)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.two_pow_pos _)

private theorem lift_match_mask {w : ℕ} (width query : ℕ) (bs cs : List ℕ) (hw : 0 < width)
    (hfit : width * bs.length ≤ w)
    (hl : bs.length = cs.length) (hq : query < 2 ^ (width - 1))
    (hb : ∀ b ∈ bs, b < 2 ^ (width - 1)) (hc : ∀ c ∈ cs, c < 2 ^ (width - 1)) :
    let word := BitVec.ofNat w
    let g := word (guards width bs.length)
    let rep := word (ones width bs.length)
    let e := ((word query * rep) ^^^ word (pack width bs)) &&& word (pack width cs)
    (((e + g) - rep) ^^^ g) &&& g = word (flagWord width (matchFlags query bs cs)) := by
  have hg := guard_ones width bs.length hw
  have hrep : ones width bs.length < 2 ^ w := by
    apply pack_full_word_bound
    · simpa using hfit
    · intro a ha
      have ha' : a = 1 := (List.mem_replicate.mp ha).2
      rw [ha']
      exact Nat.one_lt_two_pow (by omega)
  dsimp only
  simp only [BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_xor, ← BitVec.ofNat_and,
    ← BitVec.ofNat_add, BitVec.ofNat_sub_ofNat_of_le _ _ hrep
      (hg.trans (Nat.le_add_left _ _))]
  exact congrArg (BitVec.ofNat w) (match_mask_flags width query bs cs hw hl hq hb hc)

private theorem lift_rank_mask {w : ℕ} (width query : ℕ) (xs : List ℕ) (hw : 0 < width)
    (hfit : width * xs.length ≤ w) (hq : query < 2 ^ (width - 1))
    (hx : ∀ x ∈ xs, x < 2 ^ (width - 1)) :
    let word := BitVec.ofNat w
    let g := word (guards width xs.length)
    let rep := word (ones width xs.length)
    ((((g + word (pack width xs)) - word query * rep) ^^^ g) &&& g) =
      word (flagWord width (rankFlags query xs)) := by
  let H := 2 ^ (width - 1)
  have hrep : query * ones width xs.length < 2 ^ w := by
    rw [← pack_replicate]
    apply pack_full_word_bound
    · simpa using hfit
    · intro a ha
      rw [(List.mem_replicate.mp ha).2]
      exact hq.trans (highBit_lt width hw)
  have hg : query * ones width xs.length ≤ guards width xs.length + pack width xs := by
    have he : guards width xs.length = H * ones width xs.length := pack_replicate _ _ _
    rw [he]
    exact (Nat.mul_le_mul_right _ hq.le).trans (Nat.le_add_right _ _)
  dsimp only
  simp only [BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_xor, ← BitVec.ofNat_and,
    ← BitVec.ofNat_add, BitVec.ofNat_sub_ofNat_of_le _ _ hrep hg]
  exact congrArg (BitVec.ofNat w) (rank_mask_flags width query xs hw hq hx)

private theorem filter_prefix_length {α : Type*} (p : α → Bool) (xs : List α) (k : ℕ)
    (hk : k ≤ xs.length)
    (h : ∀ i (hi : i < xs.length), p xs[i] = true ↔ i < k) :
    (xs.filter p).length = k := by
  induction xs generalizing k with
  | nil => exact (Nat.eq_zero_of_le_zero (by simpa using hk)).symm
  | cons x xs ih =>
    have hhead : p x = true ↔ 0 < k := h 0 (by simp)
    have htail (i : ℕ) (hi : i < xs.length) : p xs[i] = true ↔ i < k - 1 := by
      have hh := h (i + 1) (by simpa using hi)
      refine hh.trans ?_
      omega
    cases k with
    | zero =>
      have hf : p x = false := Bool.eq_false_iff.mpr (fun ht => by have := hhead.mp ht; omega)
      simp [hf, ih 0 (Nat.zero_le _) htail]
    | succ k =>
      have ht : p x = true := hhead.mpr (Nat.zero_lt_succ _)
      have hlen : k ≤ xs.length := by simpa using hk
      simp [ht, ih k hlen (by simpa using htail)]

private theorem selectedRank_correct (width query : ℕ) (hw : 0 < width) (xs : List ℕ)
    (hs : xs.Pairwise (· ≤ ·)) :
    selectedRow width (flagWord width (rankFlags query xs)) =
      (xs.filter fun x => decide (x < query)).length := by
  let flags := rankFlags query xs
  let k := selectedRow width (flagWord width flags)
  have hlen : flags.length = xs.length := by simp [flags, rankFlags]
  obtain ⟨hle, hpref, hlast⟩ := selectedRow_correct width hw flags
  change k ≤ flags.length at hle
  change ∀ i, flags[i]? = some true → i < k at hpref
  change 0 < k → flags[k - 1]? = some true at hlast
  have hkl : k ≤ xs.length := hlen ▸ hle
  have hiff (i : ℕ) (hi : i < xs.length) : flags[i]? = some true ↔ xs[i] < query := by
    simp [flags, rankFlags, List.getElem?_map, List.getElem?_eq_getElem hi]
  symm
  apply filter_prefix_length _ _ _ hkl
  intro i hi
  simp only [decide_eq_true_eq]
  constructor
  · exact fun h => hpref i ((hiff i hi).mpr h)
  · intro hki
    have hkpos : 0 < k := by omega
    have hlastValid : k - 1 < xs.length := by omega
    have hlastKey := (hiff (k - 1) hlastValid).mp (hlast hkpos)
    by_cases hil : i = k - 1
    · subst i
      exact hlastKey
    · have hi' : i < k - 1 := by omega
      have hordered := (List.pairwise_iff_getElem.mp hs) i (k - 1) hi hlastValid hi'
      exact hordered.trans_lt hlastKey

set_option maxHeartbeats 1000000 in
/-- The actual instruction trace computes the strict rank in a sorted
packed array, including empty arrays and repeated field values. -/
theorem rankRows_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width query : ℕ) (xs : List ℕ)
    (hw : 0 < width) (hword : width ≤ w) (hfit : width * xs.length ≤ w)
    (hq : query < 2 ^ (width - 1)) (hx : ∀ x ∈ xs, x < 2 ^ (width - 1))
    (hs : xs.Pairwise (· ≤ ·)) :
    let start := ((((m.setReg 0 (.word (BitVec.ofNat w query))).setReg 1
      (.word (BitVec.ofNat w (pack width xs)))).setReg 2
      (.word (BitVec.ofNat w (ones width xs.length)))).setReg 3
      (.word (BitVec.ofNat w (guards width xs.length)))).setReg 4
      (.word (BitVec.ofNat w width))
    let f := run junk rankRows ω ⟨0, start, .running⟩ 13
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (xs.filter fun key =>
      decide (key < query)).length) ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro start f
  let word := BitVec.ofNat w
  let g := word (guards width xs.length)
  let rep := word (ones width xs.length)
  let xpack := word (pack width xs)
  let mask := flagWord width (rankFlags query xs)
  let prefixResult := (start.setReg 6 (.word (word query * rep))).setReg 7 (.word (g + xpack))
  let ready := prefixResult.setReg 6 (.word (word mask))
  have hconv : ((((g + xpack) - word query * rep) ^^^ g) &&& g) = word mask :=
    lift_rank_mask width query xs hw hfit hq hx
  have hbefore : run junk rankRows ω ⟨0, start, .running⟩ 5 = ⟨5, ready, .running⟩ := by
    dsimp only [word, g, rep, xpack] at hconv
    simp [run, Function.iterate_succ_apply', step, rankRows, rankRowsBody, ready, prefixResult, start, word, g, rep, xpack,
      Mem.setReg, Function.update, BinOp.eval, hconv]
  have hwidth : width < 2 ^ w := hword.trans_lt Nat.lt_two_pow_self
  have hmask : mask < 2 ^ w := by
    have hb := flagWord_bound width hw (rankFlags query xs)
    simp only [rankFlags, List.length_map] at hb
    exact hb.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hfit)
  have hregwidth : ready.regs 4 = .word (word width) := by
    simp [ready, prefixResult, start, word, g, rep, xpack, Mem.setReg, Function.update]
  have hregmask : ready.regs 6 = .word (word mask) := by simp [ready, prefixResult, Mem.setReg, Function.update]
  have hfinish := finishRows_correct (hw.trans_le hword) junk ω rankRowsBody ready 4 6 width mask
    (by decide) hwidth hmask hregwidth hregmask
  have hs' : selectedRow width mask = (xs.filter fun key => decide (key < query)).length :=
    selectedRank_correct width query hw xs hs
  have hf : f = run junk (rankRowsBody ++ finishRows rankRowsBody.length 4 6) ω
      ⟨rankRowsBody.length, ready, .running⟩ 8 := by
    change run junk rankRows ω ⟨0, start, .running⟩ 13 = _
    rw [show 13 = 5 + 8 by decide, run_add, hbefore]
    rfl
  rw [hf]
  exact ⟨hfinish.1, hfinish.2.1.trans (congrArg (fun x => Val.word (word x)) hs'),
    hfinish.2.2.1, hfinish.2.2.2.1, hfinish.2.2.2.2⟩

private theorem matchFlag_iff (query : ℕ) (bs cs : List ℕ) (i : ℕ) :
    (matchFlags query bs cs)[i]? = some true ↔ rowMatchesAt query bs cs i := by
  unfold matchFlags rowMatchesAt
  rw [List.getElem?_zipWith_eq_some]
  constructor
  · rintro ⟨b, c, hb, hc, he⟩
    exact ⟨b, c, hb, hc, of_decide_eq_true he⟩
  · rintro ⟨b, c, hb, hc, h⟩
    exact ⟨b, c, hb, hc, decide_eq_true h⟩

set_option maxHeartbeats 1100000 in
/-- Match all stored rows in one word. If the row masks encode the
paths of a compressed binary trie, this supplies its matching query.
The program also handles tables with zero or several matching rows. -/
theorem matchRows_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width query : ℕ) (branches cares : List ℕ)
    (hw : 0 < width) (hword : width ≤ w) (hfit : width * branches.length ≤ w)
    (hl : branches.length = cares.length) (hq : query < 2 ^ (width - 1))
    (hb : ∀ b ∈ branches, b < 2 ^ (width - 1)) (hc : ∀ c ∈ cares, c < 2 ^ (width - 1)) :
    let start := (((((m.setReg 0 (.word (BitVec.ofNat w query))).setReg 1
      (.word (BitVec.ofNat w (pack width branches)))).setReg 2
      (.word (BitVec.ofNat w (pack width cares)))).setReg 3
      (.word (BitVec.ofNat w (ones width branches.length)))).setReg 4
      (.word (BitVec.ofNat w (guards width branches.length)))).setReg 5
      (.word (BitVec.ofNat w width))
    let f := run junk matchRows ω ⟨0, start, .running⟩ 15
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ k ≤ branches.length, f.mem.regs 0 = .word (BitVec.ofNat w k) ∧
        (∀ i, rowMatchesAt query branches cares i → i < k) ∧
        (0 < k → rowMatchesAt query branches cares (k - 1)) := by
  intro start f
  let word := BitVec.ofNat w
  let g := word (guards width branches.length)
  let rep := word (ones width branches.length)
  let bpack := word (pack width branches)
  let cpack := word (pack width cares)
  let flags := matchFlags query branches cares
  let mask := flagWord width flags
  let ready := start.setReg 6 (.word (word mask))
  have hconv : (((((word query * rep ^^^ bpack) &&& cpack) + g) - rep) ^^^ g) &&& g = word mask :=
    lift_match_mask width query branches cares hw hfit hl hq hb hc
  have hbefore : run junk matchRows ω ⟨0, start, .running⟩ 7 = ⟨7, ready, .running⟩ := by
    dsimp only [word, g, rep, bpack, cpack] at hconv
    simp [run, Function.iterate_succ_apply', step, matchRows, matchRowsBody, ready, start, word, g, rep, bpack, cpack,
      Mem.setReg, Function.update, BinOp.eval, hconv]
  have hwidth : width < 2 ^ w := hword.trans_lt Nat.lt_two_pow_self
  have hflen : flags.length = branches.length := by simp [flags, matchFlags, hl]
  have hmask : mask < 2 ^ w := by
    have hm := flagWord_bound width hw flags
    rw [hflen] at hm
    exact hm.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hfit)
  have hregwidth : ready.regs 5 = .word (word width) := by
    simp [ready, start, word, g, rep, bpack, cpack, Mem.setReg, Function.update]
  have hregmask : ready.regs 6 = .word (word mask) := by simp [ready, Mem.setReg, Function.update]
  have hfinish := finishRows_correct (hw.trans_le hword) junk ω matchRowsBody ready 5 6 width mask
    (by decide) hwidth hmask hregwidth hregmask
  obtain ⟨hsize, hmax, hchosen⟩ := selectedRow_correct width hw flags
  have hf : f = run junk (matchRowsBody ++ finishRows matchRowsBody.length 5 6) ω
      ⟨matchRowsBody.length, ready, .running⟩ 8 := by
    change run junk matchRows ω ⟨0, start, .running⟩ 15 = _
    rw [show 15 = 7 + 8 by decide, run_add, hbefore]
    rfl
  rw [hf]
  refine ⟨hfinish.1, hfinish.2.2.1, hfinish.2.2.2.1, hfinish.2.2.2.2,
    selectedRow width mask, hflen ▸ hsize, hfinish.2.1, ?_, ?_⟩
  · intro i h
    exact hmax i ((matchFlag_iff query branches cares i).mpr h)
  · intro h
    exact (matchFlag_iff query branches cares (selectedRow width mask - 1)).mp (hchosen h)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionTrie

theorem agreeAbove.symm {a b p : ℕ} (h : agreeAbove a b p) : agreeAbove b a p :=
  fun i hi => (h i hi).symm

theorem agreeAbove.trans {a b c p : ℕ} (ha : agreeAbove a b p) (hb : agreeAbove b c p) :
    agreeAbove a c p := fun i hi => (ha i hi).trans (hb i hi)

private theorem xor_ne_zero {a b : ℕ} (h : a ≠ b) : a ^^^ b ≠ 0 := by
  intro he
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  have hbit := congrArg (fun v : ℕ => v.testBit i) he
  simp only [Nat.testBit_xor, Nat.zero_testBit] at hbit
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem branchBit_symm (a b : ℕ) : branchBit a b = branchBit b a := by
  unfold branchBit
  rw [Nat.xor_comm]

theorem differ_at_branch {a b : ℕ} (h : a ≠ b) :
    a.testBit (branchBit a b) ≠ b.testBit (branchBit a b) := by
  have hbit := Nat.testBit_log2 (xor_ne_zero h)
  change (a ^^^ b).testBit (branchBit a b) = true at hbit
  intro he
  rw [Nat.testBit_xor, he] at hbit
  simp at hbit

theorem agree_above_branch (a b : ℕ) : agreeAbove a b (branchBit a b) := by
  intro i hi
  have hn : a ^^^ b < 2 ^ i :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hi)
  have hbit := Nat.testBit_lt_two_pow hn
  rw [Nat.testBit_xor] at hbit
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem branchBit_eq {a b j : ℕ} (ha : agreeAbove a b j) (hd : a.testBit j ≠ b.testBit j) :
    branchBit a b = j := by
  have hne : a ≠ b := fun he => hd (he ▸ rfl)
  have hb := differ_at_branch hne
  apply le_antisymm
  · by_contra! htop
    exact hb (ha _ htop)
  · by_contra! hlow
    exact hd (agree_above_branch _ _ _ hlow)

/-- Comparison is decided by the highest differing bit. -/
theorem branch_bits_of_lt {a b : ℕ} (h : a < b) :
    a.testBit (branchBit a b) = false ∧ b.testBit (branchBit a b) = true := by
  have hd := differ_at_branch h.ne
  have ha := agree_above_branch a b
  cases ha' : a.testBit (branchBit a b) <;> cases hb' : b.testBit (branchBit a b)
  · exact False.elim (hd (ha'.trans hb'.symm))
  · exact ⟨rfl, rfl⟩
  · exact False.elim ((Nat.not_lt_of_ge h.le) (Nat.lt_of_testBit _ hb' ha' ha.symm))
  · exact False.elim (hd (ha'.trans hb'.symm))

/-- There is at most one row for a query. Two distinct keys take
opposite directions at their shared branch. -/
theorem matches_unique {keys : Finset ℕ} {query a b : ℕ}
    (ha : Matches keys query a) (hb : Matches keys query b) : a = b := by
  by_contra hn
  have h₁ := ha.2 b hb.1 (fun he => hn he.symm)
  have h₂ := hb.2 a ha.1 hn
  rw [branchBit_symm b a] at h₂
  exact differ_at_branch hn (h₁.symm.trans h₂)

/-- The key of least XOR distance from the query follows all of the
query's branches. This proves existence without any machine assumption. -/
theorem exists_match (keys : Finset ℕ) (hkeys : keys.Nonempty) (query : ℕ) :
    ∃ key, Matches keys query key := by
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image keys (fun key => query ^^^ key) hkeys
  refine ⟨y, hy, ?_⟩
  intro z hz hzy
  let j := branchBit y z
  have hdiff : y.testBit j ≠ z.testBit j := differ_at_branch hzy.symm
  have ha : agreeAbove y z j := agree_above_branch _ _
  by_contra hno
  change query.testBit j ≠ y.testBit j at hno
  have hqz : query.testBit j = z.testBit j := by
    cases hq : query.testBit j <;> cases hy' : y.testBit j <;> cases hz' : z.testBit j <;> simp_all
  have hsmall : (query ^^^ z).testBit j = false := by simp [Nat.testBit_xor, hqz]
  have hlarge : (query ^^^ y).testBit j = true := by
    rw [Nat.testBit_xor]
    cases hq : query.testBit j <;> cases hy' : y.testBit j <;> simp_all
  have hbetter : query ^^^ z < query ^^^ y := by
    apply Nat.lt_of_testBit j hsmall hlarge
    intro i hi
    simp only [Nat.testBit_xor, ha i hi]
  exact (Nat.not_lt_of_ge (hmin z hz)) hbetter

/-- If a nearby witness shares the query's prefix above a bit, the
matched key shares that prefix as well. -/
private theorem match_agreesAbove_witness {keys : Finset ℕ} {query key witness j : ℕ}
    (hm : Matches keys query key) (hmem : witness ∈ keys) (hnear : agreeAbove query witness j) :
    agreeAbove key witness j := by
  by_cases he : key = witness
  · subst witness
    exact fun _ _ => rfl
  · intro i hi
    by_contra hbit
    have ht : j < branchBit key witness := by
      by_contra! hle
      exact hbit (agree_above_branch _ _ i (hle.trans_lt hi))
    have hmatched := hm.2 witness hmem (fun e => he e.symm)
    exact differ_at_branch he (hmatched.symm.trans (hnear _ ht))

/-- At the first discrepancy between a query and its matched key, all
keys with the same higher prefix take the matched key's direction. -/
private theorem block_direction {keys : Finset ℕ} {query y z : ℕ}
    (hy : Matches keys query y) (hz : z ∈ keys) (hneq : query ≠ y)
    (hpr : agreeAbove y z (branchBit query y)) :
    y.testBit (branchBit query y) = z.testBit (branchBit query y) := by
  by_contra hbit
  have he : y ≠ z := fun he => hbit (he ▸ rfl)
  have hbranch := branchBit_eq hpr hbit
  exact differ_at_branch hneq (hbranch ▸ hy.2 z hz he.symm)

/-- Restricting a row's branch tests to positions above the pivot
recognizes exactly the keys in the selected prefix block. -/
theorem agreesAbove_iff_cared_bits {keys : Finset ℕ} {first key pivot : ℕ}
    (hf : first ∈ keys) (hk : key ∈ keys) :
    agreeAbove first key pivot ↔
      ∀ bit, pivot < bit → Cares keys key bit → first.testBit bit = key.testBit bit := by
  constructor
  · exact fun h bit hbit _ => h bit hbit
  · intro h bit hbit
    by_cases hb : branchBit first key < bit
    · exact agree_above_branch first key bit hb
    · by_cases he : first = key
      · rw [he]
      · have hbranch : pivot < branchBit first key :=
          hbit.trans_le (Nat.le_of_not_gt hb)
        have hcare : Cares keys key (branchBit first key) :=
          ⟨first, hf, he, branchBit_symm key first⟩
        exact (differ_at_branch he (h _ hbranch hcare)).elim

/-- In the selected prefix block every old row leaves the new branching
position uncared-for. A selective care-bit insertion can therefore XOR
the bitmask without clearing an old test. -/
theorem old_block_care_clear {keys : Finset ℕ} {query first key : ℕ}
    (hfirst : Matches keys query first) (hne : query ≠ first)
    (hprefix : agreeAbove first key (branchBit query first))
    (hk : key ∈ keys) : ¬ Cares keys key (branchBit query first) := by
  rintro ⟨other, ho, hne', hbranch⟩
  have hother := hprefix.trans (hbranch ▸ agree_above_branch key other)
  have hb := (block_direction hfirst hk hne hprefix).symm.trans
    (block_direction hfirst ho hne hother)
  exact differ_at_branch (Ne.symm hne') (hbranch.symm ▸ hb)

private theorem clearBelow_bits (x j i : ℕ) :
    (clearBelow x j).testBit i = if i < j then false else x.testBit i := by
  unfold clearBelow
  rw [Nat.testBit_shiftLeft]
  by_cases hi : i < j
  · simp [hi, show ¬ j ≤ i from by omega]
  · have hij : j ≤ i := by omega
    simp [hi, hij, Nat.add_sub_of_le hij]

private theorem setBelow_bits (x j i : ℕ) :
    (setBelow x j).testBit i = if i < j then true else x.testBit i := by
  by_cases hi : i < j <;> simp [setBelow, Nat.testBit_or, hi]

private theorem between_agreeAbove {a b z j : ℕ} (hab : agreeAbove a b j) (haz : a < z)
    (hzb : z < b) : agreeAbove a z j := by
  by_contra h
  have hj : j < branchBit a z := by
    by_contra! he
    exact h fun i hi => agree_above_branch a z i (he.trans_lt hi)
  obtain ⟨ha, hz⟩ := branch_bits_of_lt haz
  have hbad : b.testBit (branchBit a z) = false := (hab _ hj).symm.trans ha
  have hhigh : agreeAbove b z (branchBit a z) := by
    intro i hi
    exact (hab i (hj.trans hi)).symm.trans (agree_above_branch _ _ i hi)
  exact (Nat.not_lt_of_ge hzb.le) (Nat.lt_of_testBit _ hbad hz hhigh)

private theorem same_block_diff_lt {a b j : ℕ} (hne : a ≠ b) (hpr : agreeAbove a b j)
    (hbit : a.testBit j = b.testBit j) : branchBit a b < j := by
  by_contra! hge
  by_cases he : branchBit a b = j
  · exact differ_at_branch hne (he.symm ▸ hbit)
  · exact differ_at_branch hne (hpr _ (lt_of_le_of_ne hge (fun e => he e.symm)))

/-- Clearing the bits below the first discrepancy and matching again
returns the strict successor when the original match was larger. -/
theorem successor_from_matching {keys : Finset ℕ} {query first answer : ℕ}
    (hfirst : Matches keys query first) (hlt : query < first)
    (hanswer : Matches keys (clearBelow query (branchBit query first)) answer) :
    query < answer ∧ answer ∈ keys ∧ ∀ z ∈ keys, query < z → answer ≤ z := by
  let j := branchBit query first
  let q := clearBelow query j
  have hqx : agreeAbove q query j := by
    intro i hi
    simp [q, clearBelow_bits, Nat.not_lt_of_ge hi.le]
  have hxf : agreeAbove query first j := agree_above_branch _ _
  have haf : agreeAbove answer first j :=
    match_agreesAbove_witness hanswer hfirst.1 (hqx.trans hxf)
  have hxa : agreeAbove query answer j := hxf.trans haf.symm
  obtain ⟨hxb, hfb⟩ := branch_bits_of_lt hlt
  have hab : answer.testBit j = true :=
    (block_direction hfirst hanswer.1 hlt.ne haf.symm).symm.trans hfb
  have hxlt : query < answer := Nat.lt_of_testBit j hxb hab hxa
  refine ⟨hxlt, hanswer.1, ?_⟩
  intro z hz hxz
  by_contra! hza
  have hxz' := between_agreeAbove hxa hxz hza
  have hfz := hxf.symm.trans hxz'
  have hza' : agreeAbove z answer j := hfz.symm.trans haf.symm
  have hzb : z.testBit j = true := (block_direction hfirst hz hlt.ne hfz).symm.trans hfb
  have hdiff := same_block_diff_lt hza.ne hza' (hzb.trans hab.symm)
  have hb := (branch_bits_of_lt hza).2
  rw [branchBit_symm] at hb hdiff
  have hq : q.testBit (branchBit answer z) = false := by simp [q, clearBelow_bits, hdiff]
  have hmatch := hanswer.2 z hz hza.ne
  change q.testBit (branchBit answer z) = answer.testBit (branchBit answer z) at hmatch
  rw [hq, hb] at hmatch
  contradiction

/-- Setting the bits below the first discrepancy and matching again
returns the strict predecessor when the original match was smaller. -/
theorem predecessor_from_matching {keys : Finset ℕ} {query first answer : ℕ}
    (hfirst : Matches keys query first) (hlt : first < query)
    (hanswer : Matches keys (setBelow query (branchBit query first)) answer) :
    answer < query ∧ answer ∈ keys ∧ ∀ z ∈ keys, z < query → z ≤ answer := by
  let j := branchBit query first
  let q := setBelow query j
  have hqx : agreeAbove q query j := by
    intro i hi
    simp [q, setBelow_bits, Nat.not_lt_of_ge hi.le]
  have hxf : agreeAbove query first j := agree_above_branch _ _
  have haf : agreeAbove answer first j :=
    match_agreesAbove_witness hanswer hfirst.1 (hqx.trans hxf)
  have hax : agreeAbove answer query j := haf.trans hxf.symm
  obtain ⟨hfb, hxb⟩ := branch_bits_of_lt hlt
  rw [branchBit_symm first query] at hfb hxb
  have hab : answer.testBit j = false :=
    (block_direction hfirst hanswer.1 (fun e => hlt.ne e.symm) haf.symm).symm.trans hfb
  have halt : answer < query := Nat.lt_of_testBit j hab hxb hax
  refine ⟨halt, hanswer.1, ?_⟩
  intro z hz hzx
  by_contra! haz
  have haz' := between_agreeAbove hax haz hzx
  have hfz := haf.symm.trans haz'
  have hzb : z.testBit j = false := (block_direction hfirst hz (fun e => hlt.ne e.symm) hfz).symm.trans hfb
  have hdiff := same_block_diff_lt haz.ne haz' (hab.trans hzb.symm)
  have hb := (branch_bits_of_lt haz).1
  have hq : q.testBit (branchBit answer z) = true := by simp [q, setBelow_bits, hdiff]
  have hmatch := hanswer.2 z hz (fun e => haz.ne e.symm)
  change q.testBit (branchBit answer z) = answer.testBit (branchBit answer z) at hmatch
  rw [hq, hb] at hmatch
  contradiction

open Classical in
private theorem changed_branch {keys : Finset ℕ} {query first key : ℕ}
    (hfirst : Matches keys query first) (hq : query ∉ keys) (hk : key ∈ keys) :
    let j := branchBit query first
    if agreeAbove first key j then branchBit key query = j
    else j < branchBit key first ∧ branchBit key query = branchBit key first := by
  classical
  let j := branchBit query first
  have hqf : query ≠ first := fun e => hq (e.symm ▸ hfirst.1)
  have hqk : query ≠ key := fun e => hq (e.symm ▸ hk)
  have hPrefix : agreeAbove query first j := agree_above_branch _ _
  change (if agreeAbove first key j then branchBit key query = j
    else j < branchBit key first ∧ branchBit key query = branchBit key first)
  by_cases hsame : agreeAbove first key j
  · rw [if_pos hsame]
    have hbit := block_direction hfirst hk hqf hsame
    apply branchBit_eq (hsame.symm.trans hPrefix.symm)
    intro he
    exact differ_at_branch hqf (he.symm.trans hbit.symm)
  · rw [if_neg hsame]
    have hj : j < branchBit key first := by
      by_contra! hle
      exact hsame (fun b hb => (agree_above_branch _ _ b (hle.trans_lt hb)).symm)
    refine ⟨hj, ?_⟩
    apply branchBit_eq
    · exact fun i hi => (agree_above_branch _ _ i hi).trans (hPrefix i (hj.trans hi)).symm
    · intro he
      have hne : key ≠ first := by
        intro hkf
        exact hsame fun _ _ => by rw [hkf]
      exact differ_at_branch hne (he.trans (hPrefix _ hj))

open Classical in
/-- Inserting a fresh key changes old rows only in the discrepancy
column and only in the corresponding prefix block. -/
theorem cares_insert_existing {keys : Finset ℕ} {query first key bit : ℕ}
    (hfirst : Matches keys query first) (hq : query ∉ keys) (hk : key ∈ keys) :
    Cares (insert query keys) key bit ↔ Cares keys key bit ∨
      (bit = branchBit query first ∧ agreeAbove first key (branchBit query first)) := by
  classical
  let j := branchBit query first
  have hne : query ≠ key := fun e => hq (e.symm ▸ hk)
  constructor
  · rintro ⟨z, hz, hzk, hr⟩
    rcases Finset.mem_insert.mp hz with he | hz
    · subst z
      have h := changed_branch hfirst hq hk
      by_cases habove : agreeAbove first key j
      · have he : branchBit key query = j := by simpa only [j, if_pos habove] using h
        exact Or.inr ⟨hr.symm.trans he, habove⟩
      · have he : j < branchBit key first ∧ branchBit key query = branchBit key first := by
          simpa only [j, if_neg habove] using h
        have hne' : first ≠ key := by
          intro ht
          exact habove (fun _ _ => by rw [ht])
        exact Or.inl ⟨first, hfirst.1, hne', he.2.symm.trans hr⟩
    · exact Or.inl ⟨z, hz, hzk, hr⟩
  · rintro (⟨z, hz, hzk, hr⟩ | ⟨rfl, ha⟩)
    · exact ⟨z, Finset.mem_insert_of_mem hz, hzk, hr⟩
    · have he : branchBit key query = j := by
        simpa only [j, if_pos ha] using changed_branch hfirst hq hk
      exact ⟨query, Finset.mem_insert_self _ _, hne, he⟩

open Classical in
/-- The new row takes the new branch, inherits the old match's tested
positions above it, and has no tests below it. -/
theorem cares_insert_new {keys : Finset ℕ} {query first bit : ℕ}
    (hfirst : Matches keys query first) (hq : query ∉ keys) :
    Cares (insert query keys) query bit ↔ bit = branchBit query first ∨
      (branchBit query first < bit ∧ Cares keys first bit) := by
  classical
  let j := branchBit query first
  have hne : first ≠ query := fun e => hq (e ▸ hfirst.1)
  constructor
  · rintro ⟨z, hz, hzq, hr⟩
    have hz' := (Finset.mem_insert.mp hz).resolve_left hzq
    have h := changed_branch hfirst hq hz'
    rw [branchBit_symm query z] at hr
    by_cases habove : agreeAbove first z j
    · have he : branchBit z query = j := by simpa only [j, if_pos habove] using h
      exact Or.inl (hr.symm.trans he)
    · have he : j < branchBit z first ∧ branchBit z query = branchBit z first := by
        simpa only [j, if_neg habove] using h
      have hzfirst : z ≠ first := by
        intro ht
        exact habove (fun _ _ => by rw [ht])
      have hzbit : branchBit first z = bit :=
        (branchBit_symm first z).trans (he.2.symm.trans hr)
      exact Or.inr ⟨he.1.trans_eq ((branchBit_symm z first).trans hzbit), z, hz', hzfirst, hzbit⟩
  · rintro (rfl | ⟨hj, z, hz, hzf, hzbit⟩)
    · exact ⟨first, Finset.mem_insert_of_mem hfirst.1, hne, rfl⟩
    · have hd : ¬ agreeAbove first z j := by
        intro ha
        exact differ_at_branch (fun e => hzf e.symm) (ha _ (hzbit.symm ▸ hj))
      have he : j < branchBit z first ∧ branchBit z query = branchBit z first := by
        simpa only [j, if_neg hd] using changed_branch hfirst hq hz
      exact ⟨z, Finset.mem_insert_of_mem hz, fun e => hq (e ▸ hz),
        (branchBit_symm query z).trans (he.2.trans ((branchBit_symm z first).trans hzbit))⟩

theorem rank_from_successor_match {keys : Finset ℕ} {query first answer : ℕ}
    (hfirst : Matches keys query first) (hlt : query < first)
    (hanswer : Matches keys (clearBelow query (branchBit query first)) answer) :
    keyRank keys query = keyRank keys answer := by
  obtain ⟨hqa, ham, hleast⟩ := successor_from_matching hfirst hlt hanswer
  have hnot : query ∉ keys := by
    intro hq
    have hmatch : Matches keys query query := ⟨hq, fun _ _ _ => rfl⟩
    exact hlt.ne (matches_unique hmatch hfirst)
  unfold keyRank
  congr 1
  ext z
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hzm, hzq⟩
    exact ⟨hzm, hzq.trans hqa⟩
  · rintro ⟨hzm, hza⟩
    refine ⟨hzm, ?_⟩
    by_contra! hqz
    have hlt' : query < z := lt_of_le_of_ne hqz (fun e => hnot (e.symm ▸ hzm))
    exact (Nat.not_lt_of_ge (hleast z hzm hlt')) hza

theorem rank_from_predecessor_match {keys : Finset ℕ} {query first answer : ℕ}
    (hfirst : Matches keys query first) (hlt : first < query)
    (hanswer : Matches keys (setBelow query (branchBit query first)) answer) :
    keyRank keys query = keyRank keys answer + 1 := by
  obtain ⟨haq, ham, hgreatest⟩ := predecessor_from_matching hfirst hlt hanswer
  have he : keys.filter (· < query) = insert answer (keys.filter (· < answer)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hzm, hzq⟩
      have hle := hgreatest z hzm hzq
      rcases lt_or_eq_of_le hle with hl | rfl
      · exact Or.inr ⟨hzm, hl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hzm, hza⟩)
      · exact ⟨ham, haq⟩
      · exact ⟨hzm, hza.trans haq⟩
  unfold keyRank
  rw [he, Finset.card_insert_of_notMem]
  simp

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionTrie

open FusionFields

theorem project_bit (positions : List ℕ) (bit : ℕ → Bool) (j : ℕ) :
    (project positions bit).testBit j = (positions[j]?.map bit).getD false := by
  have hbound : ∀ b ∈ positions.map (fun i => if bit i then 1 else 0), b < 2 ^ (1 : ℕ) := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    split <;> decide
  have h := pack_testBit 1 (positions.map fun i => if bit i then 1 else 0) hbound j 0 (by decide)
  simp only [Nat.one_mul, Nat.add_zero] at h
  unfold project
  rw [h, List.getElem?_map]
  cases hp : positions[j]? with
  | none => simp
  | some i =>
    cases hi : bit i <;> simp [hi]

theorem project_bound (positions : List ℕ) (bit : ℕ → Bool) :
    project positions bit < 2 ^ positions.length := by
  have hbound : ∀ b ∈ positions.map (fun i => if bit i then 1 else 0), b < 2 ^ (1 : ℕ) := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    split <;> decide
  simpa only [project, one_mul, List.length_map] using pack_bound 1 _ hbound

theorem rowMatches_iff (query branch care : ℕ) :
    rowMatches query branch care ↔
      ∀ i, care.testBit i = true → query.testBit i = branch.testBit i := by
  constructor
  · intro hm i hi
    have h := congrArg (fun u : ℕ => u.testBit i) hm
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit, hi, Bool.and_true] at h
    cases hq : query.testBit i <;> cases hb : branch.testBit i <;> simp_all
  · intro hm
    unfold rowMatches
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases hc : care.testBit i
    · simp
    · rw [hm _ hc]
      cases branch.testBit i <;> rfl

open Classical in
/-- Only columns that can be tested by some row need to survive
compression. Extra columns and reordered columns are also valid. -/
theorem project_rowMatches {keys : Finset ℕ} {query key : ℕ} {positions : List ℕ}
    (hcols : ∀ i, Cares keys key i → i ∈ positions) :
    rowMatches (project positions query.testBit) (project positions key.testBit)
      (project positions fun i => decide (Cares keys key i)) ↔
      ∀ i, Cares keys key i → query.testBit i = key.testBit i := by
  rw [rowMatches_iff]
  constructor
  · intro h i hi
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (hcols i hi)
    have hj' : positions[j]? = some i := (List.getElem?_eq_getElem hj).trans (congrArg some he)
    have hr := h j (by simpa [project_bit, hj'] using hi)
    simpa [project_bit, hj'] using hr
  · intro h j hj
    simp only [project_bit] at hj ⊢
    cases he : positions[j]? with
    | none => simp [he] at hj
    | some i =>
      simp [he] at hj ⊢
      exact h i hj

open Classical in
theorem projected_key_match {keys : Finset ℕ} {query key : ℕ} {columns : List ℕ}
    (hc : Covers keys columns) (hk : key ∈ keys) :
    rowMatches (project columns query.testBit) (project columns key.testBit)
      (project columns fun j => decide (Cares keys key j)) ↔ Matches keys query key := by
  rw [project_rowMatches (hc key hk)]
  constructor
  · intro h
    exact ⟨hk, fun z hz hne => h _ ⟨z, hz, hne, rfl⟩⟩
  · intro h i hi
    obtain ⟨z, hz, hne, rfl⟩ := hi
    exact h.2 z hz hne

open Classical in
/-- The prefix block can be marked with one wildcard comparison after
masking out the columns at or below the pivot. -/
theorem project_prefix_match {keys : Finset ℕ} {first key pivot : ℕ} {columns : List ℕ}
    (hc : Covers keys columns) (hf : first ∈ keys) (hk : key ∈ keys) :
    rowMatches (project columns first.testBit) (project columns key.testBit)
        (project columns (fun i => decide (Cares keys key i)) &&&
          project columns (fun i => decide (pivot < i))) ↔
      agreeAbove first key pivot := by
  rw [rowMatches_iff, agreesAbove_iff_cared_bits hf hk]
  constructor
  · intro h bit hbit hcare
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (hc key hk bit hcare)
    have hi' : columns[i]? = some bit :=
      (List.getElem?_eq_getElem hi).trans (congrArg some he)
    have hb : ((project columns (fun j => decide (Cares keys key j)) &&&
        project columns (fun j => decide (pivot < j))).testBit i) = true := by
      simp [Nat.testBit_and, project_bit, hi', hbit, hcare]
    simpa [project_bit, hi'] using h i hb
  · intro h i hi
    simp only [Nat.testBit_and, project_bit] at hi ⊢
    cases he : columns[i]? with
    | none => simp [he] at hi
    | some bit =>
      simp [he] at hi ⊢
      exact h bit hi.2 hi.1

set_option maxHeartbeats 950000 in
open Classical in
/-- The packed matching routine on projected rows returns a key that
follows the query's compressed-trie path. The stored key list may be
in any order. This contract assumes the query projection as input. -/
theorem match_projected_keys {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (keys columns : List ℕ) (query : ℕ) (hkeys : keys ≠ [])
    (hcols : Covers keys.toFinset columns)
    (hwidth : columns.length + 1 ≤ w) (hfit : (columns.length + 1) * keys.length ≤ w) :
    let r := columns.length + 1
    let q := project columns query.testBit
    let branches := keys.map (fun key => project columns key.testBit)
    let cares := keys.map (fun key => project columns fun i => decide (Cares keys.toFinset key i))
    let start := (((((m.setReg 0 (.word (BitVec.ofNat w q))).setReg 1
      (.word (BitVec.ofNat w (pack r branches)))).setReg 2
      (.word (BitVec.ofNat w (pack r cares)))).setReg 3
      (.word (BitVec.ofNat w (ones r keys.length)))).setReg 4
      (.word (BitVec.ofNat w (guards r keys.length)))).setReg 5 (.word (BitVec.ofNat w r))
    let f := run junk matchRows ω ⟨0, start, .running⟩ 15
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ (i : ℕ) (hi : i < keys.length), f.mem.regs 0 = .word (BitVec.ofNat w (i + 1)) ∧
        Matches keys.toFinset query keys[i] := by
  intro r q bs cs start f
  have hbs : bs.length = keys.length := by simp [bs]
  have hcs : cs.length = keys.length := by simp [cs]
  have hb : ∀ b ∈ bs, b < 2 ^ (r - 1) := by
    intro b h
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp h
    simpa [r] using project_bound columns key.testBit
  have hc : ∀ c ∈ cs, c < 2 ^ (r - 1) := by
    intro c h
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp h
    simpa [r] using project_bound columns (fun i => decide (Cares keys.toFinset key i))
  have hq : q < 2 ^ (r - 1) := by simpa [r, q] using project_bound columns query.testBit
  have hrow (i : ℕ) (hi : i < keys.length) :
      rowMatchesAt q bs cs i ↔ Matches keys.toFinset query keys[i] := by
    have hk : keys[i] ∈ keys.toFinset := List.mem_toFinset.mpr (List.getElem_mem hi)
    have he := projected_key_match (query := query) hcols hk
    have hb' : bs[i]? = some (project columns keys[i].testBit) := by
      simp only [bs, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
    have hc' : cs[i]? = some (project columns fun j => decide (Cares keys.toFinset keys[i] j)) := by
      simp only [cs, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
    rw [rowMatchesAt, hb', hc']
    constructor
    · rintro ⟨b, c, hbk, hck, h⟩
      have eb := Option.some.inj hbk
      have ec := Option.some.inj hck
      exact he.mp (eb.symm ▸ ec.symm ▸ h)
    · intro h
      exact ⟨_, _, rfl, rfl, he.mpr h⟩
  have hrap : 0 < r := by dsimp [r]; omega
  have hspec : f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ k ≤ bs.length, f.mem.regs 0 = .word (BitVec.ofNat w k) ∧
        (∀ i, rowMatchesAt q bs cs i → i < k) ∧
        (0 < k → rowMatchesAt q bs cs (k - 1)) := by
    simpa only [f, start, hbs] using
      matchRows_correct junk ω m r q bs cs hrap hwidth (by simpa only [hbs] using hfit)
        (hbs.trans hcs.symm) hq hb hc
  obtain ⟨hh, hs, hn, hc', k, hk, hout, hmax, hfound⟩ := hspec
  have hkbound : k ≤ keys.length := hbs ▸ hk
  have hnonempty : keys.toFinset.Nonempty := by
    have hp : 0 < keys.length := List.length_pos_iff.mpr hkeys
    exact ⟨keys[0], List.mem_toFinset.mpr (List.getElem_mem hp)⟩
  obtain ⟨key, hm⟩ := exists_match keys.toFinset hnonempty query
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hm.1)
  have hmi : Matches keys.toFinset query keys[i] := by simpa only [he] using hm
  have hik := hmax i ((hrow i hi).mpr hmi)
  have hkp : 0 < k := (Nat.zero_le i).trans_lt hik
  have hkidx : k - 1 < keys.length := (Nat.sub_lt hkp Nat.one_pos).trans_le hkbound
  have heq : k = k - 1 + 1 := (Nat.sub_add_cancel hkp).symm
  have hout' := congrArg (BitVec.ofNat w) heq
  exact ⟨hh, hs, hn, hc', k - 1, hkidx, hout.trans (congrArg Val.word hout'),
    (hrow _ hkidx).mp (hfound hkp)⟩

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

theorem pack_append (r : ℕ) (a b : List ℕ) :
    pack r (a ++ b) = 2 ^ (r * a.length) * pack r b + pack r a := by
  induction a with
  | nil => simp [pack]
  | cons x a ih =>
    simp only [List.cons_append, List.length_cons, pack, ih, Nat.mul_succ, pow_add]
    ring

theorem pack_split (r : ℕ) (a b : List ℕ) (ha : ∀ x ∈ a, x < 2 ^ r) :
    (pack r (a ++ b) &&& (2 ^ (r * a.length) - 1)) = pack r a ∧
    pack r (a ++ b) >>> (r * a.length) = pack r b := by
  have hsmall := pack_bound r a ha
  constructor
  · rw [Nat.and_two_pow_sub_one_eq_mod, pack_append, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hsmall]
  · rw [Nat.shiftRight_eq_div_pow, pack_append, Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt hsmall, Nat.add_zero]

/-- Insert one digit at a known position, shifting the fields above it up. -/
theorem pack_insert (r : ℕ) (a b : List ℕ) (x : ℕ)
    (ha : ∀ y ∈ a, y < 2 ^ r) :
    let p := r * a.length
    let word := pack r (a ++ b)
    ((((word >>> p) <<< r) + x) <<< p) + (word &&& (2 ^ p - 1)) =
      pack r (a ++ x :: b) := by
  obtain ⟨hlo, hhi⟩ := pack_split r a b ha
  dsimp only
  rw [hlo, hhi, pack_append, pack]
  simp only [Nat.shiftLeft_eq]
  ring

/-- Erase one digit by rejoining the same lower fields with the shifted suffix. -/
theorem pack_erase (r : ℕ) (a b : List ℕ) (x : ℕ)
    (ha : ∀ y ∈ a, y < 2 ^ r) (hx : x < 2 ^ r) :
    let p := r * a.length
    let word := pack r (a ++ x :: b)
    ((word >>> (p + r)) <<< p) + (word &&& (2 ^ p - 1)) =
      pack r (a ++ b) := by
  obtain ⟨hlo, hhi⟩ := pack_split r a (x :: b) ha
  have hh : pack r (x :: b) >>> r = pack r b := by
    rw [pack, Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt hx, Nat.add_zero]
  dsimp only
  rw [hlo, Nat.shiftRight_add, hhi, hh, pack_append]
  simp only [Nat.shiftLeft_eq]
  ring

/-- Shift the suffix up one field and write the new field at the split.
Input registers hold the packed word, split bit, width, and new field. -/
def insertPackedRow : Program :=
  [.const 4 1, .bin .shl 5 4 1, .bin .sub 5 5 4, .bin .and 5 0 5,
   .bin .shr 6 0 1, .bin .shl 6 6 2, .bin .add 6 6 3, .bin .shl 6 6 1,
   .bin .add 0 6 5, .halt]

/-- Skip one field at the split and rejoin the suffix with the prefix.
Input registers hold the packed word, split bit, and width. -/
def erasePackedRow : Program :=
  [.const 4 1, .bin .shl 5 4 1, .bin .sub 5 5 4, .bin .and 5 0 5,
   .bin .add 6 1 2, .bin .shr 6 0 6, .bin .shl 6 6 1, .bin .add 0 6 5, .halt]

theorem word_shl (w x k : ℕ) (hk : k < 2 ^ w) :
    BitVec.ofNat w x <<< (BitVec.ofNat w k).toNat = BitVec.ofNat w (x <<< k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem word_shr (w x k : ℕ) (hx : x < 2 ^ w) (hk : k < 2 ^ w) :
    BitVec.ofNat w x >>> (BitVec.ofNat w k).toNat = BitVec.ofNat w (x >>> k) := by
  have hshr : x >>> k < 2 ^ w := (Nat.shiftRight_le _ _).trans_lt hx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hshr]

theorem word_mask (w p : ℕ) (hw : 0 < w) (hp : p < 2 ^ w) :
    (BitVec.ofNat w 1 <<< (BitVec.ofNat w p).toNat) - BitVec.ofNat w 1 =
      BitVec.ofNat w (2 ^ p - 1) := by
  rw [word_shl w 1 p hp, Nat.shiftLeft_eq, Nat.one_mul,
    BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.one_lt_two_pow hw.ne') (Nat.two_pow_pos p)]

set_option maxHeartbeats 850000 in
theorem insertPackedRow_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r : ℕ) (a b : List ℕ) (x : ℕ) (hr : 0 < r)
    (hfit : r * (a ++ x :: b).length ≤ w)
    (ha : ∀ y ∈ a, y < 2 ^ r) (hb : ∀ y ∈ b, y < 2 ^ r) :
    let p := r * a.length
    let W := BitVec.ofNat w
    let start := (((m.setReg 0 (.word (W (pack r (a ++ b))))).setReg 1 (.word (W p))).setReg 2
      (.word (W r))).setReg 3 (.word (W x))
    let f := run junk insertPackedRow ω ⟨0, start, .running⟩ 10
    f.status = .halted ∧ f.mem.regs 0 = .word (W (pack r (a ++ x :: b))) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro p W start f
  have hd : r * (a ++ x :: b).length = p + r + r * b.length := by
    simp only [p, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_succ]
    omega
  rw [hd] at hfit
  have hw : 0 < w := by omega
  have hp : p < 2 ^ w := (show p ≤ w by omega).trans_lt Nat.lt_two_pow_self
  have hrw : r < 2 ^ w := (show r ≤ w by omega).trans_lt Nat.lt_two_pow_self
  let orig := pack r (a ++ b)
  have hmem : ∀ y ∈ a ++ b, y < 2 ^ r := by
    intro y hy
    exact (List.mem_append.mp hy).elim (ha y) (hb y)
  have hsize : r * (a ++ b).length ≤ w := by
    simp only [List.length_append, Nat.mul_add]
    change p + r * b.length ≤ w
    omega
  have horig : orig < 2 ^ w := (pack_bound r _ hmem).trans_le
    (Nat.pow_le_pow_right (by decide) hsize)
  let lo := W (orig &&& (2 ^ p - 1))
  let suffix := W (orig >>> p)
  let moved := W ((orig >>> p) <<< r)
  let filled := W (((orig >>> p) <<< r) + x)
  let placed := W ((((orig >>> p) <<< r) + x) <<< p)
  have hresult : placed + lo = W (pack r (a ++ x :: b)) := by
    simpa only [placed, lo, W, ← BitVec.ofNat_add] using
      congrArg (BitVec.ofNat w) (pack_insert r a b x ha)
  have hlow : W orig &&& W (2 ^ p - 1) = lo := BitVec.ofNat_and.symm
  have hsuffix : W orig >>> (W p).toNat = suffix := word_shr w orig p horig hp
  have hmoved : suffix <<< (W r).toNat = moved := word_shl w (orig >>> p) r hrw
  have hfilled : moved + W x = filled := (BitVec.ofNat_add _ _).symm
  have hplaced : filled <<< (W p).toNat = placed := word_shl w _ p hp
  have hmask : (W 1 <<< (W p).toNat) - W 1 = W (2 ^ p - 1) := word_mask w p hw hp
  dsimp only [W, orig] at hmask hlow hsuffix hmoved hfilled hplaced hresult
  simp [f, start, W,
    run, Function.iterate_succ_apply', insertPackedRow, step, Mem.setReg, Function.update,
    BinOp.eval, -BitVec.toNat_ofNat, -BitVec.shiftLeft_add_distrib, hmask, hlow,
    hsuffix, hmoved, hfilled, hplaced, hresult]

set_option maxHeartbeats 850000 in
theorem erasePackedRow_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r : ℕ) (a b : List ℕ) (x : ℕ) (hr : 0 < r)
    (hfit : r * (a ++ x :: b).length ≤ w)
    (ha : ∀ y ∈ a, y < 2 ^ r) (hx : x < 2 ^ r) (hb : ∀ y ∈ b, y < 2 ^ r) :
    let p := r * a.length
    let W := BitVec.ofNat w
    let start := ((m.setReg 0 (.word (W (pack r (a ++ x :: b))))).setReg 1 (.word (W p))).setReg 2
      (.word (W r))
    let f := run junk erasePackedRow ω ⟨0, start, .running⟩ 9
    f.status = .halted ∧ f.mem.regs 0 = .word (W (pack r (a ++ b))) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro p W start f
  have hd : r * (a ++ x :: b).length = p + r + r * b.length := by
    simp only [p, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_succ]
    omega
  have hsize : p + r ≤ w := by omega
  have hw : 0 < w := by omega
  have hp : p < 2 ^ w := (show p ≤ w by omega).trans_lt Nat.lt_two_pow_self
  have hpr : p + r < 2 ^ w := hsize.trans_lt Nat.lt_two_pow_self
  let orig := pack r (a ++ x :: b)
  have hmem : ∀ y ∈ a ++ x :: b, y < 2 ^ r := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact ha y hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hb y hy
  have horig : orig < 2 ^ w := (pack_bound r _ hmem).trans_le
    (Nat.pow_le_pow_right (by decide) hfit)
  let lo := W (orig &&& (2 ^ p - 1))
  let suffix := W (orig >>> (p + r))
  let placed := W ((orig >>> (p + r)) <<< p)
  have hresult : placed + lo = W (pack r (a ++ b)) := by
    simpa only [placed, lo, W, ← BitVec.ofNat_add] using
      congrArg (BitVec.ofNat w) (pack_erase r a b x ha hx)
  have hlow : W orig &&& W (2 ^ p - 1) = lo := BitVec.ofNat_and.symm
  have hsum : W p + W r = W (p + r) := (BitVec.ofNat_add _ _).symm
  have hsuffix : W orig >>> (W (p + r)).toNat = suffix := word_shr w orig (p + r) horig hpr
  have hplaced : suffix <<< (W p).toNat = placed := word_shl w _ p hp
  have hmask : (W 1 <<< (W p).toNat) - W 1 = W (2 ^ p - 1) := word_mask w p hw hp
  dsimp only [W, orig] at hmask hlow hsum hsuffix hplaced hresult
  simp [f, start, W,
    run, Function.iterate_succ_apply', erasePackedRow, step, Mem.setReg, Function.update,
    BinOp.eval, -BitVec.toNat_ofNat, hmask, hlow, hsum, hsuffix, hplaced, hresult]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

theorem pack_range (r n : ℕ) (f : ℕ → ℕ) :
    pack r ((List.range n).map f) = ∑ i ∈ Finset.range n, 2 ^ (r * i) * f i := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [List.range_succ, List.map_append, pack_append, Finset.sum_range_succ, ih]
    simp only [List.length_map, List.length_range, List.map_cons, List.map_nil, pack,
      Nat.mul_zero, Nat.zero_add]
    exact Nat.add_comm _ _

/-- The coefficient on the diagonal indexed by t in the product of two
radix expansions. -/
def blockCoeff (a b : ℕ) (f g : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ ij ∈ (Finset.range a ×ˢ Finset.range b).filter (fun ij => ij.1 + ij.2 = t),
    f ij.1 * g ij.2

/-- Equal-parity blocks are spaced by two blocks, so long products can
be grouped according to their convolution diagonals. -/
theorem pack_block_product (r a b : ℕ) (f g : ℕ → ℕ) :
    pack r ((List.range a).map f) * pack r ((List.range b).map g) =
      pack r ((List.range (a + b)).map (blockCoeff a b f g)) := by
  let s := Finset.range a ×ˢ Finset.range b
  have hmaps : ∀ ij ∈ s, ij.1 + ij.2 ∈ Finset.range (a + b) := by
    intro ij hij
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hij
    exact Finset.mem_range.mpr (Nat.add_lt_add (Finset.mem_range.mp h1) (Finset.mem_range.mp h2))
  let terms := fun ij : ℕ × ℕ => 2 ^ (r * (ij.1 + ij.2)) * (f ij.1 * g ij.2)
  calc
    pack r ((List.range a).map f) * pack r ((List.range b).map g) = ∑ ij ∈ s, terms ij := by
      rw [pack_range, pack_range]
      dsimp only [s]
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [terms]
      rw [Nat.mul_add, pow_add]
      ring
    _ = ∑ t ∈ Finset.range (a + b), ∑ ij ∈ s with ij.1 + ij.2 = t, terms ij :=
      (Finset.sum_fiberwise_of_maps_to hmaps terms).symm
    _ = pack r ((List.range (a + b)).map (blockCoeff a b f g)) := by
      rw [pack_range]
      apply Finset.sum_congr rfl
      intro t ht
      unfold blockCoeff
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ij hij
      have hd := (Finset.mem_filter.mp hij).2
      simp only [terms, hd]

/-- A diagonal contains at most a terms, because the first input field
uniquely determines its partner on that diagonal. -/
theorem blockCoeff_bound (a b : ℕ) (f g : ℕ → ℕ) (t F G : ℕ)
    (hf : ∀ i < a, f i ≤ F) (hg : ∀ j < b, g j ≤ G) :
    blockCoeff a b f g t ≤ a * (F * G) := by
  let s := (Finset.range a ×ˢ Finset.range b).filter (fun ij : ℕ × ℕ => ij.1 + ij.2 = t)
  have hs (ij : ℕ × ℕ) (hi : ij ∈ s) : ij.1 < a ∧ ij.2 < b := by
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hi).1
    exact ⟨Finset.mem_range.mp h1, Finset.mem_range.mp h2⟩
  have hcard : s.card ≤ a := by
    rw [← Finset.card_range a]
    apply Finset.card_le_card_of_injOn Prod.fst
    · exact fun ij h => Finset.mem_range.mpr (hs ij h).1
    · intro p hp q hq hfirst
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      have hsnd : p.2 = q.2 := by omega
      exact Prod.ext hfirst hsnd
  calc
    blockCoeff a b f g t = ∑ ij ∈ s, f ij.1 * g ij.2 := rfl
    _ ≤ ∑ _ij ∈ s, F * G := Finset.sum_le_sum fun ij hi =>
      Nat.mul_le_mul (hf _ (hs ij hi).1) (hg _ (hs ij hi).2)
    _ = s.card * (F * G) := by simp
    _ ≤ a * (F * G) := Nat.mul_le_mul_right _ hcard

/-- Read field t when all fields fit within the radix. -/
theorem pack_range_field (r n : ℕ) (f : ℕ → ℕ) (t : ℕ)
    (ht : t < n) (hf : ∀ i < n, f i < 2 ^ r) :
    (pack r ((List.range n).map f) >>> (r * t)) &&& (2 ^ r - 1) = f t := by
  let cs := (List.range n).map f
  have hcs : ∀ x ∈ cs, x < 2 ^ r := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hf i (List.mem_range.mp hi)
  change (pack r cs >>> (r * t)) &&& (2 ^ r - 1) = f t
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < r
  · rw [show decide (i < r) = true from decide_eq_true hi, Bool.and_true,
      pack_testBit r cs hcs t i hi]
    have hh : t < (List.range n).length := List.length_range.symm ▸ ht
    simp only [cs, List.getElem?_map, List.getElem?_eq_getElem hh, List.getElem_range,
      Option.map_some, Option.getD_some]
  · have hb := hf _ ht
    have hzero : (f t).testBit i = false := by
      by_contra h
      have hp : 2 ^ i ≤ f t :=
        Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr (Bool.eq_true_of_not_eq_false h))
      have hle : 2 ^ r ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)
      exact (Nat.not_lt_of_ge (hle.trans hp)) hb
    simp [hi, hzero]

/-- Read a desired diagonal out of the product when the bound on each
diagonal prevents carries into its neighbors. -/
theorem block_product_field (r a b : ℕ) (f g : ℕ → ℕ) (t F G : ℕ)
    (ht : t < a + b) (hf : ∀ i < a, f i ≤ F) (hg : ∀ j < b, g j ≤ G)
    (hfit : a * (F * G) < 2 ^ r) :
    ((pack r ((List.range a).map f) * pack r ((List.range b).map g)) >>> (r * t))
      &&& (2 ^ r - 1) = blockCoeff a b f g t := by
  rw [pack_block_product]
  exact pack_range_field r (a + b) _ t ht (fun i _ =>
    (blockCoeff_bound a b f g i F G hf hg).trans_lt hfit)

/-- Reversing the second sequence gathers the pairwise products into
the central field. -/
theorem central_block_coeff (n : ℕ) (f g : ℕ → ℕ) :
    blockCoeff n n f (fun i => g (n - 1 - i)) (n - 1) = ∑ i ∈ Finset.range n, f i * g i := by
  rw [blockCoeff, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  have hit := Finset.mem_range.mp hi
  have hj : n - 1 - i < n := by omega
  rw [Finset.sum_eq_single_of_mem (n - 1 - i) (Finset.mem_range.mpr hj)]
  · have hs : i + (n - 1 - i) = n - 1 := Nat.add_sub_cancel' (by omega)
    have hback : n - 1 - (n - 1 - i) = i := by omega
    simp [hs, hback]
  · intro j hj' hne
    exact if_neg (fun he => hne (by omega))

private theorem zip_map_add (xs : List ℕ) (f g : ℕ → ℕ) :
    (xs.map f).zipWith (· + ·) (xs.map g) = xs.map (fun i => f i + g i) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => exact congrArg ((f i + g i) :: ·) ih

/-- The two parity products can be added before extracting the central
field when the combined coefficient bound prevents any carry. -/
theorem combined_central_field (r n : ℕ) (f g p q : ℕ → ℕ) (F G P Q : ℕ)
    (hn : 0 < n)
    (hf : ∀ i < n, f i ≤ F) (hg : ∀ i < n, g i ≤ G)
    (hp : ∀ i < n, p i ≤ P) (hq : ∀ i < n, q i ≤ Q)
    (hfit : n * (F * G + P * Q) < 2 ^ r) :
    let first := pack r ((List.range n).map f) *
      pack r ((List.range n).map (fun j => g (n - 1 - j)))
    let second := pack r ((List.range n).map p) *
      pack r ((List.range n).map (fun j => q (n - 1 - j)))
    (((first + second) >>> (r * (n - 1))) &&& (2 ^ r - 1)) =
      (∑ i ∈ Finset.range n, f i * g i) + ∑ i ∈ Finset.range n, p i * q i := by
  intro first second
  dsimp only [first, second]
  rw [pack_block_product, pack_block_product, pack_add _ _ _ (by simp), zip_map_add]
  rw [pack_range_field r (n + n) _ (n - 1) (by omega)]
  · rw [central_block_coeff, central_block_coeff]
  · intro i hi
    have hfg := blockCoeff_bound n n f (fun j => g (n - 1 - j)) i F G hf
      (fun j hj => hg _ (by omega))
    have hpq := blockCoeff_bound n n p (fun j => q (n - 1 - j)) i P Q hp
      (fun j hj => hq _ (by omega))
    exact (Nat.add_le_add hfg hpq).trans_lt (by simpa only [Nat.mul_add] using hfit)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

/-- Read the same subfield of every packed field with one shift and a
repeated mask. The mask rejects all positions where a shift could move
a bit across a field boundary. -/
theorem extract_field_band (r offset band : ℕ) (xs : List ℕ)
    (hr : 0 < r) (hfit : offset + band ≤ r) (hxs : ∀ x ∈ xs, x < 2 ^ r) :
    (pack r xs >>> offset) &&& pack r (List.replicate xs.length (2 ^ band - 1)) =
      pack r (xs.map fun x => (x >>> offset) &&& (2 ^ band - 1)) := by
  have hlimit : 2 ^ band ≤ 2 ^ r :=
    Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.le_add_left ..) hfit)
  have hsmall : 2 ^ band - 1 < 2 ^ r :=
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le hlimit
  have hm : ∀ x ∈ List.replicate xs.length (2 ^ band - 1), x < 2 ^ r := by
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    exact hsmall
  have hb : ∀ x ∈ xs.map (fun x => (x >>> offset) &&& (2 ^ band - 1)), x < 2 ^ r := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact Nat.and_lt_two_pow _ hsmall
  apply Nat.eq_of_testBit_eq
  intro i
  let j := i / r
  let t := i % r
  have ht : t < r := Nat.mod_lt _ hr
  have hi : i = r * j + t := by
    dsimp only [j, t]
    rw [Nat.add_comm, Nat.mod_add_div]
  rw [hi, Nat.testBit_and, pack_testBit _ _ hm j t ht, pack_testBit _ _ hb j t ht,
    List.getElem?_replicate, List.getElem?_map]
  by_cases hj : j < xs.length
  · simp only [if_pos hj, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
      Nat.testBit_two_pow_sub_one, Nat.testBit_and]
    by_cases ht' : t < band
    · have ht0 : offset + t < r := by omega
      have hindex : offset + (r * j + t) = r * j + (offset + t) := by omega
      rw [show decide (t < band) = true from decide_eq_true ht', Bool.and_true, Bool.and_true,
        Nat.testBit_shiftRight, hindex, pack_testBit _ _ hxs j _ ht0,
        List.getElem?_eq_getElem hj, Option.getD_some, Nat.testBit_shiftRight]
    · simp [ht']
  · simp [hj, List.getElem?_eq_none (Nat.le_of_not_gt hj)]

private theorem pairedBlocks_bounds {b count : ℕ} {even odd : ℕ → ℕ}
    (heven : ∀ i < count, even i < 2 ^ b) (hodd : ∀ i < count, odd i < 2 ^ b) :
    ∀ x ∈ (List.range count).map (fun i => 2 ^ b * odd i + even i), x < 2 ^ (2 * b) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have he := heven i (List.mem_range.mp hi)
  have ho := hodd i (List.mem_range.mp hi)
  have hp : 2 ^ b * (odd i + 1) ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_left _ ho
  rw [Nat.mul_add, mul_one] at hp
  rw [two_mul, pow_add]
  omega

theorem pairedBlocks_fit {w b count : ℕ} {even odd : ℕ → ℕ}
    (heven : ∀ i < count, even i < 2 ^ b) (hodd : ∀ i < count, odd i < 2 ^ b)
    (hfit : 2 * b * count ≤ w) : pairedBlocks b count even odd < 2 ^ w := by
  apply (pack_bound _ _ (pairedBlocks_bounds heven hodd)).trans_le
  exact Nat.pow_le_pow_right (by decide) (by simpa only [List.length_map, List.length_range] using hfit)

/-- Take either parity of a word using the same repeated block mask. -/
theorem pairedBlocks_extract (b count : ℕ) (even odd : ℕ → ℕ)
    (hb : 0 < b) (heven : ∀ i < count, even i < 2 ^ b)
    (hodd : ∀ i < count, odd i < 2 ^ b) :
    pairedBlocks b count even odd &&& evenBlockMask b count =
      pack (2 * b) ((List.range count).map even) ∧
    (pairedBlocks b count even odd >>> b) &&& evenBlockMask b count =
      pack (2 * b) ((List.range count).map odd) := by
  let xs := (List.range count).map (fun i => 2 ^ b * odd i + even i)
  have hxs : ∀ x ∈ xs, x < 2 ^ (2 * b) := pairedBlocks_bounds heven hodd
  constructor
  · have h := extract_field_band (2 * b) 0 b xs (by omega) (by omega) hxs
    simp only [Nat.shiftRight_zero, xs, List.length_map, List.length_range,
      List.map_map, Function.comp_def] at h
    change (pack (2 * b) xs &&& evenBlockMask b count) = _
    rw [evenBlockMask, h]
    apply congrArg (pack (2 * b))
    apply List.map_congr_left
    intro i hi
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (heven _ (List.mem_range.mp hi))]
  · have h := extract_field_band (2 * b) b b xs (by omega) (by omega) hxs
    simp only [xs, List.length_map, List.length_range, List.map_map, Function.comp_def] at h
    change ((pack (2 * b) xs >>> b) &&& evenBlockMask b count) = _
    rw [evenBlockMask, h]
    apply congrArg (pack (2 * b))
    apply List.map_congr_left
    intro i hi
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt (heven _ (List.mem_range.mp hi)), Nat.add_zero,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hodd _ (List.mem_range.mp hi))]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

private theorem sum_pow_bit (s : Finset ℕ) (i : ℕ) :
    (∑ p ∈ s, 2 ^ p).testBit i = true ↔ i ∈ s := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]

/-- A set bit is represented by a one at the corresponding field's
least significant position. -/
def spreadBits (width : ℕ) (indices : Finset ℕ) : ℕ :=
  ∑ i ∈ indices, 2 ^ (width * i)

/-- Collect the bits after scattering them into separately spaced fields. -/
def collectBits (width count x : ℕ) : ℕ :=
  ((x * collector width count) >>> (width * (count - 1))) &&& (2 ^ count - 1)

private theorem mixed_digit_eq {r a b i j : ℕ} (hr : 0 < r) (hi : i < r) (hj : j < r)
    (he : r * a + i = r * b + j) : a = b ∧ i = j := by
  have hd : i = j := by
    have hm := congrArg (· % r) he
    simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hm
  subst j
  exact ⟨Nat.eq_of_mul_eq_mul_left hr (Nat.add_right_cancel he), rfl⟩

/-- The product has no carries. A term from input field i and multiplier
field j has remainder j modulo the field width. Its quotient equals
count - 1 exactly when i = j. -/
theorem collectBits_correct (width count : ℕ) (indices : Finset ℕ)
    (hw : 0 < width) (hc : count ≤ width)
    (hi : ∀ i ∈ indices, i < count) :
    collectBits width count (spreadBits width indices) = ∑ i ∈ indices, 2 ^ i := by
  let pairs := indices ×ˢ Finset.range count
  let exp : ℕ × ℕ → ℕ := fun p => width * (p.1 + (count - 1 - p.2)) + p.2
  have hinj : Set.InjOn exp ↑pairs := by
    intro a ha b hb he
    have hau := (Finset.mem_product.mp ha).2
    have hbu := (Finset.mem_product.mp hb).2
    have ha' := (Finset.mem_range.mp hau).trans_le hc
    have hb' := (Finset.mem_range.mp hbu).trans_le hc
    obtain ⟨hl, hr⟩ := mixed_digit_eq hw ha' hb' he
    have hf : a.1 = b.1 := by omega
    exact Prod.ext hf hr
  have hmul : spreadBits width indices * collector width count = ∑ p ∈ pairs.image exp, 2 ^ p := by
    rw [Finset.sum_image hinj]
    dsimp only [pairs]
    rw [Finset.sum_product]
    unfold spreadBits collector
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i him
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hjm
    dsimp only [exp]
    rw [← pow_add, Nat.mul_add, Nat.add_assoc]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [collectBits, hmul, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true_iff, decide_eq_true_eq, sum_pow_bit, sum_pow_bit]
  constructor
  · rintro ⟨he, hj⟩
    obtain ⟨⟨i, p⟩, hp, hp'⟩ := Finset.mem_image.mp he
    obtain ⟨him, hpm⟩ := Finset.mem_product.mp hp
    have hpl := Finset.mem_range.mp hpm
    obtain ⟨hpair, hpos⟩ := mixed_digit_eq hw (hpl.trans_le hc) (hj.trans_le hc) hp'
    have hij : i = j := by omega
    exact hij ▸ him
  · intro hj
    have hjlt := hi j hj
    refine ⟨Finset.mem_image.mpr ⟨(j, j), Finset.mem_product.mpr ⟨hj, Finset.mem_range.mpr hjlt⟩, ?_⟩, hjlt⟩
    change width * (j + (count - 1 - j)) + j = width * (count - 1) + j
    rw [Nat.add_sub_cancel' (by omega : j ≤ count - 1)]

theorem word_low_after_shift (w x offset count : ℕ) (hfit : offset + count ≤ w) :
    (BitVec.ofNat w x >>> (BitVec.ofNat w offset).toNat) &&& BitVec.ofNat w (2 ^ count - 1) =
      BitVec.ofNat w ((x >>> offset) &&& (2 ^ count - 1)) := by
  have hoff : offset < 2 ^ w := (show offset ≤ w by omega).trans_lt Nat.lt_two_pow_self
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
  by_cases h : i < count
  · have he : offset + i < w := by omega
    simp [h, he]
  · simp [h]

/-- Collect the spaced bits using registers for the input, multiplier,
target field offset, and the final low-bit mask. -/
def collectPackedBits : Program :=
  [.bin .mul 0 0 1, .bin .shr 0 0 2, .bin .and 0 0 3, .halt]

theorem collectPackedBits_eval (w width count : ℕ) (indices : Finset ℕ)
    (hw : 0 < width) (hc : count ≤ width)
    (hi : ∀ i ∈ indices, i < count) (hfit : width * (count - 1) + count ≤ w) :
    let W := BitVec.ofNat w
    ((W (spreadBits width indices) * W (collector width count)) >>>
      (W (width * (count - 1))).toNat) &&& W (2 ^ count - 1) =
      W (∑ i ∈ indices, 2 ^ i) := by
  intro W
  dsimp only [W]
  rw [BitVec.ofNat_mul_ofNat, word_low_after_shift _ _ _ _ hfit]
  exact congrArg (BitVec.ofNat w) (collectBits_correct width count indices hw hc hi)

set_option maxHeartbeats 500000 in
theorem collectPackedBits_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width count : ℕ) (indices : Finset ℕ)
    (hw : 0 < width) (hc : count ≤ width)
    (hi : ∀ i ∈ indices, i < count) (hfit : width * (count - 1) + count ≤ w) :
    let W := BitVec.ofNat w
    let start := (((m.setReg 0 (.word (W (spreadBits width indices)))).setReg 1
      (.word (W (collector width count)))).setReg 2 (.word (W (width * (count - 1))))).setReg 3
      (.word (W (2 ^ count - 1)))
    let f := run junk collectPackedBits ω ⟨0, start, .running⟩ 4
    f.status = .halted ∧ f.mem.regs 0 = .word (W (∑ i ∈ indices, 2 ^ i)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro W start f
  have hconv := collectPackedBits_eval w width count indices hw hc hi hfit
  simp [f, start, W, run, Function.iterate_succ_apply', step, collectPackedBits,
    Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat, hconv]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

set_option maxHeartbeats 850000 in
theorem packMaskedBlocks_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (b n : ℕ) (f g p q : ℕ → ℕ) (F G P Q : ℕ) (hb : 0 < b) (hn : 0 < n)
    (hf : ∀ i < n, f i ≤ F) (hg : ∀ i < n, g i ≤ G)
    (hp : ∀ i < n, p i ≤ P) (hq : ∀ i < n, q i ≤ Q)
    (hF : F < 2 ^ b) (hG : G < 2 ^ b) (hP : P < 2 ^ b) (hQ : Q < 2 ^ b)
    (hcarry : n * (F * G + P * Q) < 2 ^ (2 * b))
    (hwidth : 2 * b * n ≤ w) :
    let W := BitVec.ofNat w
    let input := pairedBlocks b n f p
    let multipliers := pairedBlocks b n (fun i => g (n - 1 - i)) (fun i => q (n - 1 - i))
    let start := m.putWords 0 [input, multipliers, evenBlockMask b n, b,
      2 * b * (n - 1), 2 ^ (2 * b) - 1]
    let out := run junk packMaskedBlocks ω ⟨0, start, .running⟩ 12
    out.status = .halted ∧ out.mem.regs 0 =
      .word (W ((∑ i ∈ Finset.range n, f i * g i) + ∑ i ∈ Finset.range n, p i * q i)) ∧
      out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin := by
  intro W input multipliers start out
  let grev := fun i => g (n - 1 - i)
  let qrev := fun i => q (n - 1 - i)
  let mask := evenBlockMask b n
  let radix := 2 * b
  let off := radix * (n - 1)
  have hsmallF : ∀ i < n, f i < 2 ^ b := fun i h => (hf i h).trans_lt hF
  have hsmallP : ∀ i < n, p i < 2 ^ b := fun i h => (hp i h).trans_lt hP
  have hsmallG : ∀ i < n, grev i < 2 ^ b := fun i h => (hg _ (by omega)).trans_lt hG
  have hsmallQ : ∀ i < n, qrev i < 2 ^ b := fun i h => (hq _ (by omega)).trans_lt hQ
  have hinput : input < 2 ^ w := pairedBlocks_fit hsmallF hsmallP hwidth
  have hmult : multipliers < 2 ^ w := pairedBlocks_fit hsmallG hsmallQ hwidth
  have hsum : off + radix ≤ w := by
    change 2 * b * (n - 1) + 2 * b ≤ w
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
    exact hwidth
  have hbb : b < 2 ^ w := (show b ≤ w by omega).trans_lt Nat.lt_two_pow_self
  have hshift (x : ℕ) (hx : x < 2 ^ w) : W x >>> (W b).toNat = W (x >>> b) := by
    apply BitVec.eq_of_toNat_eq
    have hx' : x >>> b < 2 ^ w := (Nat.shiftRight_le _ _).trans_lt hx
    simp only [W, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hbb, Nat.mod_eq_of_lt hx']
  obtain ⟨hinEven, hinOdd⟩ := pairedBlocks_extract b n f p hb hsmallF hsmallP
  obtain ⟨hmulEven, hmulOdd⟩ := pairedBlocks_extract b n grev qrev hb hsmallG hsmallQ
  have hiEven : W input &&& W mask = W (pack radix ((List.range n).map f)) := by
    rw [← BitVec.ofNat_and]
    exact congrArg W hinEven
  have hiOdd : (W input >>> (W b).toNat) &&& W mask = W (pack radix ((List.range n).map p)) := by
    rw [hshift _ hinput, ← BitVec.ofNat_and]
    exact congrArg W hinOdd
  have hsEven : W multipliers &&& W mask = W (pack radix ((List.range n).map grev)) := by
    rw [← BitVec.ofNat_and]
    exact congrArg W hmulEven
  have hsOdd : (W multipliers >>> (W b).toNat) &&& W mask = W (pack radix ((List.range n).map qrev)) := by
    rw [hshift _ hmult, ← BitVec.ofNat_and]
    exact congrArg W hmulOdd
  have hend :
      ((W (pack radix ((List.range n).map f)) * W (pack radix ((List.range n).map grev)) +
        W (pack radix ((List.range n).map p)) * W (pack radix ((List.range n).map qrev))) >>>
          (W off).toNat) &&& W (2 ^ radix - 1) =
        W ((∑ i ∈ Finset.range n, f i * g i) + ∑ i ∈ Finset.range n, p i * q i) := by
    simp only [W, BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_add, word_low_after_shift _ _ _ _ hsum]
    exact congrArg W (combined_central_field radix n f g p q F G P Q hn hf hg hp hq hcarry)
  dsimp only [W, input, multipliers, radix, off, mask, grev, qrev] at hiEven hiOdd hsEven hsOdd hend
  simp [out, start, W, input, multipliers, run, Function.iterate_succ_apply', step,
    packMaskedBlocks, Mem.putWords, Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat,
    hiEven, hiOdd, hsEven, hsOdd, hend]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

theorem pack_mul_map (width factor : ℕ) (xs : List ℕ) :
    factor * pack width xs = pack width (xs.map (factor * ·)) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [pack, List.map_cons, ← ih]
    ring

private theorem scatter_product_bound (width offset x : ℕ) (hfit : 2 * offset ≤ width)
    (hx : x < 2 ^ offset) (p : ℕ) : x * 2 ^ (offset - p) < 2 ^ width := by
  calc
    x * 2 ^ (offset - p) < 2 ^ offset * 2 ^ (offset - p) :=
      Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
    _ = 2 ^ (offset + (offset - p)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ width := Nat.pow_le_pow_right (by decide) (by omega)

/-- The first multiplication of the final reordering step. Every selected
input bit is moved into the low position of its own wide guard field. -/
def scatterBits (width offset x : ℕ) (positions : List ℕ) : ℕ :=
  ((x * pack width (positions.map fun p => 2 ^ (offset - p))) >>> offset) &&&
    ones width positions.length

/-- The scattered word is a fieldwise representation of the selected bits,
in exactly the order given by the positions list. -/
theorem scatterBits_correct (width offset x : ℕ) (positions : List ℕ)
    (hoffset : offset < width) (hfit : 2 * offset ≤ width) (hx : x < 2 ^ offset)
    (hpositions : ∀ p ∈ positions, p ≤ offset) :
    scatterBits width offset x positions =
      pack width (positions.map fun p => if x.testBit p then 1 else 0) := by
  let multipliers := positions.map (fun p => 2 ^ (offset - p))
  let products := positions.map (fun p => x * 2 ^ (offset - p))
  let bits := positions.map (fun p => if x.testBit p then 1 else 0)
  have hmul : x * pack width multipliers = pack width products := by
    simp only [pack_mul_map, multipliers, products, List.map_map, Function.comp_def]
  have hproducts : ∀ a ∈ products, a < 2 ^ width := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact scatter_product_bound width offset x hfit hx p
  have hbits : ∀ a ∈ bits, a < 2 ^ width := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    have h : 1 < 2 ^ width := Nat.one_lt_two_pow (by omega)
    split <;> omega
  have hones : ∀ a ∈ List.replicate positions.length 1, a < 2 ^ width := by
    intro a ha
    rw [(List.mem_replicate.mp ha).2]
    exact Nat.one_lt_two_pow (by omega)
  change ((x * pack width multipliers) >>> offset) &&& ones width positions.length =
    pack width bits
  rw [hmul]
  apply Nat.eq_of_testBit_eq
  intro i
  let j := i / width
  let t := i % width
  have ht : t < width := Nat.mod_lt _ (by omega)
  have hi : i = width * j + t := by
    dsimp only [j, t]
    rw [Nat.add_comm, Nat.mod_add_div]
  have maskBit : (ones width positions.length).testBit (width * j + t) =
      ((List.replicate positions.length 1)[j]?.getD 0).testBit t :=
    pack_testBit width _ hones j t ht
  rw [hi, Nat.testBit_and, maskBit, pack_testBit _ _ hbits j t ht,
    List.getElem?_replicate]
  by_cases hj : j < positions.length
  · simp only [if_pos hj, Option.getD_some, bits, List.getElem?_map,
      List.getElem?_eq_getElem hj, Option.map_some]
    by_cases ht0 : t = 0
    · rw [ht0, Nat.add_zero, Nat.testBit_one_zero, Bool.and_true, Nat.testBit_shiftRight]
      rw [Nat.add_comm offset, pack_testBit width products hproducts j offset hoffset]
      simp only [products, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
        Option.getD_some]
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      have hp := hpositions _ (List.getElem_mem hj)
      have hsub : offset - (offset - positions[j]) = positions[j] := by omega
      have hle : offset - positions[j] ≤ offset := Nat.sub_le _ _
      simp only [hle, decide_true, Bool.true_and, hsub]
      cases x.testBit positions[j] <;> rfl
    · have h0 : Nat.testBit 1 t = false := by
        exact Bool.eq_false_iff.mpr (mt Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht0)
      rw [h0, Bool.and_false]
      cases x.testBit positions[j] <;> simp [h0]
  · simp [hj, bits]

/-- The registers contain the packed input, the packed multiplier, the
target bit offset, and the repeated low-bit mask. -/
def scatterPackedBits : Program :=
  [.bin .mul 0 0 1, .bin .shr 0 0 2, .bin .and 0 0 3, .halt]

theorem scatterPackedBits_eval (w width offset x : ℕ) (positions : List ℕ)
    (hoffset : offset < width) (hfit : 2 * offset ≤ width) (hx : x < 2 ^ offset)
    (hwidth : width ≤ w) (hword : width * positions.length ≤ w)
    (hpositions : ∀ p ∈ positions, p ≤ offset) :
    let W := BitVec.ofNat w
    let factor := pack width (positions.map fun p => 2 ^ (offset - p))
    ((W x * W factor) >>> (W offset).toNat) &&& W (ones width positions.length) =
      W (pack width (positions.map fun p => if x.testBit p then 1 else 0)) := by
  intro W factor
  have hfactor : factor = pack width (positions.map fun p => 2 ^ (offset - p)) := rfl
  have hprod : x * factor < 2 ^ w := by
    rw [hfactor]
    rw [pack_mul_map, List.map_map]
    have hbound : ∀ a ∈ positions.map (fun p => x * 2 ^ (offset - p)), a < 2 ^ width := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact scatter_product_bound width offset x hfit hx p
    have hl := pack_bound width _ hbound
    simp only [List.length_map] at hl
    exact hl.trans_le (Nat.pow_le_pow_right (by decide) hword)
  have ho : offset < 2 ^ w := (hoffset.le.trans hwidth).trans_lt Nat.lt_two_pow_self
  have hshift : (W x * W factor) >>> (W offset).toNat = W ((x * factor) >>> offset) := by
    apply BitVec.eq_of_toNat_eq
    have ht : (x * factor) >>> offset < 2 ^ w := (Nat.shiftRight_le _ _).trans_lt hprod
    simp only [W, BitVec.ofNat_mul_ofNat, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt ht]
  have hres : W ((x * factor) >>> offset) &&& W (ones width positions.length) =
      W (pack width (positions.map fun p => if x.testBit p then 1 else 0)) := by
    dsimp only [W]
    rw [← BitVec.ofNat_and]
    exact congrArg (BitVec.ofNat w) (scatterBits_correct width offset x positions hoffset hfit hx hpositions)
  rw [hshift, hres]

set_option maxHeartbeats 500000 in
theorem scatterPackedBits_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width offset x : ℕ) (positions : List ℕ)
    (hoffset : offset < width) (hfit : 2 * offset ≤ width) (hx : x < 2 ^ offset)
    (hwidth : width ≤ w) (hword : width * positions.length ≤ w)
    (hpositions : ∀ p ∈ positions, p ≤ offset) :
    let W := BitVec.ofNat w
    let start := (((m.setReg 0 (.word (W x))).setReg 1 (.word
      (W (pack width (positions.map fun p => 2 ^ (offset - p)))))).setReg 2 (.word (W offset))).setReg 3
      (.word (W (ones width positions.length)))
    let f := run junk scatterPackedBits ω ⟨0, start, .running⟩ 4
    f.status = .halted ∧ f.mem.regs 0 = .word (W (pack width (positions.map fun p =>
      if x.testBit p then 1 else 0))) ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧
      f.mem.coin = m.coin := by
  intro W start f
  have hconv := scatterPackedBits_eval w width offset x positions hoffset hfit hx hwidth hword hpositions
  simp [f, start, W, run, Function.iterate_succ_apply', step, scatterPackedBits, Mem.setReg,
    Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_mul_ofNat, hconv]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

/-- The indices of the one bits, in the order used by the packed rows. -/
def selectedIndices (flags : List Bool) : Finset ℕ :=
  (Finset.range flags.length).filter (fun i => (flags[i]?.getD false) = true)

theorem mem_selectedIndices {flags : List Bool} {i : ℕ} :
    i ∈ selectedIndices flags ↔ i < flags.length ∧ flags[i]?.getD false = true := by
  simp [selectedIndices]

theorem spreadBits_spec (width : ℕ) (hwidth : 0 < width) (s : Finset ℕ) (i : ℕ) :
    (spreadBits width s).testBit i = true ↔ ∃ j ∈ s, width * j = i := by
  let f := fun j => width * j
  have hinj : Function.Injective f := fun _ _ e => Nat.eq_of_mul_eq_mul_left hwidth e
  have he : spreadBits width s = ∑ j ∈ s.image f, 2 ^ j := by
    rw [Finset.sum_image hinj.injOn]
    rfl
  rw [he, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow,
    Finset.mem_image]

theorem pack_flag_value (width : ℕ) (hwidth : 0 < width) (flags : List Bool) :
    pack width (flags.map (fun b => if b then 1 else 0)) = spreadBits width (selectedIndices flags) := by
  let xs := flags.map (fun b => if b then 1 else 0)
  have hwidth' : width ≠ 0 := hwidth.ne'
  have hbound : ∀ a ∈ xs, a < 2 ^ width := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    cases b
    · simpa only [Bool.false_eq_true, if_false] using Nat.two_pow_pos width
    · simpa only [if_true] using Nat.one_lt_two_pow hwidth'
  change pack width xs = spreadBits width (selectedIndices flags)
  apply Nat.eq_of_testBit_eq
  intro i
  let j := i / width
  let t := i % width
  have ht : t < width := Nat.mod_lt _ hwidth
  have hi : i = width * j + t := by
    dsimp only [j, t]
    rw [Nat.add_comm, Nat.mod_add_div]
  apply Bool.eq_iff_iff.mpr
  rw [hi, pack_testBit _ _ hbound j t ht, spreadBits_spec _ hwidth]
  have htst : (xs[j]?.getD 0).testBit t = true ↔
      j ∈ selectedIndices flags ∧ t = 0 := by
    simp only [xs, List.getElem?_map, mem_selectedIndices]
    by_cases hj : j < flags.length
    · rw [List.getElem?_eq_getElem hj]
      cases flags[j] <;> simp [hj, Nat.testBit_one_eq_true_iff_self_eq_zero]
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt hj)]
      simp [hj]
  rw [htst]
  constructor
  · rintro ⟨hmem, ht0⟩
    exact ⟨j, hmem, by rw [ht0, Nat.add_zero]⟩
  · rintro ⟨k, hk, he⟩
    have ht0 : t = 0 := by
      have hd := congrArg (· % width) he
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt ht, eq_comm] using hd
    rw [ht0, Nat.add_zero] at he
    have hjk := Nat.eq_of_mul_eq_mul_left hwidth he
    exact ⟨hjk ▸ hk, ht0⟩

/-- Together the two multiplications recover the selected bits in the
specified column order. The inputs can be the already packed bits from
the preceding block-shift stage. -/
theorem reorder_is_projection (width offset x : ℕ) (positions : List ℕ)
    (hoffset : offset < width) (hfit : 2 * offset ≤ width)
    (hcount : positions.length ≤ width) (hx : x < 2 ^ offset)
    (hpositions : ∀ p ∈ positions, p ≤ offset) :
    collectBits width positions.length (scatterBits width offset x positions) =
      FusionTrie.project positions x.testBit := by
  let bits := positions.map x.testBit
  have hwidth : 0 < width := Nat.zero_le offset |>.trans_lt hoffset
  have hlen : bits.length = positions.length := List.length_map _
  have hs : scatterBits width offset x positions = spreadBits width (selectedIndices bits) := by
    rw [scatterBits_correct width offset x positions hoffset hfit hx hpositions]
    simpa only [bits, List.map_map, Function.comp_def] using pack_flag_value width hwidth bits
  have hp : ∀ i ∈ selectedIndices bits, i < positions.length := by
    intro i hi
    exact hlen ▸ (mem_selectedIndices.mp hi).1
  have hproj : FusionTrie.project positions x.testBit = spreadBits 1 (selectedIndices bits) := by
    simpa only [FusionTrie.project, bits, List.map_map, Function.comp_def] using
      pack_flag_value 1 Nat.one_pos bits
  rw [hs, collectBits_correct width positions.length (selectedIndices bits) hwidth hcount hp, hproj]
  simp [spreadBits]

set_option maxHeartbeats 900000 in
theorem reorderPackedBits_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width offset x : ℕ) (positions : List ℕ) (hoffset : offset < width)
    (hfit : 2 * offset ≤ width) (hx : x < 2 ^ offset)
    (hwidth : width ≤ w) (hword : width * positions.length ≤ w)
    (hcount : positions.length ≤ width)
    (hpositions : ∀ p ∈ positions, p ≤ offset) :
    let n := positions.length
    let W := BitVec.ofNat w
    let start := m.putWords 0 [x, pack width (positions.map fun p => 2 ^ (offset - p)),
      offset, ones width n, collector width n, width * (n - 1), 2 ^ n - 1]
    let f := run junk reorderPackedBits ω ⟨0, start, .running⟩ 7
    f.status = .halted ∧ f.mem.regs 0 = .word (W (FusionTrie.project positions x.testBit)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro n W start f
  let flags := positions.map x.testBit
  let indices := selectedIndices flags
  let scattered := W (spreadBits width indices)
  have hpos : 0 < width := (Nat.zero_le offset).trans_lt hoffset
  have hlen : flags.length = n := List.length_map _
  have hi : ∀ i ∈ indices, i < n := fun i h => hlen ▸ (mem_selectedIndices.mp h).1
  have hp : n - 1 + 1 = n ∨ n = 0 := by omega
  have hfinal : width * (n - 1) + n ≤ w := by
    rcases hp with he | he
    · have hh : width * (n - 1) + width ≤ w := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, he]
        exact hword
      exact (Nat.add_le_add_left hcount _).trans hh
    · simp [he]
  have hscat : W (pack width (positions.map fun p => if x.testBit p then 1 else 0)) =
      scattered := by
    apply congrArg W
    simpa only [indices, flags, List.map_map, Function.comp_def] using pack_flag_value width hpos flags
  have hprojNat : (∑ i ∈ indices, 2 ^ i) = FusionTrie.project positions x.testBit := by
    have he := pack_flag_value 1 Nat.one_pos flags
    simpa only [indices, flags, List.map_map, Function.comp_def, FusionTrie.project,
      spreadBits, Nat.one_mul] using he.symm
  have hsc := (scatterPackedBits_eval w width offset x positions hoffset hfit hx hwidth hword hpositions).trans hscat
  have hcol := (collectPackedBits_eval w width n indices hpos hcount hi hfinal).trans
    (congrArg W hprojNat)
  dsimp only [n, W, scattered] at hsc hcol
  simp [f, start, n, W, run, Function.iterate_succ_apply', step, reorderPackedBits, Mem.setReg,
    Function.update, Mem.putWords, BinOp.eval, -BitVec.toNat_ofNat, hsc, hcol]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

@[simp] theorem mem_bitSupport {x i : ℕ} : i ∈ bitSupport x ↔ x.testBit i = true := by
  simp [bitSupport]

theorem bitSupport_shiftLeft (x s : ℕ) :
    bitSupport (x <<< s) = (bitSupport x).image (· + s) := by
  ext i
  simp only [Finset.mem_image, mem_bitSupport, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hm⟩
    exact ⟨i - s, hm, Nat.sub_add_cancel hi⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨by omega, by simpa only [Nat.add_sub_cancel] using hj⟩

theorem disjoint_bits_iff (x y : ℕ) :
    Disjoint (bitSupport x) (bitSupport y) ↔ x &&& y = 0 := by
  rw [Finset.disjoint_left]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    exact Bool.eq_false_iff.mpr (fun he =>
      h (mem_bitSupport.mpr (Bool.and_eq_true_iff.mp he).1)
        (mem_bitSupport.mpr (Bool.and_eq_true_iff.mp he).2))
  · intro h i hx hy
    have he := congrArg (fun a : ℕ => a.testBit i) h
    simp [Nat.testBit_and, mem_bitSupport.mp hx, mem_bitSupport.mp hy] at he

/-- Every existing bit and every new bit together forbid at most one
translation. One more candidate than the product of the support sizes
is enough to find a disjoint translation. -/
theorem exists_disjoint_shift (x outside count : ℕ)
    (h : (bitSupport x).card * (bitSupport outside).card < count) :
    ∃ s < count, (x <<< s) &&& outside = 0 := by
  let excluded := ((bitSupport x) ×ˢ (bitSupport outside)).image (fun p => p.2 - p.1)
  have hcard : excluded.card < (Finset.range count).card := by
    rw [Finset.card_range]
    refine lt_of_le_of_lt ?_ h
    exact Finset.card_image_le.trans_eq (Finset.card_product _ _)
  obtain ⟨s, hs, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨s, Finset.mem_range.mp hs, (disjoint_bits_iff _ _).mp ?_⟩
  rw [bitSupport_shiftLeft, Finset.disjoint_left]
  intro i hi ho
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  apply hn
  apply Finset.mem_image.mpr
  exact ⟨(j, j + s), Finset.mem_product.mpr ⟨hj, ho⟩, Nat.add_sub_cancel_left _ _⟩

theorem shift_budget_from_sparse_support (x outside k : ℕ) (hk : 2 ≤ k)
    (hbits : (bitSupport x).card + (bitSupport outside).card ≤ k) :
    (bitSupport x).card * (bitSupport outside).card < k ^ 2 / 2 := by
  let a := (bitSupport x).card
  let b := (bitSupport outside).card
  have hpos : 4 ≤ k ^ 2 := by nlinarith
  have hprod : 4 * a * b ≤ k ^ 2 := by
    have hab : a + b ≤ k := hbits
    have hle : (a + b) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hab 2
    zify at hle ⊢
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  have hmul : 4 * (a * b) ≤ k ^ 2 := by simpa only [← mul_assoc] using hprod
  change a * b < k ^ 2 / 2
  omega

/-- A block reset among a total of at most k significant bits can use
fewer than k²/2 shifts. -/
theorem exists_shift_from_sparse_support (x outside k : ℕ) (hk : 2 ≤ k)
    (hbits : (bitSupport x).card + (bitSupport outside).card ≤ k) :
    ∃ s < k ^ 2 / 2, (x <<< s) &&& outside = 0 :=
  exists_disjoint_shift x outside _ (shift_budget_from_sparse_support x outside k hk hbits)

private theorem pack_zeros (r count : ℕ) : pack r (List.replicate count 0) = 0 := by
  induction count with
  | zero => simp [pack]
  | succ n ih => simp only [List.replicate_succ, pack, ih, mul_zero, Nat.zero_add]

set_option maxHeartbeats 800000 in
/-- The mask selector treats the translated copies of the local block
as the care fields and the all-zero array as the branch fields. It
selects the largest collision-free shift in constant time. -/
theorem select_shift_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r x outside count : ℕ) (hr : 0 < r) (hw : r ≤ w) (hfit : r * count ≤ w)
    (ho : outside < 2 ^ (r - 1))
    (hx : ∀ s < count, x <<< s < 2 ^ (r - 1))
    (hex : (bitSupport x).card * (bitSupport outside).card < count) :
    let shifts := (List.range count).map (fun s => x <<< s)
    let W := BitVec.ofNat w
    let start := (((((m.setReg 0 (.word (W outside))).setReg 1 (.word (W 0))).setReg 2
      (.word (W (pack r shifts)))).setReg 3 (.word (W (ones r count)))).setReg 4
      (.word (W (guards r count)))).setReg 5 (.word (W r))
    let f := run junk matchRows ω ⟨0, start, .running⟩ 15
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ s < count, f.mem.regs 0 = .word (W (s + 1)) ∧ (x <<< s) &&& outside = 0 := by
  intro shifts W start f
  let zeros := List.replicate count 0
  have hzeros : pack r zeros = 0 := pack_zeros r count
  have hb : ∀ a ∈ zeros, a < 2 ^ (r - 1) := by
    intro a ha
    rw [(List.mem_replicate.mp ha).2]
    exact Nat.two_pow_pos _
  have hc : ∀ a ∈ shifts, a < 2 ^ (r - 1) := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    exact hx s (List.mem_range.mp hs)
  have hrow (i : ℕ) (hi : i < count) :
      rowMatchesAt outside zeros shifts i ↔ (x <<< i) &&& outside = 0 := by
    have hz : zeros[i]? = some 0 := List.getElem?_replicate_of_lt hi
    have hs : shifts[i]? = some (x <<< i) := by
      simp [shifts, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hi : i < (List.range count).length)]
    rw [rowMatchesAt, hz, hs]
    constructor
    · rintro ⟨b, c, eb, ec, hm⟩
      have eb' := Option.some.inj eb
      have ec' := Option.some.inj ec
      subst b
      subst c
      simpa [rowMatches, Nat.and_comm] using hm
    · intro hm
      exact ⟨0, x <<< i, rfl, rfl, by simpa [rowMatches, Nat.and_comm] using hm⟩
  have hspec : f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ k ≤ count, f.mem.regs 0 = .word (W k) ∧ (∀ i, rowMatchesAt outside zeros shifts i → i < k) ∧
        (0 < k → rowMatchesAt outside zeros shifts (k - 1)) := by
    simpa only [f, start, W, hzeros, show zeros.length = count by simp [zeros]] using
      matchRows_correct junk ω m r outside zeros shifts hr hw (by simpa only [zeros, List.length_replicate] using hfit)
        (by simp [zeros, shifts]) ho hb hc
  obtain ⟨hh, hheap, hn, hcoin, k, hk, hout, hmax, hfound⟩ := hspec
  obtain ⟨j, hj, hclean⟩ := exists_disjoint_shift x outside count hex
  have hkp : 0 < k := (Nat.zero_le j).trans_lt (hmax j ((hrow j hj).mpr hclean))
  have hkpos : k - 1 < count := (Nat.sub_lt hkp Nat.one_pos).trans_le hk
  have heq : k = k - 1 + 1 := (Nat.sub_add_cancel hkp).symm
  exact ⟨hh, hheap, hn, hcoin, k - 1, hkpos, hout.trans (congrArg (fun n => Val.word (W n)) heq),
    (hrow _ hkpos).mp (hfound hkp)⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

theorem bitSupport_sum_disjoint (s : Finset ℕ) (f : ℕ → ℕ)
    (h : (↑s : Set ℕ).PairwiseDisjoint (fun i => bitSupport (f i))) :
    bitSupport (∑ i ∈ s, f i) = s.biUnion (fun i => bitSupport (f i)) := by
  have he : (∑ j ∈ s.biUnion (fun i => bitSupport (f i)), 2 ^ j) = ∑ i ∈ s, f i := by
    rw [Finset.sum_biUnion h]
    apply Finset.sum_congr rfl
    intro i hi
    exact Finset.sum_toFinset_bitIndices_two_pow (f i)
  rw [← he, bitSupport, Finset.toFinset_bitIndices_sum_two_pow]

theorem mem_blockBits {b x i j : ℕ} :
    j ∈ bitSupport (blockBits b x i) ↔ j < b ∧ x.testBit (b * i + j) = true := by
  simp only [blockBits, mem_bitSupport, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true_iff, decide_eq_true_eq, and_comm]

theorem mem_shifted_block {b x i s j : ℕ} :
    j ∈ bitSupport (blockBits b x i <<< s) ↔
      ∃ k < b, x.testBit (b * i + k) = true ∧ k + s = j := by
  rw [bitSupport_shiftLeft, Finset.mem_image]
  simp only [mem_blockBits, and_assoc]

/-- Disjoint shifted supports of the significance mask certify exact
movement of every selected input bit during the first packing stage. -/
theorem sparsePack_testBit (b n mask x p : ℕ) (shift : ℕ → ℕ) (hb : 0 < b)
    (hp : p / b < n) (hmask : mask.testBit p = true)
    (hdis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits b mask i <<< shift i))) :
    (sparsePack b n mask x shift).testBit (p % b + shift (p / b)) = x.testBit p := by
  let f := fun i => blockBits b (x &&& mask) i <<< shift i
  let g := fun i => blockBits b mask i <<< shift i
  have hsubset (i : ℕ) : bitSupport (f i) ⊆ bitSupport (g i) := by
    intro v hv
    obtain ⟨j, hj, ht, hpos⟩ := mem_shifted_block.mp hv
    rw [Nat.testBit_and, Bool.and_eq_true_iff] at ht
    exact mem_shifted_block.mpr ⟨j, hj, ht.2, hpos⟩
  have hdf : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun i => bitSupport (f i)) := by
    intro i hi j hj hij
    exact (hdis hi hj hij).mono (hsubset i) (hsubset j)
  let i := p / b
  let t := p % b
  have ht : t < b := Nat.mod_lt _ hb
  have hpos : b * i + t = p := (Nat.add_comm _ _).trans (Nat.mod_add_div _ _)
  have him : i ∈ Finset.range n := Finset.mem_range.mpr hp
  have hv : t + shift i ∈ bitSupport (g i) :=
    mem_shifted_block.mpr ⟨t, ht, hpos.symm ▸ hmask, rfl⟩
  apply Bool.eq_iff_iff.mpr
  rw [← mem_bitSupport]
  change t + shift i ∈ bitSupport (∑ j ∈ Finset.range n, f j) ↔ _
  rw [bitSupport_sum_disjoint (Finset.range n) f hdf, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hm⟩
    have he : j = i := by
      by_contra hne
      exact (Finset.disjoint_left.mp (hdis hj him hne)) (hsubset j hm) hv
    subst j
    obtain ⟨k, hk, hx, hki⟩ := mem_shifted_block.mp hm
    have heq : k = t := Nat.add_right_cancel hki
    rw [heq, hpos, Nat.testBit_and, hmask, Bool.and_true] at hx
    exact hx
  · intro hx
    refine ⟨i, him, mem_shifted_block.mpr ⟨t, ht, ?_, rfl⟩⟩
    rw [hpos, Nat.testBit_and, hx, hmask, Bool.and_self]

/-- Exact projection after the three multiply-and-mask stages. The
shifted supports need only be disjoint for the significance mask,
so the same shifts work for every query. -/
theorem three_stage_projection (b n mask x width offset : ℕ) (shift : ℕ → ℕ)
    (positions : List ℕ) (hb : 0 < b)
    (hpos : ∀ p ∈ positions, p / b < n ∧ mask.testBit p = true)
    (hdis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits b mask i <<< shift i)))
    (hoffset : offset < width) (hr : 2 * offset ≤ width)
    (hcard : positions.length ≤ width)
    (hpacked : sparsePack b n mask x shift < 2 ^ offset)
    (hmove : ∀ p ∈ positions, p % b + shift (p / b) ≤ offset) :
    let moved := positions.map (fun p => p % b + shift (p / b))
    let packed := sparsePack b n mask x shift
    collectBits width positions.length (scatterBits width offset packed moved) =
      FusionTrie.project positions x.testBit := by
  intro moved packed
  have hlen : moved.length = positions.length := List.length_map _
  have hmoved : ∀ j ∈ moved, j ≤ offset := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
    exact hmove p hp
  rw [← hlen, reorder_is_projection width offset packed moved hoffset hr
    (hlen.symm ▸ hcard) hpacked hmoved]
  simp only [FusionTrie.project, moved, List.map_map, Function.comp_def]
  apply congrArg (pack 1)
  apply List.map_congr_left
  intro p hp
  have h := hpos p hp
  rw [sparsePack_testBit b n mask x p shift hb h.1 h.2 hdis]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

theorem blockBits_lt (b x i : ℕ) : blockBits b x i < 2 ^ b := by
  unfold blockBits
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem pack_blockBits (b n x : ℕ) (hb : 0 < b) (hx : x < 2 ^ (b * n)) :
    pack b ((List.range n).map (blockBits b x)) = x := by
  let xs := (List.range n).map (blockBits b x)
  have hxs : ∀ z ∈ xs, z < 2 ^ b := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    exact blockBits_lt _ _ _
  change pack b xs = x
  apply Nat.eq_of_testBit_eq
  intro v
  let j := v / b
  let t := v % b
  have ht : t < b := Nat.mod_lt _ hb
  have hv : v = b * j + t := (Nat.mod_add_div v b).symm.trans (Nat.add_comm _ _)
  rw [hv, pack_testBit b xs hxs j t ht]
  by_cases hj : j < n
  · have hlen : j < (List.range n).length := by simpa using hj
    simp only [xs, List.getElem?_map, List.getElem?_eq_getElem hlen, List.getElem_range,
      Option.map_some, Option.getD_some, blockBits, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one, ht, decide_true, Bool.and_true]
  · have hlen : (List.range n).length ≤ j := by simpa using Nat.le_of_not_gt hj
    have hle : b * n ≤ b * j + t :=
      (Nat.mul_le_mul_left b (Nat.le_of_not_gt hj)).trans (Nat.le_add_right _ _)
    have hp : x < 2 ^ (b * j + t) := hx.trans_le (Nat.pow_le_pow_right (by decide) hle)
    simp only [xs, List.getElem?_map, List.getElem?_eq_none hlen, Option.map_none, Option.getD_none,
      Nat.zero_testBit, Nat.testBit_lt_two_pow hp]

/-- Combining adjacent blocks is exactly a raw word split at twice the
individual block width. -/
theorem pairedBlocks_of_word (b n x : ℕ) (hb : 0 < b) (hx : x < 2 ^ (2 * b * n)) :
    pairedBlocks b n (fun i => blockBits b x (2 * i)) (fun i => blockBits b x (2 * i + 1)) = x := by
  calc
    pairedBlocks b n (fun i => blockBits b x (2 * i)) (fun i => blockBits b x (2 * i + 1)) =
      pack (2 * b) ((List.range n).map (blockBits (2 * b) x)) := by
        unfold pairedBlocks
        apply congrArg (pack (2 * b))
        apply List.map_congr_left
        intro i hi
        have h₁ : b * (2 * i) = 2 * b * i := by ring
        have h₂ : b * (2 * i + 1) = 2 * b * i + b := by ring
        simp only [blockBits, h₁, h₂, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
        rw [pow_add, ← Nat.div_div_eq_div_mul]
        let B := 2 ^ b
        let z := x / 2 ^ (2 * b * i)
        change B * (z / B % B) + z % B = z % 2 ^ (2 * b)
        rw [two_mul b, pow_add]
        change B * (z / B % B) + z % B = z % (B * B)
        rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mod_of_dvd z (dvd_mul_right B B)]
        exact Nat.div_add_mod _ _
    _ = x := pack_blockBits _ _ _ (by omega) hx

theorem sum_pairs (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, f (2 * i)) + (∑ i ∈ Finset.range n, f (2 * i + 1)) =
      ∑ i ∈ Finset.range (2 * n), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    ac_rfl

/-- The two convolution sums are the even and odd terms of the same
sparse packing. Neither parity requires a traversal at query time. -/
theorem parity_sums_sparsePack (b n mask x : ℕ) (shift : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, blockBits b (x &&& mask) (2 * i) * 2 ^ shift (2 * i)) +
    (∑ i ∈ Finset.range n, blockBits b (x &&& mask) (2 * i + 1) * 2 ^ shift (2 * i + 1)) =
    sparsePack b (2 * n) mask x shift := by
  simpa only [sparsePack, Nat.shiftLeft_eq] using
    sum_pairs n (fun i => blockBits b (x &&& mask) i * 2 ^ shift i)

theorem sparsePack_bound {b n mask x offset : ℕ} (shift : ℕ → ℕ)
    (hdis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits b mask i <<< shift i)))
    (hshift : ∀ i < n, b + shift i ≤ offset) :
    sparsePack b n mask x shift < 2 ^ offset := by
  let f := fun i => blockBits b (x &&& mask) i <<< shift i
  let g := fun i => blockBits b mask i <<< shift i
  have hsub (i : ℕ) : bitSupport (f i) ⊆ bitSupport (g i) := by
    intro j hj
    obtain ⟨p, hp, hb, he⟩ := mem_shifted_block.mp hj
    rw [Nat.testBit_and, Bool.and_eq_true_iff] at hb
    exact mem_shifted_block.mpr ⟨p, hp, hb.2, he⟩
  have hf : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun i => bitSupport (f i)) :=
    fun i hi j hj hne => (hdis hi hj hne).mono (hsub i) (hsub j)
  have hsup : ∀ v ∈ bitSupport (sparsePack b n mask x shift), v < offset := by
    intro v hv
    change v ∈ bitSupport (∑ i ∈ Finset.range n, f i) at hv
    rw [bitSupport_sum_disjoint _ _ hf, Finset.mem_biUnion] at hv
    obtain ⟨i, hi, hm⟩ := hv
    obtain ⟨t, ht, _, rfl⟩ := mem_shifted_block.mp hm
    have hs := hshift i (Finset.mem_range.mp hi)
    omega
  have he : sparsePack b n mask x shift % 2 ^ offset = sparsePack b n mask x shift := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    cases hi : (sparsePack b n mask x shift).testBit i with
    | false => simp
    | true => simp [hsup i (mem_bitSupport.mpr hi)]
  rw [← he]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement

namespace FusionFields

attribute [local irreducible] run

open scoped BigOperators

set_option maxHeartbeats 1200000 in
theorem ProjectionLayout.Valid.first_correct {L : ProjectionLayout} {w : ℕ}
    (h : L.Valid w) (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) (x : ℕ) :
    let s := m.putWords 0 ((x &&& L.mask) :: L.firstWords)
    let f := run junk packMaskedBlocks ω ⟨0, s, .running⟩ 12
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (L.packed x)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro s f
  let u := x &&& L.mask
  let b := L.blockWidth
  let n := L.pairs
  let f0 := fun i => blockBits b u (2 * i)
  let f1 := fun i => blockBits b u (2 * i + 1)
  let g0 := fun i => 2 ^ L.shift (2 * i)
  let g1 := fun i => 2 ^ L.shift (2 * i + 1)
  let B := 2 ^ b - 1
  let G := 2 ^ L.maxShift
  have hu : u < 2 ^ (2 * b * n) := Nat.and_lt_two_pow _ h.mask_fit
  have hpair := pairedBlocks_of_word b n u h.block_pos hu
  have hf0 (i : ℕ) : f0 i ≤ B := by
    have t : f0 i < 2 ^ b := by
      dsimp only [f0, blockBits]
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    exact Nat.le_sub_one_of_lt t
  have hf1 (i : ℕ) : f1 i ≤ B := by
    have t : f1 i < 2 ^ b := by
      dsimp only [f1, blockBits]
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    exact Nat.le_sub_one_of_lt t
  have hg0 (i : ℕ) (hi : i < n) : g0 i ≤ G :=
    Nat.pow_le_pow_right (by decide) (h.shifts_fit _ (by omega))
  have hg1 (i : ℕ) (hi : i < n) : g1 i ≤ G :=
    Nat.pow_le_pow_right (by decide) (h.shifts_fit _ (by omega))
  have hB : B < 2 ^ b := Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
  have hG : G < 2 ^ b := Nat.pow_lt_pow_right (by decide) h.maxShift_lt
  let input := pairedBlocks b n f0 f1
  let mult := pairedBlocks b n (fun i => g0 (n - 1 - i)) (fun i => g1 (n - 1 - i))
  let expected := m.putWords 0 [input, mult, evenBlockMask b n, b, 2 * b * (n - 1), 2 ^ (2 * b) - 1]
  let v := run junk packMaskedBlocks ω ⟨0, expected, .running⟩ 12
  have hout : v.status = .halted ∧ v.mem.regs 0 =
      .word (BitVec.ofNat w ((∑ i ∈ Finset.range n, f0 i * g0 i) +
        ∑ i ∈ Finset.range n, f1 i * g1 i)) ∧
      v.mem.heap = m.heap ∧ v.mem.next = m.next ∧ v.mem.coin = m.coin :=
    packMaskedBlocks_correct junk ω m b n f0 g0 f1 g1 B G B G h.block_pos h.pairs_pos
      (fun i _ => hf0 i) hg0 (fun i _ => hf1 i) hg1 hB hG hB hG h.carry_bound h.input_fit
  have hsum : (∑ i ∈ Finset.range n, f0 i * g0 i) + (∑ i ∈ Finset.range n, f1 i * g1 i) =
      L.packed x := parity_sums_sparsePack b n L.mask x L.shift
  have hpair' : input = u := hpair
  have hstart : expected = s := by
    dsimp only [expected, s, ProjectionLayout.firstWords]
    rw [hpair'] <;> rfl
  have hrun : v = f := congrArg
    (fun mem => run junk packMaskedBlocks ω ⟨0, mem, .running⟩ 12) hstart
  rw [← hrun]
  exact ⟨hout.1, hout.2.1.trans (congrArg (fun n => Val.word (BitVec.ofNat w n)) hsum), hout.2.2⟩

set_option maxHeartbeats 1200000 in
theorem ProjectionLayout.Valid.second_correct {L : ProjectionLayout} {w : ℕ}
    (h : L.Valid w) (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) (x : ℕ) :
    let s := m.putWords 0 (L.packed x :: L.secondWords)
    let f := run junk reorderPackedBits ω ⟨0, s, .running⟩ 7
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (FusionTrie.project L.positions x.testBit)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro s f
  let b := L.blockWidth
  have hm : L.moved.length = L.positions.length := List.length_map _
  have hshift : ∀ i < 2 * L.pairs, b + L.shift i ≤ L.bitOffset :=
    fun i hi => (Nat.add_le_add_left (h.shifts_fit i hi) _).trans h.packed_fit
  have hp : L.packed x < 2 ^ L.bitOffset := sparsePack_bound L.shift h.disjoint hshift
  have hmove (p : ℕ) (hp : p ∈ L.positions) :
      p % b + L.shift (p / b) ≤ L.bitOffset := by
    have hb : p % b < b := Nat.mod_lt p h.block_pos
    exact (Nat.add_le_add_right hb.le _).trans (hshift (p / b) (h.support p hp).1)
  have hpm : ∀ j ∈ L.moved, j ≤ L.bitOffset := by
    intro j hj
    obtain ⟨p, hi, rfl⟩ := List.mem_map.mp hj
    exact hmove p hi
  let vals := L.moved.length
  let expected := m.putWords 0 [L.packed x, pack L.flagsWidth (L.moved.map fun p => 2 ^ (L.bitOffset - p)),
    L.bitOffset, ones L.flagsWidth vals, collector L.flagsWidth vals,
    L.flagsWidth * (vals - 1), 2 ^ vals - 1]
  let v := run junk reorderPackedBits ω ⟨0, expected, .running⟩ 7
  have hout : v.status = .halted ∧ v.mem.regs 0 =
      .word (BitVec.ofNat w (FusionTrie.project L.moved (L.packed x).testBit)) ∧
      v.mem.heap = m.heap ∧ v.mem.next = m.next ∧ v.mem.coin = m.coin :=
    reorderPackedBits_correct junk ω m L.flagsWidth L.bitOffset (L.packed x) L.moved
      h.offset_lt h.scatter_fit hp h.flags_fit (by simpa only [hm] using h.width_fit)
      (by simpa only [hm] using h.count_fit) hpm
  have ht : FusionTrie.project L.moved (L.packed x).testBit =
      FusionTrie.project L.positions x.testBit := by
    simp only [FusionTrie.project, ProjectionLayout.moved, List.map_map, Function.comp_def]
    apply congrArg (pack 1)
    apply List.map_congr_left
    intro p hp
    have hx := h.support p hp
    rw [show (L.packed x).testBit (p % b + L.shift (p / b)) = x.testBit p from
      sparsePack_testBit b (2 * L.pairs) L.mask x p L.shift h.block_pos hx.1 hx.2 h.disjoint]
  have hstart : expected = s := by
    dsimp only [expected, vals, s, ProjectionLayout.secondWords]
    rw [hm]
  have hrun : v = f := congrArg
    (fun mem => run junk reorderPackedBits ω ⟨0, mem, .running⟩ 7) hstart
  rw [← hrun]
  exact ⟨hout.1, hout.2.1.trans (congrArg (fun n => Val.word (BitVec.ofNat w n)) ht), hout.2.2⟩

end FusionFields
end DynStrings.Supplement


namespace DynStrings.Supplement.FusionFields

private theorem pack_scale (width scale : ℕ) (xs : List ℕ) :
    pack width (xs.map (scale * ·)) = scale * pack width xs := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [List.map_cons, pack, ih]
    ring

/-- Shift a plane of row flags from the guard position to the indicated
column without moving any flag into an adjacent row. -/
theorem move_match_flags (width query column : ℕ) (bs cs : List ℕ)
    (hcol : column ≤ width - 1) :
    pack width (bs.zipWith (fun b c => if rowMatches query b c then 2 ^ (width - 1)
      else 0) cs) >>> (width - 1 - column) =
    pack width (bs.zipWith (fun b c => if rowMatches query b c then 2 ^ column else 0) cs) := by
  let flags := bs.zipWith (fun b c => if rowMatches query b c then 2 ^ column else 0) cs
  let gap := width - 1 - column
  have hpow : 2 ^ gap * 2 ^ column = 2 ^ (width - 1) := by
    rw [← pow_add, Nat.sub_add_cancel hcol]
  have he : flags.map (2 ^ gap * ·) =
      bs.zipWith (fun b c => if rowMatches query b c then 2 ^ (width - 1) else 0) cs := by
    unfold flags
    rw [List.map_zipWith]
    congr 1
    ext b c
    by_cases h : rowMatches query b c <;> simp [h, hpow]
  rw [← he, pack_scale, Nat.shiftRight_eq_div_pow, Nat.mul_comm, Nat.mul_div_cancel _ (by positivity)]

/-- The one-word comparison supplies a selective bit insertion mask
for any column below the guards. -/
theorem match_column (width query column : ℕ) (bs cs : List ℕ) (hw : 0 < width)
    (hcol : column < width - 1) (hl : bs.length = cs.length)
    (hq : query < 2 ^ (width - 1))
    (hb : ∀ b ∈ bs, b < 2 ^ (width - 1))
    (hc : ∀ c ∈ cs, c < 2 ^ (width - 1)) :
    let g := guards width bs.length
    let rep := ones width bs.length
    let e := ((query * rep) ^^^ pack width bs) &&& pack width cs
    (((((e + g) - rep) ^^^ g) &&& g) >>> (width - 1 - column)) =
      pack width (bs.zipWith (fun b c => if rowMatches query b c then 2 ^ column else 0) cs) := by
  intro g rep e
  have h := congrArg (· >>> (width - 1 - column)) (match_mask width query bs cs hw hl hq hb hc)
  exact h.trans (move_match_flags width query column bs cs hcol.le)

/-- Build the repeated low-bit word from its geometric-sum formula. The
formula also covers zero rows. -/
theorem repeat_word_division (width count : ℕ) (hw : 0 < width) :
    (2 ^ (width * count) - 1) / (2 ^ width - 1) = ones width count := by
  have hd : 2 ^ width - 1 + 1 = 2 ^ width := Nat.sub_add_cancel (Nat.two_pow_pos width)
  have hprod : 2 ^ (width * count) = (2 ^ width - 1) * ones width count + 1 := by
    induction count with
    | zero => simp [ones, pack]
    | succ k ih =>
      rw [Nat.mul_succ, pow_add, ih]
      change ((2 ^ width - 1) * ones width k + 1) * 2 ^ width =
        (2 ^ width - 1) * (2 ^ width * ones width k + 1) + 1
      have hbase : ((2 ^ width - 1) + 1) * 2 ^ width = 2 ^ width * 2 ^ width :=
        congrArg (· * 2 ^ width) hd
      nlinarith only [hd, hbase]
  have hpos : 0 < 2 ^ width - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hw.ne')
  rw [hprod, Nat.add_sub_cancel, Nat.mul_comm, Nat.mul_div_cancel _ hpos]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

theorem pack_read_field (r x : ℕ) (a b : List ℕ)
    (ha : ∀ y ∈ a, y < 2 ^ r) (hx : x < 2 ^ r) :
    (pack r (a ++ x :: b) >>> (r * a.length)) &&& (2 ^ r - 1) = x := by
  rw [(pack_split r a (x :: b) ha).2, pack, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hx]

private theorem pack_zeros_replacement (r n : ℕ) : pack r (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, pack, ih, Nat.mul_zero, Nat.zero_add]

private theorem zip_xor_zeros (xs : List ℕ) :
    xs.zipWith (· ^^^ ·) (List.replicate xs.length 0) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, Nat.xor_zero, ih]

/-- The xor of the old field and its replacement changes exactly the
selected field when shifted back into its position. -/
theorem pack_xor_replace (r x y : ℕ) (a b : List ℕ) (hr : 0 < r)
    (ha : ∀ v ∈ a, v < 2 ^ r) (hb : ∀ v ∈ b, v < 2 ^ r) (hx : x < 2 ^ r) (hy : y < 2 ^ r) :
    pack r (a ++ x :: b) ^^^ ((x ^^^ y) <<< (r * a.length)) = pack r (a ++ y :: b) := by
  let tmp := List.replicate a.length 0 ++ (x ^^^ y) :: List.replicate b.length 0
  have htmp : pack r tmp = (x ^^^ y) <<< (r * a.length) := by
    simp [tmp, pack_append, pack_zeros_replacement, pack, Nat.shiftLeft_eq, Nat.mul_comm]
  have hxs : ∀ v ∈ a ++ x :: b, v < 2 ^ r := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ha _ hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact hx
      · exact hb _ hv
  have ht : ∀ v ∈ tmp, v < 2 ^ r := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · rw [(List.mem_replicate.mp hv).2]
      exact Nat.two_pow_pos _
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact Nat.xor_lt_two_pow hx hy
      · rw [(List.mem_replicate.mp hv).2]
        exact Nat.two_pow_pos _
  rw [← htmp, pack_xor _ hr _ _ (by simp [tmp]) hxs ht]
  apply congrArg (pack r)
  change (a ++ x :: b).zipWith (· ^^^ ·)
    (List.replicate a.length 0 ++ (x ^^^ y) :: List.replicate b.length 0) = a ++ y :: b
  rw [List.zipWith_append (by simp), zip_xor_zeros, List.zipWith_cons_cons,
    zip_xor_zeros, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

set_option maxHeartbeats 900000 in
theorem replacePackedField_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r x y : ℕ) (a b : List ℕ) (hr : 0 < r) (hfit : r * (a ++ x :: b).length ≤ w)
    (ha : ∀ v ∈ a, v < 2 ^ r) (hb : ∀ v ∈ b, v < 2 ^ r) (hx : x < 2 ^ r) (hy : y < 2 ^ r) :
    let p := r * a.length
    let input := pack r (a ++ x :: b)
    let W := BitVec.ofNat w
    let start := (((m.setReg 0 (.word (W input))).setReg 1 (.word (W p))).setReg 2
      (.word (W r))).setReg 3 (.word (W y))
    let f := run junk replacePackedField ω ⟨0, start, .running⟩ 9
    f.status = .halted ∧ f.mem.regs 0 = .word (W (pack r (a ++ y :: b))) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro p input W start f
  have hd : r * (a ++ x :: b).length = p + r + r * b.length := by
    simp only [p, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_succ]
    omega
  have hw : 0 < w := by rw [hd] at hfit; omega
  have hw_r : r < 2 ^ w := (show r ≤ w by rw [hd] at hfit; omega).trans_lt Nat.lt_two_pow_self
  have hw_p : p < 2 ^ w := (show p ≤ w by rw [hd] at hfit; omega).trans_lt Nat.lt_two_pow_self
  have hxs : ∀ v ∈ a ++ x :: b, v < 2 ^ r := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ha _ hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact hx
      · exact hb _ hv
  have hinput : input < 2 ^ w :=
    (pack_bound r _ hxs).trans_le (Nat.pow_le_pow_right (by decide) hfit)
  have hmask : (1#w <<< (W r).toNat) - 1#w = W (2 ^ r - 1) := word_mask w r hw hw_r
  have hs : W input >>> (W p).toNat = W (input >>> p) := word_shr w input p hinput hw_p
  have hrx : W (input >>> p) &&& W (2 ^ r - 1) = W x := by
    dsimp only [W]
    rw [← BitVec.ofNat_and]
    exact congrArg W (pack_read_field r x a b ha hx)
  have hxy : W x ^^^ W y = W (x ^^^ y) := BitVec.ofNat_xor.symm
  have hshift : W (x ^^^ y) <<< (W p).toNat = W ((x ^^^ y) <<< p) := word_shl w _ p hw_p
  have hout : W input ^^^ W ((x ^^^ y) <<< p) = W (pack r (a ++ y :: b)) := by
    dsimp only [W]
    rw [← BitVec.ofNat_xor]
    exact congrArg W (pack_xor_replace r x y a b hr ha hb hx hy)
  dsimp only [W] at hmask hs hrx hxy hshift hout
  simp [f, start, W, run, Function.iterate_succ_apply', replacePackedField, step, Mem.setReg,
    Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_xor, -BitVec.ofNat_pow,
    hmask, hs, hrx, hxy, hshift, hout]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

def outsidePack (b n mask skip : ℕ) (shift : ℕ → ℕ) : ℕ :=
  ∑ j ∈ (Finset.range n).erase skip, blockBits b mask j <<< shift j

private theorem outsidePack_spec {b n mask skip : ℕ} {shift : ℕ → ℕ}
    (hdis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits b mask i <<< shift i))) :
    bitSupport (outsidePack b n mask skip shift) =
      ((Finset.range n).erase skip).biUnion (fun i => bitSupport (blockBits b mask i <<< shift i)) := by
  apply bitSupport_sum_disjoint
  exact fun i hi j hj hne =>
    hdis (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj) hne

/-- Changing the mask at one input bit affects only its own block. -/
theorem blockBits_or_one_other (b mask p i : ℕ) (hb : 0 < b) (hi : i ≠ p / b) :
    blockBits b (mask ||| 2 ^ p) i = blockBits b mask i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [blockBits, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  by_cases hj : j < b
  · have he : p ≠ b * i + j := by
      intro he
      apply hi
      rw [he, Nat.mul_add_div hb, Nat.div_eq_of_lt hj, Nat.add_zero]
    simp [hj, he]
  · simp [hj]

/-- A replacement for one block's shift is valid precisely when its
translated bits avoid the packed support of every other block. -/
theorem block_reset_preserves {b n old new skip s : ℕ} {shift : ℕ → ℕ}
    (hdis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits b old i <<< shift i)))
    (hother : ∀ i < n, i ≠ skip → blockBits b new i = blockBits b old i)
    (hgood : (blockBits b new skip <<< s) &&& outsidePack b n old skip shift = 0) :
    (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits b new i <<< Function.update shift skip s i)) := by
  have hgood' := (disjoint_bits_iff _ _).mpr hgood
  have hskip (j : ℕ) (hj : j ∈ Finset.range n) (hn : j ≠ skip) :
      Disjoint (bitSupport (blockBits b new skip <<< s)) (bitSupport (blockBits b old j <<< shift j)) := by
    apply hgood'.mono_right
    rw [outsidePack_spec hdis]
    intro k hk
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hn, hj⟩, hk⟩
  intro i hi j hj hne
  change Disjoint (bitSupport (blockBits b new i <<< Function.update shift skip s i))
    (bitSupport (blockBits b new j <<< Function.update shift skip s j))
  have hi' : i < n := Finset.mem_range.mp hi
  have hj' : j < n := Finset.mem_range.mp hj
  by_cases hI : i = skip
  · subst i
    have hn := hne.symm
    simp only [Function.update_self, Function.update_of_ne hn, hother j hj' hn]
    exact hskip j hj hn
  · by_cases hJ : j = skip
    · subst j
      simp only [Function.update_self, Function.update_of_ne hI, hother i hi' hI]
      exact (hskip i hi hI).symm
    · simp only [Function.update_of_ne hI, Function.update_of_ne hJ, hother i hi' hI, hother j hj' hJ]
      exact hdis hi hj hne

/-- Inserting one significant bit can be repaired by choosing a new
shift for its block. The outside shifts are inherited verbatim. -/
theorem insert_significant_bit_reset {b n mask p k : ℕ} (shift : ℕ → ℕ)
    (hb : 0 < b) (hk : 2 ≤ k)
    (hdis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits b mask i <<< shift i)))
    (hsize : (bitSupport (blockBits b (mask ||| 2 ^ p) (p / b))).card +
      (bitSupport (outsidePack b n mask (p / b) shift)).card ≤ k) :
    ∃ s < k ^ 2 / 2,
      (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
        (fun i => bitSupport (blockBits b (mask ||| 2 ^ p) i <<< Function.update shift (p / b) s i)) := by
  obtain ⟨s, hs, hgood⟩ := exists_shift_from_sparse_support _ _ k hk hsize
  exact ⟨s, hs, block_reset_preserves hdis (fun i _ hi => blockBits_or_one_other b mask p i hb hi) hgood⟩

private theorem sum_block_cards_le (b mask : ℕ) (s : Finset ℕ) (hb : 0 < b) :
    (∑ i ∈ s, (bitSupport (blockBits b mask i)).card) ≤ (bitSupport mask).card := by
  let blocks := fun i => (bitSupport (blockBits b mask i)).image (b * i + ·)
  have hmem (i j : ℕ) (h : j ∈ blocks i) : j / b = i ∧ j ∈ bitSupport mask := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hp', hm⟩ := mem_blockBits.mp hp
    exact ⟨by rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hp', Nat.add_zero], mem_bitSupport.mpr hm⟩
  have hdis : (↑s : Set ℕ).PairwiseDisjoint blocks := by
    intro i hi j hj hne
    change Disjoint (blocks i) (blocks j)
    rw [Finset.disjoint_left]
    intro p hp hq
    exact hne ((hmem i p hp).1.symm.trans (hmem j p hq).1)
  have hsub : s.biUnion blocks ⊆ bitSupport mask := by
    intro p hp
    obtain ⟨i, hi, hm⟩ := Finset.mem_biUnion.mp hp
    exact (hmem i p hm).2
  have hcard : (s.biUnion blocks).card = ∑ i ∈ s, (bitSupport (blockBits b mask i)).card := by
    rw [Finset.card_biUnion hdis]
    apply Finset.sum_congr rfl
    intro i hi
    exact Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  rw [← hcard]
  exact Finset.card_le_card hsub

private theorem outsidePack_card {b n mask skip : ℕ} {shift : ℕ → ℕ}
    (hdis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits b mask i <<< shift i))) :
    (bitSupport (outsidePack b n mask skip shift)).card =
      ∑ i ∈ (Finset.range n).erase skip, (bitSupport (blockBits b mask i)).card := by
  have hd : (↑((Finset.range n).erase skip) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits b mask i <<< shift i)) :=
    fun i hi j hj hne => hdis (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj) hne
  rw [outsidePack_spec hdis, Finset.card_biUnion hd]
  apply Finset.sum_congr rfl
  intro i hi
  rw [bitSupport_shiftLeft, Finset.card_image_of_injective _ (fun _ _ he => Nat.add_right_cancel he)]

/-- The two disjoint supports examined by reset contain no more than
the significant bits of the updated mask. -/
theorem insert_shift_card_bound {b n mask p : ℕ} (shift : ℕ → ℕ)
    (hb : 0 < b) (hp : p / b < n)
    (hdis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits b mask i <<< shift i))) :
    (bitSupport (blockBits b (mask ||| 2 ^ p) (p / b))).card +
      (bitSupport (outsidePack b n mask (p / b) shift)).card ≤
      (bitSupport (mask ||| 2 ^ p)).card := by
  rw [outsidePack_card hdis]
  let skip := p / b
  let new := mask ||| 2 ^ p
  let s := Finset.range n
  have hsum : (∑ i ∈ s.erase skip, (bitSupport (blockBits b mask i)).card) =
      ∑ i ∈ s.erase skip, (bitSupport (blockBits b new i)).card := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [show blockBits b new i = blockBits b mask i from
      blockBits_or_one_other b mask p i hb (Finset.mem_erase.mp hi).1]
  change (bitSupport (blockBits b new skip)).card +
    (∑ i ∈ s.erase skip, (bitSupport (blockBits b mask i)).card) ≤ (bitSupport new).card
  rw [hsum, Nat.add_comm, Finset.sum_erase_add s _ (Finset.mem_range.mpr hp)]
  exact sum_block_cards_le b new s hb

/-- The cardinality needed for a one-block repair follows from the
number of significant bits of the updated mask. -/
theorem insert_significant_bit_reset_by_card {b n mask p k : ℕ} (shift : ℕ → ℕ)
    (hb : 0 < b) (hk : 2 ≤ k) (hp : p / b < n)
    (hdis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits b mask i <<< shift i)))
    (hcard : (bitSupport (mask ||| 2 ^ p)).card ≤ k) :
    ∃ s < k ^ 2 / 2,
      (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
        (fun i => bitSupport (blockBits b (mask ||| 2 ^ p) i <<< Function.update shift (p / b) s i)) := by
  apply insert_significant_bit_reset shift hb hk hdis
  exact (insert_shift_card_bound shift hb hp hdis).trans hcard

/-- Setting the selected multiplier to zero lets the first packing routine
compute the outside support without changing the other multipliers. -/
theorem outsidePack_zero_weight (b n mask skip : ℕ) (shift : ℕ → ℕ) :
    outsidePack b n mask skip shift = ∑ i ∈ Finset.range n,
      blockBits b mask i * (if i = skip then 0 else 2 ^ shift i) := by
  unfold outsidePack
  have hs : (Finset.range n).erase skip = (Finset.range n).filter (· ≠ skip) := by
    ext i
    simp [and_comm]
  rw [hs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he : i = skip <;> simp [he, Nat.shiftLeft_eq]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

attribute [local irreducible] run

theorem reversedPairIndex_lt {pairs i : ℕ} (hi : i < 2 * pairs) :
    reversedPairIndex pairs i < 2 * pairs := by
  unfold reversedPairIndex
  omega

theorem reversedPairIndex_twice {pairs i : ℕ} (hi : i < 2 * pairs) :
    reversedPairIndex pairs (reversedPairIndex pairs i) = i := by
  unfold reversedPairIndex
  omega

theorem reversedPairIndex_eq_iff {pairs i j : ℕ} (hi : i < 2 * pairs) (hj : j < 2 * pairs) :
    reversedPairIndex pairs i = j ↔ i = reversedPairIndex pairs j := by
  constructor
  · intro h
    rw [← h, reversedPairIndex_twice hi]
  · intro h
    rw [h, reversedPairIndex_twice hj]

/-- Read the interleaved multiplication word as a list of single
blocks, in physical field order. -/
theorem pairedBlocks_reverse (b n : ℕ) (weight : ℕ → ℕ) :
    pairedBlocks b n (fun i => weight (2 * (n - 1 - i)))
      (fun i => weight (2 * (n - 1 - i) + 1)) =
    pack b ((List.range (2 * n)).map fun j => weight (reversedPairIndex n j)) := by
  rw [pairedBlocks, pack_range, pack_range, ← sum_pairs, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have he : reversedPairIndex n (2 * i) = 2 * (n - 1 - i) := by
    unfold reversedPairIndex
    omega
  have ho : reversedPairIndex n (2 * i + 1) = 2 * (n - 1 - i) + 1 := by
    unfold reversedPairIndex
    omega
  rw [he, ho, show b * (2 * i) = 2 * b * i by ring,
    show b * (2 * i + 1) = 2 * b * i + b by ring, pow_add]
  ring

theorem ProjectionLayout.firstWord_eq_shiftWord (L : ProjectionLayout) :
    L.firstWords.head? = some (shiftWord L.blockWidth L.pairs (fun i => 2 ^ L.shift i)) := by
  simp only [ProjectionLayout.firstWords, List.head?_cons, Option.some.injEq, shiftWord, shiftFields]
  exact pairedBlocks_reverse L.blockWidth L.pairs (fun i => 2 ^ L.shift i)

theorem shiftFields_update (n j value : ℕ) (weight : ℕ → ℕ) (hj : j < 2 * n) :
    (shiftFields n weight).set (reversedPairIndex n j) value =
      shiftFields n (Function.update weight j value) := by
  apply List.ext_getElem
  · simp [shiftFields]
  · intro i hi hi'
    have h : i < 2 * n := by simpa [shiftFields] using hi'
    have he := reversedPairIndex_eq_iff h hj
    simp only [shiftFields, List.getElem_set, List.getElem_map, List.getElem_range,
      Function.update_apply]
    by_cases q : i = reversedPairIndex n j
    · subst i
      simp [reversedPairIndex_twice hj]
    · have q' := mt he.mp q
      simp [q, Ne.symm q, q', Ne.symm q']

set_option maxHeartbeats 1000000 in
theorem replacePackedField_index_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (r : ℕ) (xs : List ℕ) (i y : ℕ) (hr : 0 < r)
    (hi : i < xs.length) (hfit : r * xs.length ≤ w)
    (hx : ∀ x ∈ xs, x < 2 ^ r) (hy : y < 2 ^ r) :
    let W := BitVec.ofNat w
    let start := m.putWords 0 [pack r xs, r * i, r, y]
    let f := run junk replacePackedField ω ⟨0, start, .running⟩ 9
    f.status = .halted ∧ f.mem.regs 0 = .word (W (pack r (xs.set i y))) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro W start f
  let a := xs.take i
  let b := xs.drop (i + 1)
  have hlen : a.length = i := by simp [a, Nat.min_eq_left hi.le]
  have hsplit : a ++ xs[i] :: b = xs := by
    have ht : xs.take (i + 1) = a ++ [xs[i]] := List.take_succ_eq_append_getElem hi
    simpa only [List.append_assoc, List.singleton_append, b, ht] using List.take_append_drop (i + 1) xs
  have hset : a ++ y :: b = xs.set i y := by
    simp [List.set_eq_take_append_cons_drop, hi, a, b]
  have result := replacePackedField_correct junk ω m r xs[i] y a b hr
    (by rwa [hsplit]) (fun v hv => hx v (List.take_subset _ _ hv))
    (fun v hv => hx v (List.drop_subset _ _ hv)) (hx _ (List.getElem_mem hi)) hy
  dsimp only at result
  rw [hsplit, hlen, hset] at result
  exact result

set_option maxHeartbeats 1000000 in
theorem overwriteShiftWord_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (b n j value : ℕ) (weight : ℕ → ℕ) (hb : 0 < b)
    (hj : j < 2 * n) (hfit : 2 * b * n ≤ w)
    (hwgt : ∀ i < 2 * n, weight i < 2 ^ b) (hy : value < 2 ^ b) :
    let W := BitVec.ofNat w
    let start := m.putWords 0 [shiftWord b n weight, b * reversedPairIndex n j, b, value]
    let f := run junk replacePackedField ω ⟨0, start, .running⟩ 9
    f.status = .halted ∧ f.mem.regs 0 = .word (W (shiftWord b n (Function.update weight j value))) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro W start f
  have hxs : ∀ x ∈ shiftFields n weight, x < 2 ^ b := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hwgt _ (reversedPairIndex_lt (List.mem_range.mp hi))
  have hlen : (shiftFields n weight).length = 2 * n := by simp [shiftFields]
  have hfit' : b * (shiftFields n weight).length ≤ w := by
    rw [hlen, show b * (2 * n) = 2 * b * n by ring]
    exact hfit
  have hi : reversedPairIndex n j < (shiftFields n weight).length :=
    hlen.symm ▸ reversedPairIndex_lt hj
  have result := replacePackedField_index_correct junk ω m b _ (reversedPairIndex n j) value hb
    hi hfit' hxs hy
  dsimp only at result
  rw [shiftFields_update n j value weight hj] at result
  exact result

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

attribute [local irreducible] run

def outsideShiftWord (L : ProjectionLayout) (skip : ℕ) : ℕ :=
  shiftWord L.blockWidth L.pairs (Function.update (fun i => 2 ^ L.shift i) skip 0)

theorem ProjectionLayout.firstWords_eq (L : ProjectionLayout) :
    L.firstWords = [projectionShiftWord L, evenBlockMask L.blockWidth L.pairs,
      L.blockWidth, 2 * L.blockWidth * (L.pairs - 1), 2 ^ (2 * L.blockWidth) - 1] := by
  simp only [ProjectionLayout.firstWords, projectionShiftWord, shiftWord, shiftFields]
  rw [pairedBlocks_reverse L.blockWidth L.pairs (fun i => 2 ^ L.shift i)]

theorem projectionWeight_fit {L : ProjectionLayout} {w : ℕ} (h : L.Valid w)
    (i : ℕ) (hi : i < 2 * L.pairs) : (2 : ℕ) ^ L.shift i < 2 ^ L.blockWidth :=
  Nat.pow_lt_pow_right (by decide) ((h.shifts_fit i hi).trans_lt h.maxShift_lt)

set_option maxHeartbeats 1000000 in
/-- Clearing one multiplier creates the exact input word needed to
pack all blocks outside the block being repaired. -/
theorem zeroProjectionMultiplier_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (skip : ℕ) (h : L.Valid w) (hs : skip < 2 * L.pairs) :
    let W := BitVec.ofNat w
    let start := m.putWords 0 [projectionShiftWord L,
      L.blockWidth * reversedPairIndex L.pairs skip, L.blockWidth, 0]
    let f := run junk replacePackedField ω ⟨0, start, .running⟩ 9
    f.status = .halted ∧ f.mem.regs 0 = .word (W (outsideShiftWord L skip)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  exact overwriteShiftWord_correct junk ω m L.blockWidth L.pairs skip 0 (fun i => 2 ^ L.shift i)
    h.block_pos hs h.input_fit (projectionWeight_fit h) (Nat.two_pow_pos _)

set_option maxHeartbeats 1300000 in
/-- When the selected multiplier is zero, the initial machine packing
produces the collision-test mask of all other blocks. -/
theorem packOutside_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (skip : ℕ) (h : L.Valid w) :
    let W := BitVec.ofNat w
    let b := L.blockWidth
    let n := L.pairs
    let start := m.putWords 0 [L.mask, outsideShiftWord L skip, evenBlockMask b n,
      b, 2 * b * (n - 1), 2 ^ (2 * b) - 1]
    let f := run junk packMaskedBlocks ω ⟨0, start, .running⟩ 12
    f.status = .halted ∧ f.mem.regs 0 = .word (W (outsidePack b (2 * n) L.mask skip L.shift)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro W b n start f
  let g := Function.update (fun i => 2 ^ L.shift i) skip 0
  let e := fun i => blockBits b L.mask (2 * i)
  let o := fun i => blockBits b L.mask (2 * i + 1)
  let bound := (2 : ℕ) ^ b - 1
  let maxWeight := (2 : ℕ) ^ L.maxShift
  have hwt (i : ℕ) (hi : i < 2 * n) : g i ≤ maxWeight := by
    by_cases he : i = skip
    · subst i
      simp [g]
    · simpa only [g, Function.update_of_ne he] using
        Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (h.shifts_fit i hi)
  have hbnd : bound < 2 ^ b := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have hmax : maxWeight < 2 ^ b := Nat.pow_lt_pow_right (by decide) h.maxShift_lt
  have hresult := packMaskedBlocks_correct junk ω m b n e (fun i => g (2 * i)) o (fun i => g (2 * i + 1))
    bound maxWeight bound maxWeight h.block_pos h.pairs_pos
    (fun i _ => Nat.le_sub_one_of_lt (blockBits_lt _ _ _))
    (fun i hi => hwt (2 * i) (by omega))
    (fun i _ => Nat.le_sub_one_of_lt (blockBits_lt _ _ _))
    (fun i hi => hwt (2 * i + 1) (by omega))
    hbnd hmax hbnd hmax h.carry_bound h.input_fit
  have hin : pairedBlocks b n e o = L.mask := pairedBlocks_of_word b n L.mask h.block_pos h.mask_fit
  have hweights : pairedBlocks b n (fun i => g (2 * (n - 1 - i))) (fun i => g (2 * (n - 1 - i) + 1)) =
      outsideShiftWord L skip := pairedBlocks_reverse b n g
  have hsum :
      (∑ i ∈ Finset.range n, e i * g (2 * i)) + (∑ i ∈ Finset.range n, o i * g (2 * i + 1)) =
      outsidePack b (2 * n) L.mask skip L.shift := by
    rw [outsidePack_zero_weight]
    change (∑ i ∈ Finset.range n, blockBits b L.mask (2 * i) * g (2 * i)) +
      (∑ i ∈ Finset.range n, blockBits b L.mask (2 * i + 1) * g (2 * i + 1)) = _
    rw [sum_pairs n (fun i => blockBits b L.mask i * g i)]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases he : i = skip
    · subst i
      simp [g]
    · simp [g, Function.update_of_ne he, he]
  dsimp only at hresult
  rw [hin, hweights, hsum] at hresult
  exact hresult

theorem update_projectionShiftWord (L : ProjectionLayout) (skip s : ℕ) :
    shiftWord L.blockWidth L.pairs (Function.update (fun i => 2 ^ L.shift i) skip (2 ^ s)) =
      projectionShiftWord { L with shift := Function.update L.shift skip s } := by
  unfold projectionShiftWord
  congr 1
  funext i
  by_cases he : i = skip
  · subst i
    simp
  · simp [Function.update_of_ne he]

set_option maxHeartbeats 1000000 in
/-- Install the new power-of-two multiplier, leaving the old blocks in
their original physical fields. -/
theorem installProjectionShift_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (skip s : ℕ) (h : L.Valid w)
    (hskip : skip < 2 * L.pairs) (hs : s ≤ L.maxShift) :
    let W := BitVec.ofNat w
    let start := m.putWords 0 [projectionShiftWord L, L.blockWidth * reversedPairIndex L.pairs skip,
      L.blockWidth, 2 ^ s]
    let f := run junk replacePackedField ω ⟨0, start, .running⟩ 9
    f.status = .halted ∧ f.mem.regs 0 =
      .word (W (projectionShiftWord { L with shift := Function.update L.shift skip s })) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro W start f
  have hr := overwriteShiftWord_correct junk ω m L.blockWidth L.pairs skip (2 ^ s)
    (fun i => 2 ^ L.shift i) h.block_pos hskip h.input_fit (projectionWeight_fit h)
    (Nat.pow_lt_pow_right (by decide) (hs.trans_lt h.maxShift_lt))
  dsimp only at hr
  rw [update_projectionShiftWord] at hr
  exact hr

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

open scoped BigOperators

private theorem ones_range (width count : ℕ) :
    ones width count = ∑ i ∈ Finset.range count, 2 ^ (width * i) := by
  have hrepl : List.replicate count 1 = (List.range count).map (fun _ => (1 : ℕ)) := by
    simp
  unfold ones
  rw [hrepl, pack_range]
  simp

theorem shiftWeights_eq_ones (width count : ℕ) :
    shiftWeights width count = ones (width + 1) count := by
  rw [shiftWeights, pack_range, ones_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← pow_add, Nat.add_mul, Nat.one_mul]

theorem shiftWeights_formula (width count : ℕ) :
    shiftWeights width count = (2 ^ ((width + 1) * count) - 1) / (2 ^ (width + 1) - 1) := by
  rw [shiftWeights_eq_ones, repeat_word_division _ _ (Nat.succ_pos _)]

theorem candidate_words_broadcast (r x count : ℕ) :
    x * shiftWeights r count = pack r ((List.range count).map fun s => x <<< s) := by
  simp only [shiftWeights, pack_mul_map, List.map_map, Function.comp_def, Nat.shiftLeft_eq]

set_option maxHeartbeats 1000000 in
theorem findDisjointShift_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r x outside count : ℕ) (hr : 0 < r) (hw : r ≤ w) (hfit : r * count ≤ w)
    (ho : outside < 2 ^ (r - 1)) (hx : ∀ s < count, x <<< s < 2 ^ (r - 1))
    (hex : (bitSupport x).card * (bitSupport outside).card < count) :
    let W := BitVec.ofNat w
    let pre := (((((m.setReg 0 (.word (W outside))).setReg 1 (.word (W 0))).setReg 3
      (.word (W (ones r count)))).setReg 4 (.word (W (guards r count)))).setReg 5
      (.word (W r))).setReg 8 (.word (W x))
    let start := pre.setReg 9 (.word (W (shiftWeights r count)))
    let f := run junk findDisjointShift ω ⟨0, start, .running⟩ 16
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ s < count, f.mem.regs 0 = .word (W (s + 1)) ∧ (x <<< s) &&& outside = 0 := by
  intro W pre start f
  let shifts := (List.range count).map (fun s => x <<< s)
  let base := (m.setReg 8 (.word (W x))).setReg 9 (.word (W (shiftWeights r count)))
  let ready := (((((base.setReg 0 (.word (W outside))).setReg 1 (.word (W 0))).setReg 2
      (.word (W (pack r shifts)))).setReg 3 (.word (W (ones r count)))).setReg 4
      (.word (W (guards r count)))).setReg 5 (.word (W r))
  have hmul : W x * W (shiftWeights r count) = W (pack r shifts) := by
    rw [BitVec.ofNat_mul_ofNat]
    exact congrArg W (candidate_words_broadcast r x count)
  have hstep : run junk findDisjointShift ω ⟨0, start, .running⟩ 1 = ⟨1, ready, .running⟩ := by
    dsimp only [W] at hmul
    simp [run, step, findDisjointShift, makeShiftMasks, start, pre, ready, base, W,
      Mem.setReg, Function.update, BinOp.eval, hmul]
    funext i
    by_cases hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 8 ∨ i = 9
    · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · push_neg at hi
      simp [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1,
        hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2]
  have hcheck : ClosedFragment matchRows :=
    (checkLinkedFragment_sound (ret := 30) (by decide : checkLinkedFragment matchRows 30 = true)).1
  have hrun : f = offsetConfig 1 (run junk matchRows ω ⟨0, ready, .running⟩ 15) := by
    change run junk findDisjointShift ω ⟨0, start, .running⟩ 16 = _
    rw [show 16 = 1 + 15 by decide, run_add_steps, hstep]
    exact run_closed_relocated junk ω makeShiftMasks matchRows [] ⟨0, ready, .running⟩ 15
      hcheck (show 0 < matchRows.length by decide)
  have h := select_shift_correct junk ω base r x outside count hr hw hfit ho hx hex
  rw [hrun]
  exact h

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

set_option maxHeartbeats 1000000 in
/-- Choose a shift for the changed block by operating only on that
block and the packed outside support. The selector computes its own
translated candidates in a word. -/
theorem findResetShift_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width b n mask p k : ℕ) (shift : ℕ → ℕ) (hb : 0 < b) (hk : 2 ≤ k) (hp : p / b < n)
    (hwidth : 0 < width) (hw : width ≤ w) (hfit : width * (k ^ 2 / 2) ≤ w)
    (hdis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits b mask i <<< shift i)))
    (hcard : (bitSupport (mask ||| 2 ^ p)).card ≤ k)
    (hout : outsidePack b n mask (p / b) shift < 2 ^ (width - 1))
    (hlocal : ∀ s < k ^ 2 / 2, blockBits b (mask ||| 2 ^ p) (p / b) <<< s < 2 ^ (width - 1)) :
    let count := k ^ 2 / 2
    let outside := outsidePack b n mask (p / b) shift
    let localBits := blockBits b (mask ||| 2 ^ p) (p / b)
    let W := BitVec.ofNat w
    let pre := (((((m.setReg 0 (.word (W outside))).setReg 1 (.word (W 0))).setReg 3
      (.word (W (ones width count)))).setReg 4 (.word (W (guards width count)))).setReg 5
      (.word (W width))).setReg 8 (.word (W localBits))
    let f := run junk findDisjointShift ω
      ⟨0, pre.setReg 9 (.word (W (shiftWeights width count))), .running⟩ 16
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ s < count, f.mem.regs 0 = .word (W (s + 1)) ∧
        (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
          (fun i => bitSupport (blockBits b (mask ||| 2 ^ p) i <<< Function.update shift (p / b) s i)) := by
  intro count outside localBits W pre f
  have hbudget := shift_budget_from_sparse_support localBits outside k hk
    ((insert_shift_card_bound shift hb hp hdis).trans hcard)
  obtain ⟨hs, hh, hn, hc, s, hs', hval, hgood⟩ :=
    findDisjointShift_correct junk ω m width localBits outside count hwidth hw hfit hout hlocal hbudget
  exact ⟨hs, hh, hn, hc, s, hs', hval, block_reset_preserves hdis
    (fun i _ hi => blockBits_or_one_other b mask p i hb hi) hgood⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

theorem word_udiv {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    BitVec.ofNat w x / BitVec.ofNat w y = BitVec.ofNat w (x / y) := by
  have hr := (Nat.div_le_self x y).trans_lt hx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    Nat.mod_eq_of_lt hr]

theorem word_umod {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    BitVec.ofNat w x % BitVec.ofNat w y = BitVec.ofNat w (x % y) := by
  have hr := (Nat.mod_le x y).trans_lt hx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    Nat.mod_eq_of_lt hr]

set_option maxHeartbeats 1250000 in
theorem prepareProjectionRepair_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (p : ℕ)
    (h : L.Valid w) (hp : p / L.blockWidth < 2 * L.pairs)
    (hm : m.regs 20 = .word (BitVec.ofNat w L.mask))
    (hb : m.regs 22 = .word (BitVec.ofNat w L.blockWidth))
    (hn : m.regs 23 = .word (BitVec.ofNat w L.pairs))
    (hpreg : m.regs 24 = .word (BitVec.ofNat w p)) :
    let W := BitVec.ofNat w
    let b := L.blockWidth
    let j := p / b
    let mask := L.mask ||| 2 ^ p
    let out := run junk prepareProjectionRepair ω ⟨0, m, .running⟩ 18
    out.status = .halted ∧ out.mem.regs 14 = .word (W j) ∧
      out.mem.regs 15 = .word (W (b * reversedPairIndex L.pairs j)) ∧
      out.mem.regs 16 = .word (W mask) ∧ out.mem.regs 17 = .word (W (blockBits b mask j)) ∧
      out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin := by
  intro W b j mask out
  let n := L.pairs
  let span := b * (2 * n)
  have hspan : span ≤ w := by
    change b * (2 * n) ≤ w
    rw [show b * (2 * n) = 2 * b * n by ring]
    exact h.input_fit
  have hp_span : p < span := by
    change p < b * (2 * n)
    rw [Nat.mul_comm b]
    exact (Nat.div_lt_iff_lt_mul h.block_pos).mp hp
  have hn_span : 2 * n ≤ span := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 * n) h.block_pos
  have hb_span : b ≤ span := by
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left b (show 1 ≤ 2 * n from by have := h.pairs_pos; omega)
  have h2w : 2 ≤ w := (show 2 ≤ 2 * n by have := h.pairs_pos; omega).trans (hn_span.trans hspan)
  have hw : 0 < w := by omega
  have hwb : b < 2 ^ w := (hb_span.trans hspan).trans_lt Nat.lt_two_pow_self
  have hwn : n < 2 ^ w := ((Nat.le_mul_of_pos_left n (by decide : 0 < 2)).trans
    (hn_span.trans hspan)).trans_lt Nat.lt_two_pow_self
  have hwp : p < 2 ^ w := (hp_span.trans_le hspan).trans Nat.lt_two_pow_self
  have hwj : j < 2 ^ w := ((show j < 2 * n from hp).trans_le
    (hn_span.trans hspan)).trans Nat.lt_two_pow_self
  have hw2 : 2 < 2 ^ w := h2w.trans_lt Nat.lt_two_pow_self
  have ho : b * j < 2 ^ w := by
    have he : b * j ≤ span := Nat.mul_le_mul_left _ hp.le
    exact (he.trans hspan).trans_lt Nat.lt_two_pow_self
  have hrawmask : mask < 2 ^ w := by
    apply Nat.or_lt_two_pow
    · exact h.mask_fit.trans_le (Nat.pow_le_pow_right (by decide) h.input_fit)
    · exact Nat.pow_lt_pow_right (by decide) (hp_span.trans_le hspan)
  have hq : W p / W b = W j := word_udiv hwp hwb
  have hq2 : W j / (2#w) = W (j / 2) := word_udiv hwj hw2
  have hr2 : W j % (2#w) = W (j % 2) := word_umod hwj hw2
  have hsub : W n - (1#w) = W (n - 1) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.one_lt_two_pow hw.ne') h.pairs_pos
  have hsub2 : W (n - 1) - W (j / 2) = W (n - 1 - j / 2) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ ((Nat.div_le_self _ _).trans_lt hwj) (by
      have hjn : j < 2 * n := hp
      apply Nat.le_sub_one_of_lt
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      rwa [Nat.mul_comm])
  have hm2 : W (n - 1 - j / 2) * (2#w) = W (2 * (n - 1 - j / 2)) := by
    change BitVec.ofNat w (n - 1 - j / 2) * BitVec.ofNat w 2 = _
    rw [BitVec.ofNat_mul_ofNat, Nat.mul_comm]
  have hidx : W (2 * (n - 1 - j / 2)) + W (j % 2) = W (reversedPairIndex n j) :=
    (BitVec.ofNat_add _ _).symm
  have hm_ofs : W b * W (reversedPairIndex n j) = W (b * reversedPairIndex n j) :=
    BitVec.ofNat_mul_ofNat _ _
  have hp_bit : (1#w) <<< (W p).toNat = W (2 ^ p) := by
    change BitVec.ofNat w 1 <<< (BitVec.ofNat w p).toNat = _
    rw [word_shl w 1 p hwp, Nat.shiftLeft_eq, Nat.one_mul]
  have hmask_word : W L.mask ||| W (2 ^ p) = W mask := BitVec.ofNat_or.symm
  have hm_raw : W b * W j = W (b * j) := BitVec.ofNat_mul_ofNat _ _
  have hraw : W mask >>> (W (b * j)).toNat = W (mask >>> (b * j)) := word_shr w _ _ hrawmask ho
  have hband : (1#w <<< (W b).toNat) - 1#w = W (2 ^ b - 1) := word_mask w b hw hwb
  have hlocal : W (mask >>> (b * j)) &&& W (2 ^ b - 1) = W (blockBits b mask j) :=
    BitVec.ofNat_and.symm
  have hb' : m.regs 22 = .word (W b) := hb
  have hn' : m.regs 23 = .word (W n) := hn
  dsimp only [W] at hq hq2 hr2 hsub hsub2 hm2 hidx hm_ofs hp_bit hmask_word hm_raw hraw hband hlocal hb' hn'
  simp [out, run, Function.iterate_succ_apply', step, prepareProjectionRepair, Mem.setReg,
    Function.update, BinOp.eval, -BitVec.ofNat_pow, -BitVec.toNat_ofNat, -BitVec.ofNat_or,
    hm, hb', hn', hpreg, hq, hq2, hr2, hsub, hsub2, hm2, hidx, hm_ofs, hp_bit,
    hmask_word, hm_raw, hraw, hband, hlocal, W] <;> rfl

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

theorem ProjectionRepairReady.copy {w : ℕ} {a b : Mem w} {L : ProjectionLayout} {p r n : ℕ}
    (h : ProjectionRepairReady a L p r n) (he : ∀ i, 20 ≤ i → b.regs i = a.regs i) :
    ProjectionRepairReady b L p r n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he _ (by decide)]; exact h.mask
  · rw [he _ (by decide)]; exact h.weights
  · rw [he _ (by decide)]; exact h.blockWidth
  · rw [he _ (by decide)]; exact h.pairs
  · rw [he _ (by decide)]; exact h.newBit
  · rw [he _ (by decide)]; exact h.evenMask
  · rw [he _ (by decide)]; exact h.productOffset
  · rw [he _ (by decide)]; exact h.productMask
  · rw [he _ (by decide)]; exact h.selectorWidth
  · rw [he _ (by decide)]; exact h.selectorRepeat
  · rw [he _ (by decide)]; exact h.selectorGuard
  · rw [he _ (by decide)]; exact h.selectorWeights
  · rw [he _ (by decide)]; exact h.ret

private theorem loadZeroMultiplier_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (p r n j : ℕ) (h : ProjectionRepairReady m L p r n)
    (hoff : m.regs 15 = .word (BitVec.ofNat w (L.blockWidth * reversedPairIndex L.pairs j))) :
    run junk loadZeroMultiplier ω ⟨0, m, .running⟩ 5 =
      ⟨4, m.putWords 0 [projectionShiftWord L, L.blockWidth * reversedPairIndex L.pairs j,
        L.blockWidth, 0], .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadZeroMultiplier, Mem.putWords, Mem.setReg,
    Function.update, h.weights, hoff, h.blockWidth]

private theorem loadOutsidePacking_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (p r n j : ℕ) (h : ProjectionRepairReady m L p r n)
    (hword : m.regs 0 = .word (BitVec.ofNat w (outsideShiftWord L j))) :
    let b := L.blockWidth
    let a := (m.setReg 18 (.word (BitVec.ofNat w (outsideShiftWord L j))))
    run junk loadOutsidePacking ω ⟨0, m, .running⟩ 8 =
      ⟨7, a.putWords 0 [L.mask, outsideShiftWord L j, evenBlockMask b L.pairs, b,
        2 * b * (L.pairs - 1), 2 ^ (2 * b) - 1], .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadOutsidePacking, Mem.putWords, Mem.setReg,
    Function.update, hword, h.mask, h.evenMask, h.blockWidth, h.productOffset, h.productMask]

set_option maxHeartbeats 1600000 in
theorem packOutside_trace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (p r count : ℕ)
    (hV : L.Valid w) (hp : p / L.blockWidth < 2 * L.pairs)
    (h : ProjectionRepairReady m L p r count) :
    let W := BitVec.ofNat w
    let b := L.blockWidth
    let j := p / b
    let mask := L.mask ||| 2 ^ p
    ∃ a : Mem w, FragmentSequenceTrace junk ω 32 outsideStages 52 m a ∧
      a.regs 0 = .word (W (outsidePack b (2 * L.pairs) L.mask j L.shift)) ∧
      a.regs 14 = .word (W j) ∧
      a.regs 15 = .word (W (b * reversedPairIndex L.pairs j)) ∧
      a.regs 16 = .word (W mask) ∧ a.regs 17 = .word (W (blockBits b mask j)) ∧
      ProjectionRepairReady a L p r count ∧ a.heap = m.heap ∧ a.next = m.next ∧ a.coin = m.coin := by
  intro W b j mask
  let a0 := run junk prepareProjectionRepair ω ⟨0, m, .running⟩ 18
  have a0Spec :
      a0.status = .halted ∧ a0.mem.regs 14 = .word (W j) ∧
      a0.mem.regs 15 = .word (W (b * reversedPairIndex L.pairs j)) ∧
      a0.mem.regs 16 = .word (W mask) ∧ a0.mem.regs 17 = .word (W (blockBits b mask j)) ∧
      a0.mem.heap = m.heap ∧ a0.mem.next = m.next ∧ a0.mem.coin = m.coin :=
    prepareProjectionRepair_correct junk ω m L p hV hp h.mask h.blockWidth h.pairs h.newBit
  obtain ⟨a0H, a0j, a0off, a0mask, a0local, a0heap, a0next, a0coin⟩ := a0Spec
  have a0Copy := run_preserves_high junk ω
    (show writesBelow prepareProjectionRepair 20 = true by decide) ⟨0, m, .running⟩ 18
  have a0Ready : ProjectionRepairReady a0.mem L p r count := h.copy a0Copy
  let a1 := run junk loadZeroMultiplier ω ⟨0, a0.mem, .running⟩ 5
  have a1Eq := loadZeroMultiplier_correct junk ω a0.mem L p r count j a0Ready a0off
  have a1Copy := run_preserves_high junk ω
    (show writesBelow loadZeroMultiplier 14 = true by decide) ⟨0, a0.mem, .running⟩ 5
  have a1Ready : ProjectionRepairReady a1.mem L p r count := a0Ready.copy (fun i hi => a1Copy i (by omega))
  let a2 := run junk replacePackedField ω ⟨0, a1.mem, .running⟩ 9
  have a2Spec :
      a2.status = .halted ∧ a2.mem.regs 0 = .word (W (outsideShiftWord L j)) ∧
      a2.mem.heap = a0.mem.heap ∧ a2.mem.next = a0.mem.next ∧ a2.mem.coin = a0.mem.coin := by
    have he : a1.mem = a0.mem.putWords 0 [projectionShiftWord L,
        b * reversedPairIndex L.pairs j, b, 0] := congrArg Config.mem a1Eq
    simpa only [a2, he] using zeroProjectionMultiplier_correct junk ω a0.mem L j hV hp
  obtain ⟨a2H, a2val, a2heap, a2next, a2coin⟩ := a2Spec
  have a2Copy := run_preserves_high junk ω
    (show writesBelow replacePackedField 14 = true by decide) ⟨0, a1.mem, .running⟩ 9
  have a2Ready : ProjectionRepairReady a2.mem L p r count := a1Ready.copy (fun i hi => a2Copy i (by omega))
  let a3 := run junk loadOutsidePacking ω ⟨0, a2.mem, .running⟩ 8
  have a3Eq := loadOutsidePacking_correct junk ω a2.mem L p r count j a2Ready a2val
  have a3Copy := run_preserves_high junk ω
    (show writesBelow loadOutsidePacking 19 = true by decide) ⟨0, a2.mem, .running⟩ 8
  have a3Ready : ProjectionRepairReady a3.mem L p r count := a2Ready.copy (fun i hi => a3Copy i (by omega))
  let a4 := run junk packMaskedBlocks ω ⟨0, a3.mem, .running⟩ 12
  have a4Spec :
      a4.status = .halted ∧ a4.mem.regs 0 = .word (W (outsidePack b (2 * L.pairs) L.mask j L.shift)) ∧
      a4.mem.heap = a2.mem.heap ∧ a4.mem.next = a2.mem.next ∧ a4.mem.coin = a2.mem.coin := by
    let pre := a2.mem.setReg 18 (.word (W (outsideShiftWord L j)))
    have he : a3.mem = pre.putWords 0 [L.mask, outsideShiftWord L j, evenBlockMask b L.pairs, b,
        2 * b * (L.pairs - 1), 2 ^ (2 * b) - 1] := congrArg Config.mem a3Eq
    simpa only [a4, he, pre, Mem.setReg] using packOutside_correct junk ω pre L j hV
  obtain ⟨a4H, a4val, a4heap, a4next, a4coin⟩ := a4Spec
  have a4Copy := run_preserves_high junk ω
    (show writesBelow packMaskedBlocks 14 = true by decide) ⟨0, a3.mem, .running⟩ 12
  have a4Ready : ProjectionRepairReady a4.mem L p r count := a3Ready.copy (fun i hi => a4Copy i (by omega))
  have a4Outputs (i : ℕ) (hi : 14 ≤ i) (hi' : i < 18) : a4.mem.regs i = a0.mem.regs i := by
    have a3' : a3.mem.regs i = a2.mem.regs i := by
      have he := congrArg (fun c : Config w => c.mem.regs i) a3Eq
      have hne : i ≠ 18 := by omega
      simpa [a3, Mem.putWords, Mem.setReg, Function.update, hne, show i ≠ 0 by omega, show i ≠ 1 by omega,
        show i ≠ 2 by omega, show i ≠ 3 by omega, show i ≠ 4 by omega, show i ≠ 5 by omega] using he
    exact (a4Copy i hi).trans (a3'.trans ((a2Copy i hi).trans (a1Copy i hi)))
  have check0 : ClosedFragment prepareProjectionRepair ∧ PrivateRegister prepareProjectionRepair 32 :=
    checkLinkedFragment_sound (by decide)
  have check1 : ClosedFragment loadZeroMultiplier ∧ PrivateRegister loadZeroMultiplier 32 :=
    checkLinkedFragment_sound (by decide)
  have check2 : ClosedFragment replacePackedField ∧ PrivateRegister replacePackedField 32 :=
    checkLinkedFragment_sound (by decide)
  have check3 : ClosedFragment loadOutsidePacking ∧ PrivateRegister loadOutsidePacking 32 :=
    checkLinkedFragment_sound (by decide)
  have check4 : ClosedFragment packMaskedBlocks ∧ PrivateRegister packMaskedBlocks 32 :=
    checkLinkedFragment_sound (by decide)
  have tr : FragmentSequenceTrace junk ω 32 outsideStages 52 m a4.mem :=
    .cons (by decide) check0.1 check0.2 h.ret a0H <|
    .cons (by decide) check1.1 check1.2 a0Ready.ret (congrArg Config.status a1Eq) <|
    .cons (by decide) check2.1 check2.2 a1Ready.ret a2H <|
    .cons (by decide) check3.1 check3.2 a2Ready.ret (congrArg Config.status a3Eq) <|
    .cons (by decide) check4.1 check4.2 a3Ready.ret a4H (.nil _)
  exact ⟨a4.mem, tr, a4val, (a4Outputs 14 (by decide) (by decide)).trans a0j,
    (a4Outputs 15 (by decide) (by decide)).trans a0off,
    (a4Outputs 16 (by decide) (by decide)).trans a0mask,
    (a4Outputs 17 (by decide) (by decide)).trans a0local, a4Ready,
    a4heap.trans (a2heap.trans a0heap), a4next.trans (a2next.trans a0next),
    a4coin.trans (a2coin.trans a0coin)⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- Changing one block's shift and setting one significance bit
preserves validity for the old selected positions. -/
theorem ProjectionLayout.Valid.reset {w : ℕ} {L : ProjectionLayout} (h : L.Valid w)
    (p s : ℕ) (hp : p / L.blockWidth < 2 * L.pairs) (hs : s ≤ L.maxShift)
    (hdis : (↑(Finset.range (2 * L.pairs)) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits L.blockWidth (L.mask ||| 2 ^ p) i <<<
        Function.update L.shift (p / L.blockWidth) s i))) :
    (L.reset p s).Valid w := by
  refine ⟨h.block_pos, h.pairs_pos, h.input_fit, ?_, ?_, h.maxShift_lt, h.carry_bound, ?_,
    hdis, h.packed_fit, h.offset_lt, h.scatter_fit, h.flags_fit, h.width_fit, h.count_fit⟩
  · have hp' : p < 2 * L.blockWidth * L.pairs := by
      have hh := (Nat.div_lt_iff_lt_mul h.block_pos).mp hp
      convert hh using 1 <;> ring
    exact Nat.or_lt_two_pow h.mask_fit (Nat.pow_lt_pow_right (by decide) hp')
  · intro i hi
    change Function.update L.shift (p / L.blockWidth) s i ≤ L.maxShift
    by_cases he : i = p / L.blockWidth
    · subst i
      simpa only [Function.update_self] using hs
    · simpa only [Function.update_of_ne he] using h.shifts_fit i hi
  · intro q hq
    obtain ⟨hl, hbit⟩ := h.support q hq
    refine ⟨hl, ?_⟩
    change (L.mask ||| 2 ^ p).testBit q = true
    simp [Nat.testBit_or, hbit]

theorem outsidePack_lt_selector {w : ℕ} {L : ProjectionLayout} (h : L.Valid w)
    (q width : ℕ) (hq : q < 2 * L.pairs) (hsize : L.bitOffset ≤ width - 1) :
    outsidePack L.blockWidth (2 * L.pairs) L.mask q L.shift < 2 ^ (width - 1) := by
  have hshift (i : ℕ) (hi : i < 2 * L.pairs) : L.blockWidth + L.shift i ≤ L.bitOffset :=
    (Nat.add_le_add_left (h.shifts_fit i hi) _).trans h.packed_fit
  have hs := sparsePack_bound (x := L.mask) L.shift h.disjoint hshift
  have hsum := Finset.sum_erase_add (Finset.range (2 * L.pairs))
    (fun i => blockBits L.blockWidth L.mask i <<< L.shift i) (Finset.mem_range.mpr hq)
  have hl : outsidePack L.blockWidth (2 * L.pairs) L.mask q L.shift ≤ L.packed L.mask := by
    unfold outsidePack ProjectionLayout.packed sparsePack
    rw [Nat.and_self]
    exact (Nat.le_add_right _ _).trans_eq hsum
  exact (hl.trans_lt hs).trans_le (Nat.pow_le_pow_right (by decide) hsize)

theorem localBlock_lt_selector (b mask q count width : ℕ)
    (hsize : b + (count - 1) ≤ width - 1) :
    ∀ t < count, blockBits b mask q <<< t < 2 ^ (width - 1) := by
  intro t ht
  rw [Nat.shiftLeft_eq]
  calc
    _ < 2 ^ b * 2 ^ t :=
      Nat.mul_lt_mul_of_pos_right (blockBits_lt b mask q) (Nat.two_pow_pos _)
    _ = 2 ^ (b + t) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (width - 1) := Nat.pow_le_pow_right (by decide)
      ((Nat.add_le_add_left (Nat.le_sub_one_of_lt ht) _).trans hsize)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

private theorem loadResetSelector_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (p r n localBits : ℕ) (h : ProjectionRepairReady m L p r n)
    (hlocal : m.regs 17 = .word (BitVec.ofNat w localBits)) :
    let W := BitVec.ofNat w
    let pre := ((((m.setReg 1 (.word (W 0))).setReg 3 (.word (W (ones r n)))).setReg 4
      (.word (W (guards r n)))).setReg 5 (.word (W r))).setReg 8 (.word (W localBits))
    run junk loadResetSelector ω ⟨0, m, .running⟩ 7 =
      ⟨6, pre.setReg 9 (.word (W (shiftWeights r n))), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadResetSelector, Mem.setReg, Function.update,
    h.selectorRepeat, h.selectorGuard, h.selectorWidth, h.selectorWeights, hlocal]

set_option maxHeartbeats 800000 in
private theorem loadNewMultiplier_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (p r n j s : ℕ) (h : ProjectionRepairReady m L p r n)
    (hw : 0 < w) (hs : s < 2 ^ w)
    (hoff : m.regs 15 = .word (BitVec.ofNat w (L.blockWidth * reversedPairIndex L.pairs j)))
    (hval : m.regs 0 = .word (BitVec.ofNat w (s + 1))) :
    let W := BitVec.ofNat w
    let pre := (m.setReg 4 (.word 1)).setReg 19 (.word (W s))
    run junk loadNewMultiplier ω ⟨0, m, .running⟩ 7 =
      ⟨6, pre.putWords 0 [projectionShiftWord L, L.blockWidth * reversedPairIndex L.pairs j,
        L.blockWidth, 2 ^ s], .halted⟩ := by
  have hsub : BitVec.ofNat w (s + 1) - 1#w = BitVec.ofNat w s := by
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.one_lt_two_pow hw.ne') (Nat.succ_pos _),
      Nat.succ_sub_one]
  have hpow : (1#w) <<< (BitVec.ofNat w s).toNat = BitVec.ofNat w (2 ^ s) := by
    rw [show (1#w) = BitVec.ofNat w 1 from rfl, word_shl w 1 s hs, Nat.shiftLeft_eq, Nat.one_mul]
  simp [run, Function.iterate_succ_apply', step, loadNewMultiplier, Mem.putWords, Mem.setReg,
    Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_pow, h.weights, hoff,
    h.blockWidth, hval, hsub, hpow]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
theorem repairProjection_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (p width k : ℕ)
    (h : L.Valid w) (hp : p / L.blockWidth < 2 * L.pairs) (hk : 2 ≤ k)
    (hread : ProjectionRepairReady m L p width (k ^ 2 / 2))
    (hw : width ≤ w) (hfit : width * (k ^ 2 / 2) ≤ w)
    (hsize : L.bitOffset ≤ width - 1) (hmax : k ^ 2 / 2 ≤ L.maxShift + 1)
    (hcard : (bitSupport (L.mask ||| 2 ^ p)).card ≤ k) :
    let W := BitVec.ofNat w
    let out := run junk repairProjection ω ⟨0, m, .running⟩ 92
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      ∃ s < k ^ 2 / 2, (L.reset p s).Valid w ∧
        out.mem.regs 0 = .word (W (projectionShiftWord (L.reset p s))) ∧
        out.mem.regs 16 = .word (W (L.reset p s).mask) ∧ out.mem.regs 19 = .word (W s) := by
  intro W out
  let j := p / L.blockWidth
  let n := k ^ 2 / 2
  let raw := blockBits L.blockWidth (L.mask ||| 2 ^ p) j
  let outside := outsidePack L.blockWidth (2 * L.pairs) L.mask j L.shift
  obtain ⟨a, atr, aout, aj, aoff, amask, araw, aReady, aheap, anext, acoin⟩ :=
    packOutside_trace junk ω m L p width n h hp hread
  let b0 := run junk loadResetSelector ω ⟨0, a, .running⟩ 7
  let b1 := run junk findDisjointShift ω ⟨0, b0.mem, .running⟩ 16
  have b0Eq := loadResetSelector_correct junk ω a L p width n raw aReady araw
  have hbwidth : 0 < width := by
    have hb : 0 < L.blockWidth := h.block_pos
    have ho : L.blockWidth ≤ L.bitOffset := (Nat.le_add_right _ _).trans h.packed_fit
    omega
  have hbFit : L.blockWidth + (n - 1) ≤ width - 1 := by
    have hcap : n - 1 ≤ L.maxShift := by have h' : n ≤ L.maxShift + 1 := hmax; omega
    exact ((Nat.add_le_add_left hcap _).trans h.packed_fit).trans hsize
  have b1Spec :
      b1.status = .halted ∧ b1.mem.heap = a.heap ∧ b1.mem.next = a.next ∧ b1.mem.coin = a.coin ∧
      ∃ s < n, b1.mem.regs 0 = .word (W (s + 1)) ∧
        (↑(Finset.range (2 * L.pairs)) : Set ℕ).PairwiseDisjoint
          (fun i => bitSupport (blockBits L.blockWidth (L.mask ||| 2 ^ p) i <<<
            Function.update L.shift j s i)) := by
    have hs := findResetShift_correct junk ω a width L.blockWidth (2 * L.pairs) L.mask p k L.shift
      h.block_pos hk hp hbwidth hw hfit h.disjoint hcard (outsidePack_lt_selector h j width hp hsize)
      (localBlock_lt_selector L.blockWidth (L.mask ||| 2 ^ p) j n width hbFit)
    have he : a.setReg 0 (.word (W outside)) = a := by
      rw [← show a.regs 0 = .word (W outside) from aout, Mem.setReg_self_value]
    dsimp only at hs b0Eq
    rw [he] at hs
    have hb0 : b0.mem =
        (((((a.setReg 1 (.word (W 0))).setReg 3 (.word (W (ones width n)))).setReg 4
          (.word (W (guards width n)))).setReg 5 (.word (W width))).setReg 8
          (.word (W raw))).setReg 9 (.word (W (shiftWeights width n))) :=
      congrArg Config.mem b0Eq
    dsimp only [b1]
    rw [hb0]
    exact hs
  obtain ⟨b1H, b1heap, b1next, b1coin, s, hs, b1answer, hdis⟩ := b1Spec
  have hsmax : s ≤ L.maxShift := by
    have hcap : n ≤ L.maxShift + 1 := hmax
    omega
  have hS : (L.reset p s).Valid w := h.reset p s hp hsmax hdis
  have b0Frame := run_preserves_high junk ω
    (show writesBelow loadResetSelector 14 = true by decide) ⟨0, a, .running⟩ 7
  have b1Frame := run_preserves_high junk ω
    (show writesBelow findDisjointShift 14 = true by decide) ⟨0, b0.mem, .running⟩ 16
  have b0Ready : ProjectionRepairReady b0.mem L p width n := aReady.copy (fun i hi => b0Frame i (by omega))
  have b1Ready : ProjectionRepairReady b1.mem L p width n := b0Ready.copy (fun i hi => b1Frame i (by omega))
  have b1Off : b1.mem.regs 15 = .word (W (L.blockWidth * reversedPairIndex L.pairs j)) :=
    (b1Frame 15 (by decide)).trans ((b0Frame 15 (by decide)).trans aoff)
  have b1Mask : b1.mem.regs 16 = .word (W (L.mask ||| 2 ^ p)) :=
    (b1Frame 16 (by decide)).trans ((b0Frame 16 (by decide)).trans amask)
  have hwpos : 0 < w := hbwidth.trans_le hw
  have hsword : s < 2 ^ w := by
    have hnle : n ≤ w := by
      have he := Nat.mul_le_mul_right n hbwidth
      simpa only [Nat.one_mul] using he.trans (show width * n ≤ w from hfit)
    exact (hs.trans_le hnle).trans Nat.lt_two_pow_self
  let b2 := run junk loadNewMultiplier ω ⟨0, b1.mem, .running⟩ 7
  have b2Eq := loadNewMultiplier_correct junk ω b1.mem L p width n j s b1Ready hwpos hsword b1Off b1answer
  let b3 := run junk replacePackedField ω ⟨0, b2.mem, .running⟩ 9
  have b3Spec : b3.status = .halted ∧
      b3.mem.regs 0 = .word (W (projectionShiftWord (L.reset p s))) ∧
      b3.mem.heap = b1.mem.heap ∧ b3.mem.next = b1.mem.next ∧ b3.mem.coin = b1.mem.coin := by
    let pre := (b1.mem.setReg 4 (.word 1)).setReg 19 (.word (W s))
    have hb2 : b2.mem = pre.putWords 0 [projectionShiftWord L, L.blockWidth * reversedPairIndex L.pairs j,
      L.blockWidth, 2 ^ s] := congrArg Config.mem b2Eq
    dsimp only [b3]
    rw [hb2]
    exact installProjectionShift_correct junk ω pre L j s h hp hsmax
  obtain ⟨b3H, b3val, b3heap, b3next, b3coin⟩ := b3Spec
  have b2Ready : ProjectionRepairReady b2.mem L p width n := b1Ready.copy
    (run_preserves_high junk ω (show writesBelow loadNewMultiplier 20 = true by decide) ⟨0, b1.mem, .running⟩ 7)
  have b3Frame := run_preserves_high junk ω
    (show writesBelow replacePackedField 14 = true by decide) ⟨0, b2.mem, .running⟩ 9
  have b2Bit : b2.mem.regs 16 = .word (W (L.mask ||| 2 ^ p)) := by
    have hpriv : PrivateRegister loadNewMultiplier 16 :=
      (checkLinkedFragment_sound (by decide : checkLinkedFragment loadNewMultiplier 16 = true)).2
    exact (run_private_register junk ω hpriv ⟨0, b1.mem, .running⟩ 7).trans b1Mask
  have b2s : b2.mem.regs 19 = .word (W s) := by
    have h2 : b2.mem =
        ((b1.mem.setReg 4 (.word 1)).setReg 19 (.word (W s))).putWords 0 [projectionShiftWord L,
          L.blockWidth * reversedPairIndex L.pairs j, L.blockWidth, 2 ^ s] := congrArg Config.mem b2Eq
    rw [h2]
    simp [Mem.putWords, Mem.setReg, Function.update]
  have check0 : ClosedFragment loadResetSelector ∧ PrivateRegister loadResetSelector 32 :=
    checkLinkedFragment_sound (by decide)
  have check1 : ClosedFragment findDisjointShift ∧ PrivateRegister findDisjointShift 32 :=
    checkLinkedFragment_sound (by decide)
  have check2 : ClosedFragment loadNewMultiplier ∧ PrivateRegister loadNewMultiplier 32 :=
    checkLinkedFragment_sound (by decide)
  have check3 : ClosedFragment replacePackedField ∧ PrivateRegister replacePackedField 32 :=
    checkLinkedFragment_sound (by decide)
  have btr : FragmentSequenceTrace junk ω 32
      [loadResetSelector, findDisjointShift, loadNewMultiplier, replacePackedField] 39 a b3.mem :=
    .cons (by decide) check0.1 check0.2 aReady.ret (congrArg Config.status b0Eq) <|
    .cons (by decide) check1.1 check1.2 b0Ready.ret b1H <|
    .cons (by decide) check2.1 check2.2 b1Ready.ret (congrArg Config.status b2Eq) <|
    .cons (by decide) check3.1 check3.2 b2Ready.ret b3H (.nil _)
  have tr : FragmentSequenceTrace junk ω 32 repairStages 91 m b3.mem := atr.append btr
  have hr : out = ⟨(linkSequence 32 0 repairStages).length, b3.mem, .halted⟩ := tr.halt junk ω 32
  rw [hr]
  exact ⟨rfl, b3heap.trans (b1heap.trans aheap), b3next.trans (b1next.trans anext),
    b3coin.trans (b1coin.trans acoin), s, hs, hS, b3val,
    (b3Frame 16 (by decide)).trans b2Bit, (b3Frame 19 (by decide)).trans b2s⟩

end DynStrings.Supplement.FusionFields

open DynStrings.Supplement DynStrings.Supplement.FusionFields

theorem solution {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (p width k : ℕ)
    (h : L.Valid w) (hp : p / L.blockWidth < 2 * L.pairs) (hk : 2 ≤ k)
    (hread : ProjectionRepairReady m L p width (k ^ 2 / 2))
    (hw : width ≤ w) (hfit : width * (k ^ 2 / 2) ≤ w)
    (hsize : L.bitOffset ≤ width - 1) (hmax : k ^ 2 / 2 ≤ L.maxShift + 1)
    (hcard : (bitSupport (L.mask ||| 2 ^ p)).card ≤ k) :
    let W := BitVec.ofNat w
    let out := run junk repairProjection ω ⟨0, m, .running⟩ 92
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      ∃ s < k ^ 2 / 2, (L.reset p s).Valid w ∧
        out.mem.regs 0 = .word (W (projectionShiftWord (L.reset p s))) ∧
        out.mem.regs 16 = .word (W (L.reset p s).mask) ∧ out.mem.regs 19 = .word (W s) :=
  repairProjection_correct junk ω m L p width k h hp hk hread hw hfit hsize hmax hcard
