-- Prove2me | solution 1 for DynStrings.Supplement.reference_counter_update
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-04T17:36:01.659891+00:00
-- url     : https://prove2.me/submissions/9173c15c-1829-467e-8417-0b57164a5e89

import Definitions.hex_5d.hex_be.Def_DynStrings_Supplement_ReferenceCounter

set_option Elab.async false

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

theorem FragmentSequenceTrace.consChecked {w : ℕ} {junk : ℕ → ℕ → BitVec w} {ω : Coins}
    {ret : ℕ} {code : Program} {rest : List Program} {m out : Mem w} {t T : ℕ}
    (h : checkLinkedFragment code ret = true) (hne : 0 < code.length)
    (hret : m.regs ret ≠ .word 0) (hs : (run junk code ω ⟨0, m, .running⟩ t).status = .halted)
    (tail : FragmentSequenceTrace junk ω ret rest T (run junk code ω ⟨0, m, .running⟩ t).mem out) :
    FragmentSequenceTrace junk ω ret (code :: rest) (t + T) m out := by
  obtain ⟨hpc, hreg⟩ := checkLinkedFragment_sound h
  exact .cons hne hpc hreg hret hs tail

/-- A trace can be linked through any nonzero register that its
fragments never write. The standalone runs themselves are unchanged. -/
theorem FragmentSequenceTrace.retarget {w : ℕ} {junk : ℕ → ℕ → BitVec w} {ω : Coins}
    {ret nextRet : ℕ} {codes : List Program} {T : ℕ} {m out : Mem w}
    (tr : FragmentSequenceTrace junk ω ret codes T m out)
    (hframe : ∀ code ∈ codes, PrivateRegister code nextRet)
    (hret : m.regs nextRet ≠ .word 0) :
    FragmentSequenceTrace junk ω nextRet codes T m out := by
  induction tr with
  | nil m => exact .nil m
  | @cons code rest m out t T hp hc _ _ hh tail ih =>
    have hcode := hframe code (by simp)
    have hafter : (run junk code ω ⟨0, m, .running⟩ t).mem.regs nextRet ≠ .word 0 := by
      rw [run_private_register junk ω hcode]
      exact hret
    have htail : ∀ p ∈ rest, PrivateRegister p nextRet :=
      fun p hp => hframe p (List.mem_cons_of_mem _ hp)
    exact .cons hp hc hcode hret hh (ih htail hafter)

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

/-- A finite write-set check supplies frame conditions even for routines
with occasional writes to high registers. -/
def writesAmong (code : Program) (registers : List ℕ) : Bool :=
  code.all fun ins => (ins.destination.map (fun j => decide (j ∈ registers))).getD true

theorem run_preserves_outside {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} {registers : List ℕ} (h : writesAmong code registers = true)
    (start : Config w) (t j : ℕ) (hj : j ∉ registers) :
    (run junk code ω start t).mem.regs j = start.mem.regs j := by
  apply run_private_register junk ω _ start t
  intro ins hi he
  have hc := List.all_eq_true.mp h ins hi
  rw [he, Option.map_some, Option.getD_some, decide_eq_true_eq] at hc
  exact hj hc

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

private instance (len pc : ℕ) (ins : Instr) : Decidable (ins.inside len pc) := by
  cases ins <;> unfold Instr.inside <;> infer_instance

/-- Check an instruction and its program counter together in one pass. -/
def checkLinkedFragmentIndexed (code : Program) (ret : ℕ) : Bool :=
  let len := code.length
  code.zipIdx.all fun p => decide (p.1.inside len p.2 ∧ p.1.destination ≠ some ret)

theorem checkLinkedFragmentIndexed_sound {code : Program} {ret : ℕ}
    (h : checkLinkedFragmentIndexed code ret = true) : ClosedFragment code ∧ PrivateRegister code ret := by
  have valid (ins : Instr) (pc : ℕ) (hm : (ins, pc) ∈ code.zipIdx) :
      ins.inside code.length pc ∧ ins.destination ≠ some ret :=
    of_decide_eq_true (List.all_eq_true.mp h (ins, pc) hm)
  constructor
  · intro pc hp
    exact (valid code[pc] pc (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hp))).1
  · intro ins hm
    obtain ⟨pc, hp, rfl⟩ := List.mem_iff_getElem.mp hm
    exact (valid code[pc] pc (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hp))).2

theorem FragmentSequenceTrace.consIndexed {w : ℕ} {junk : ℕ → ℕ → BitVec w} {ω : Coins}
    {ret : ℕ} {code : Program} {rest : List Program} {m out : Mem w} {t T : ℕ}
    (h : checkLinkedFragmentIndexed code ret = true) (hne : 0 < code.length)
    (hret : m.regs ret ≠ .word 0) (hs : (run junk code ω ⟨0, m, .running⟩ t).status = .halted)
    (tail : FragmentSequenceTrace junk ω ret rest T (run junk code ω ⟨0, m, .running⟩ t).mem out) :
    FragmentSequenceTrace junk ω ret (code :: rest) (t + T) m out := by
  obtain ⟨hpc, hreg⟩ := checkLinkedFragmentIndexed_sound h
  exact .cons hne hpc hreg hret hs tail

end DynStrings.Supplement

namespace DynStrings.Supplement



private def subtractBorrow {w : ℕ} (a carry : BitVec w) : BitVec w :=
  if a.toNat < carry.toNat then 1 else 0

private theorem wordOne_toNat {w : ℕ} (hw : 0 < w) : (1 : BitVec w).toNat = 1 := by
  change 1 % 2 ^ w = 1
  exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw.ne')

private theorem subtractBorrow_value {w : ℕ} (a carry : BitVec w) (hw : 0 < w) :
    (subtractBorrow a carry).toNat = if a.toNat < carry.toNat then 1 else 0 := by
  unfold subtractBorrow
  split
  · exact wordOne_toNat hw
  · rfl

private theorem subtractBorrow_balance {w : ℕ} (a carry : BitVec w) (hw : 0 < w) :
    (a - carry).toNat + carry.toNat = a.toNat + 2 ^ w * (subtractBorrow a carry).toNat := by
  rw [subtractBorrow_value a carry hw]
  split
  · rename_i h
    rw [BitVec.toNat_sub_of_lt (show a < carry from h), Nat.mul_one]
    have hc := carry.isLt
    omega
  · rename_i h
    have hb : carry ≤ a := Nat.le_of_not_gt h
    rw [BitVec.toNat_sub_of_le hb, Nat.mul_zero, Nat.add_zero]
    exact Nat.sub_add_cancel (Nat.le_of_not_gt h)

private theorem referenceCount_sub_one {w : ℕ} (a b c d : BitVec w) (hw : 0 < w)
    (positive : 0 < referenceCountValue a b c d) :
    let bIn := subtractBorrow a 1
    let cIn := subtractBorrow b bIn
    let dIn := subtractBorrow c cIn
    referenceCountValue (a - 1) (b - bIn) (c - cIn) (d - dIn) + 1 =
      referenceCountValue a b c d := by
  intro bIn cIn dIn
  let final := subtractBorrow d dIn
  have dropA := subtractBorrow_balance a (1 : BitVec w) hw
  have dropB := congrArg (fun n => (2 ^ w) * n) (subtractBorrow_balance b bIn hw)
  have dropC := congrArg (fun n => (2 ^ w) ^ 2 * n) (subtractBorrow_balance c cIn hw)
  have dropD := congrArg (fun n => (2 ^ w) ^ 3 * n) (subtractBorrow_balance d dIn hw)
  change (a - 1).toNat + (1 : BitVec w).toNat = a.toNat + 2 ^ w * bIn.toNat at dropA
  have lowOne := wordOne_toNat hw
  rw [lowOne] at dropA
  change (2 ^ w) * ((b - bIn).toNat + bIn.toNat) = (2 ^ w) * (b.toNat + 2 ^ w * cIn.toNat) at dropB
  change (2 ^ w) ^ 2 * ((c - cIn).toNat + cIn.toNat) =
    (2 ^ w) ^ 2 * (c.toNat + 2 ^ w * dIn.toNat) at dropC
  change (2 ^ w) ^ 3 * ((d - dIn).toNat + dIn.toNat) =
    (2 ^ w) ^ 3 * (d.toNat + 2 ^ w * final.toNat) at dropD
  simp only [Nat.mul_add, ← Nat.mul_assoc, ← pow_succ, show 2 ^ w * 2 ^ w = (2 ^ w) ^ 2 by ring] at dropB dropC dropD
  have borrow (x y : BitVec w) (h : 0 < (subtractBorrow x y).toNat) :
      x.toNat < y.toNat := by
    by_contra bad
    rw [subtractBorrow_value x y hw, if_neg bad] at h
    exact Nat.lt_irrefl 0 h
  have bound (x y : BitVec w) : (subtractBorrow x y).toNat ≤ 1 := by
    rw [subtractBorrow_value x y hw]
    split <;> decide
  have hFinal : final.toNat = 0 := by
    by_contra hf
    have hd := borrow d dIn (Nat.pos_of_ne_zero hf)
    have hc := borrow c cIn (Nat.zero_le _ |>.trans_lt hd)
    have hb := borrow b bIn (Nat.zero_le _ |>.trans_lt hc)
    have ha := borrow a 1 (Nat.zero_le _ |>.trans_lt hb)
    have bd : dIn.toNat ≤ 1 := bound c cIn
    have bc : cIn.toNat ≤ 1 := bound b bIn
    have bb : bIn.toNat ≤ 1 := bound a 1
    have aZero : a.toNat = 0 := by omega
    have bZero : b.toNat = 0 := by omega
    have cZero : c.toNat = 0 := by omega
    have dZero : d.toNat = 0 := by omega
    simp [referenceCountValue, aZero, bZero, cZero, dZero] at positive
  rw [hFinal, Nat.mul_zero, Nat.add_zero] at dropD
  norm_num only [Nat.reduceAdd] at dropB dropC dropD
  unfold referenceCountValue
  omega

private theorem referenceCount_zero {w : ℕ} (a b c d : BitVec w) :
    a ||| b ||| c ||| d = 0 ↔ referenceCountValue a b c d = 0 := by
  have powPos : 0 < 2 ^ w := Nat.two_pow_pos w
  have digitZero (x : BitVec w) : x = 0#w ↔ x.toNat = 0 := by
    constructor
    · intro he
      simp [he]
    · intro he
      apply BitVec.eq_of_toNat_eq
      simpa using he
  change (a ||| b ||| c ||| d = 0#w) ↔ referenceCountValue a b c d = 0
  simp only [BitVec.or_eq_zero_iff]
  simp only [referenceCountValue, Nat.add_eq_zero_iff, mul_eq_zero,
    (pow_ne_zero _ powPos.ne'), powPos.ne', false_or, digitZero]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
/-- The register-only decrement is exact for a positive reference
count and signals whether the final owning reference has disappeared. -/
theorem decrementReferenceCount_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (a b c d : BitVec w) (hw : 0 < w) (positive : 0 < referenceCountValue a b c d)
    (ha : m.regs 0 = .word a) (hb : m.regs 1 = .word b) (hc : m.regs 2 = .word c) (hd : m.regs 3 = .word d) :
    let out := run junk decrementReferenceCount ω ⟨0, m, .running⟩ 19
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      ∃ a' b' c' d' : BitVec w, out.mem.regs 0 = .word a' ∧ out.mem.regs 1 = .word b' ∧
        out.mem.regs 2 = .word c' ∧ out.mem.regs 3 = .word d' ∧
        referenceCountValue a' b' c' d' = referenceCountValue a b c d - 1 ∧
        out.mem.regs 5 = .word (if referenceCountValue a b c d = 1 then 1 else 0) := by
  intro out
  let bIn := subtractBorrow a 1
  let cIn := subtractBorrow b bIn
  let dIn := subtractBorrow c cIn
  let a' := a - 1
  let b' := b - bIn
  let c' := c - cIn
  let d' := d - dIn
  have norm := referenceCount_sub_one a b c d hw positive
  have count : referenceCountValue a' b' c' d' = referenceCountValue a b c d - 1 := by
    change referenceCountValue a' b' c' d' + 1 = referenceCountValue a b c d at norm
    omega
  have zero : a' ||| b' ||| c' ||| d' = 0 ↔ referenceCountValue a b c d = 1 := by
    rw [referenceCount_zero, count]
    omega
  have flag : (if a' ||| b' ||| c' ||| d' = 0 then (1 : BitVec w) else 0) =
      if referenceCountValue a b c d = 1 then 1 else 0 := by simp only [zero]
  refine ⟨?_, ?_, ?_, ?_, a', b', c', d', ?_, ?_, ?_, ?_, count, ?_⟩ <;>
    simp [out, run, Function.iterate_succ_apply', step, decrementReferenceCount, BinOp.eval, Mem.setReg,
      Function.update, ha, hb, hc, hd, a', b', c', d', dIn, cIn, bIn, subtractBorrow]
  simpa [a', b', c', d', dIn, cIn, bIn, subtractBorrow] using flag

end DynStrings.Supplement

namespace DynStrings.Supplement





private theorem complementReferenceCount_value {w : ℕ} (a b c d : BitVec w) :
    referenceCountValue (~~~a) (~~~b) (~~~c) (~~~d) + referenceCountValue a b c d = (2 ^ w) ^ 4 - 1 := by
  let B := 2 ^ w
  have hB : 0 < B := Nat.two_pow_pos w
  have digit (x : BitVec w) : (~~~x).toNat + x.toNat = B - 1 := by
    rw [BitVec.toNat_not]
    exact Nat.sub_add_cancel (Nat.le_sub_one_of_lt x.isLt)
  let S := 1 + B + B ^ 2 + B ^ 3
  calc
    _ = ((~~~a).toNat + a.toNat) + B * ((~~~b).toNat + b.toNat) +
        B ^ 2 * ((~~~c).toNat + c.toNat) + B ^ 3 * ((~~~d).toNat + d.toNat) := by
      unfold referenceCountValue B
      ring
    _ = (B - 1) * S := by rw [digit a, digit b, digit c, digit d]; unfold S; ring
    _ = B ^ 4 - 1 := by
      have hb : B - 1 + 1 = B := Nat.sub_add_cancel hB
      have hMul := congrArg (· * S) hb
      have hPow : B ^ 4 - 1 + 1 = B ^ 4 := Nat.sub_add_cancel (Nat.pow_pos hB)
      dsimp [S] at hMul ⊢
      nlinarith only [hMul, hPow]

private def complementReferenceMem {w : ℕ} (m : Mem w) (a b c d : BitVec w) : Mem w :=
  (((((m.setReg 4 (.word (BitVec.allOnes w))).setReg 5 (.word 1)).setReg 0 (.word (~~~a))).setReg 1
    (.word (~~~b))).setReg 2 (.word (~~~c))).setReg 3 (.word (~~~d))

private theorem complementReferenceCount_run {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (a b c d : BitVec w)
    (ha : m.regs 0 = .word a) (hb : m.regs 1 = .word b) (hc : m.regs 2 = .word c) (hd : m.regs 3 = .word d) :
    run junk complementReferenceCount ω ⟨0, m, .running⟩ 8 =
      ⟨7, complementReferenceMem m a b c d, .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, complementReferenceCount, BinOp.eval, complementReferenceMem,
    Mem.setReg, Function.update, ha, hb, hc, hd, BitVec.neg_one_eq_allOnes]
  funext j
  by_cases h : j = 4 <;> simp [Function.update, h]

attribute [local irreducible] run incrementReferenceCount

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
/-- Retain adds one to a persisted reference count known to have room.
The fast path changes only the four output words and its scratch registers. -/
theorem incrementReferenceCount_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (a b c d : BitVec w) (hw : 0 < w) (room : referenceCountValue a b c d < (2 ^ w) ^ 4 - 1)
    (ha : m.regs 0 = .word a) (hb : m.regs 1 = .word b) (hc : m.regs 2 = .word c) (hd : m.regs 3 = .word d) :
    let out := run junk incrementReferenceCount ω ⟨0, m, .running⟩ 37
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      ∃ a' b' c' d', out.mem.regs 0 = .word a' ∧ out.mem.regs 1 = .word b' ∧
        out.mem.regs 2 = .word c' ∧ out.mem.regs 3 = .word d' ∧
        referenceCountValue a' b' c' d' = referenceCountValue a b c d + 1 := by
  intro out
  let start := m.setReg 11 (.word 1)
  let A := complementReferenceMem start a b c d
  let R := run junk decrementReferenceCount ω ⟨0, A, .running⟩ 19
  have startRet : start.regs 11 ≠ .word 0 := by simp [start, Mem.setReg, hw.ne']
  have aRet : A.regs 11 ≠ .word 0 := by
    simpa [A, complementReferenceMem, Mem.setReg, Function.update] using startRet
  have aRun : run junk complementReferenceCount ω ⟨0, start, .running⟩ 8 = ⟨7, A, .halted⟩ :=
    complementReferenceCount_run junk ω start a b c d
      (by simpa [start, Mem.setReg, Function.update] using ha)
      (by simpa [start, Mem.setReg, Function.update] using hb)
      (by simpa [start, Mem.setReg, Function.update] using hc)
      (by simpa [start, Mem.setReg, Function.update] using hd)
  have sum := complementReferenceCount_value a b c d
  have positive : 0 < referenceCountValue (~~~a) (~~~b) (~~~c) (~~~d) := by omega
  obtain ⟨rH, rHeap, rNext, rCoin, aa, bb, cc, dd, rA, rB, rC, rD, count, _⟩ :=
    decrementReferenceCount_correct junk ω A (~~~a) (~~~b) (~~~c) (~~~d) hw positive
      (by simp [A, complementReferenceMem, Mem.setReg, Function.update])
      (by simp [A, complementReferenceMem, Mem.setReg, Function.update])
      (by simp [A, complementReferenceMem, Mem.setReg, Function.update])
      (by simp [A, complementReferenceMem, Mem.setReg, Function.update])
  let final := complementReferenceMem R.mem aa bb cc dd
  have rRet : R.mem.regs 11 ≠ .word 0 :=
    (run_preserves_high junk ω (show writesBelow decrementReferenceCount 8 = true by decide)
      ⟨0, A, .running⟩ 19 11 (by decide)).symm ▸ aRet
  have fRun := complementReferenceCount_run junk ω R.mem aa bb cc dd rA rB rC rD
  have trace : FragmentSequenceTrace junk ω 11 incrementReferenceStages 35 start final := by
    change FragmentSequenceTrace junk ω 11
      [complementReferenceCount, decrementReferenceCount, complementReferenceCount] (8 + (19 + (8 + 0))) start _
    refine .consIndexed (by decide) (by decide) startRet (congrArg Config.status aRun) ?_
    rw [aRun]
    refine .consIndexed (by decide) (by decide) aRet rH ?_
    refine .consIndexed (by decide) (by decide) rRet (congrArg Config.status fRun) ?_
    rw [fRun]
    exact .nil _
  have hFirst : run junk incrementReferenceCount ω ⟨0, m, .running⟩ 1 = ⟨1, start, .running⟩ := by
    have h0 : incrementReferenceCount[0]? = some (.const 11 1) := by
      unfold incrementReferenceCount incrementReferencePrologue
      rfl
    simp [run, step, h0, start]
  have hOut : out = ⟨1 + (linkSequence 11 1 incrementReferenceStages).length, final, .halted⟩ := by
    change run junk incrementReferenceCount ω ⟨0, m, .running⟩ 37 = _
    rw [show 37 = 1 + (35 + 1) by decide, run_add_steps, hFirst]
    simpa only [incrementReferenceCount, show incrementReferencePrologue.length = 1 from rfl] using
      trace.haltAt junk ω 11 incrementReferencePrologue
  rw [hOut]
  refine ⟨rfl, rHeap, rNext, rCoin, ~~~aa, ~~~bb, ~~~cc, ~~~dd, ?_, ?_, ?_, ?_, ?_⟩
  · simp [final, complementReferenceMem, Mem.setReg, Function.update]
  · simp [final, complementReferenceMem, Mem.setReg, Function.update]
  · simp [final, complementReferenceMem, Mem.setReg, Function.update]
  · simp [final, complementReferenceMem, Mem.setReg, Function.update]
  · have last := complementReferenceCount_value aa bb cc dd
    omega

end DynStrings.Supplement

namespace DynStrings.Supplement









private def loadedReferenceMem {w : ℕ} (m : Mem w) (B : Block w) : Mem w :=
  let a := ((m.setReg 0 (B.data 0)).setReg 1 (B.data 1)).setReg 2 (B.data 2)
  (a.setReg 3 (B.data 3)).setReg 9 (.word (BitVec.ofNat w 3))

private theorem releaseReference_offsets {w : ℕ} (hw : 2 ≤ w) (i : ℕ) (hi : i < 4) :
    (BitVec.ofNat w i).toNat = i := by
  have hB : 4 ≤ 2 ^ w := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hw
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hi.trans_le hB)]

private theorem loadReferenceCount_run {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (entry : ℕ) (B : Block w) (hw : 2 ≤ w) (size : 4 ≤ B.size)
    (atEntry : m.heap entry = some B) (ptr : m.regs 8 = .ptr entry) :
    run junk loadReferenceCount ω ⟨0, m, .running⟩ 9 = ⟨8, loadedReferenceMem m B, .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadReferenceCount, loadedReferenceMem, Mem.setReg,
    Function.update, ptr, atEntry, -BitVec.toNat_ofNat, releaseReference_offsets hw 0 (by decide),
    releaseReference_offsets hw 1 (by decide), releaseReference_offsets hw 2 (by decide), releaseReference_offsets hw 3 (by decide),
    show 0 < B.size by omega, show 1 < B.size by omega, show 2 < B.size by omega, show 3 < B.size by omega]
  funext j
  by_cases h : j = 9 <;> simp [Function.update, h]

private def storedReferenceMem {w : ℕ} (m : Mem w) (entry : ℕ) (B : Block w) : Mem w :=
  let written := writeReferenceDigits B (m.regs 0) (m.regs 1) (m.regs 2) (m.regs 3)
  let a := m.setReg 9 (.word (BitVec.ofNat w 3))
  { a with heap := Function.update m.heap entry (some written) }

private theorem storeReferenceCount_run {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (entry : ℕ) (B : Block w) (hw : 2 ≤ w) (size : 4 ≤ B.size) (own : B.callerOwned = false)
    (atEntry : m.heap entry = some B) (ptr : m.regs 8 = .ptr entry) :
    run junk storeReferenceCount ω ⟨0, m, .running⟩ 9 = ⟨8, storedReferenceMem m entry B, .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, storeReferenceCount, storedReferenceMem, writeReferenceDigits, Mem.setReg,
    Function.update, ptr, atEntry, own, -BitVec.toNat_ofNat, releaseReference_offsets hw 0 (by decide),
    releaseReference_offsets hw 1 (by decide), releaseReference_offsets hw 2 (by decide), releaseReference_offsets hw 3 (by decide),
    show 0 < B.size by omega, show 1 < B.size by omega, show 2 < B.size by omega, show 3 < B.size by omega]

attribute [local irreducible] run updateReferenceCount

private def referenceUpdateStart {w : ℕ} (m : Mem w) (B : Block w) : Mem w :=
  loadedReferenceMem (m.setReg 10 (.word 1)) B

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2600000 in
private theorem updateReferenceCount_run {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (entry : ℕ) (B : Block w) (hw : 2 ≤ w) (size : 4 ≤ B.size) (own : B.callerOwned = false)
    (atEntry : m.heap entry = some B) (ptr : m.regs 8 = .ptr entry)
    (body : Program) (time : ℕ) (hBody : ClosedFragment body) (hLen : 0 < body.length)
    (hReturn : PrivateRegister body 10) (hPtr : PrivateRegister body 8) :
    let A := referenceUpdateStart m B
    let R := run junk body ω ⟨0, A, .running⟩ time
    R.status = .halted → R.mem.heap = m.heap →
    let finish := storedReferenceMem R.mem entry B
    run junk (updateReferenceCount body) ω ⟨0, m, .running⟩ (time + 20) =
      ⟨1 + (linkSequence 10 1 (updateReferenceStages body)).length, finish, .halted⟩ := by
  intro A R rH rHeap finish
  let start := m.setReg 10 (.word 1)
  have hw0 : 0 < w := by omega
  have startRet : start.regs 10 ≠ .word 0 := by simp [start, Mem.setReg, hw0.ne']
  have aRun : run junk loadReferenceCount ω ⟨0, start, .running⟩ 9 = ⟨8, A, .halted⟩ :=
    loadReferenceCount_run junk ω start entry B hw size atEntry
      (by simpa [start, Mem.setReg, Function.update] using ptr)
  have aRet : A.regs 10 ≠ .word 0 := by
    simp [A, referenceUpdateStart, loadedReferenceMem, Mem.setReg, Function.update, hw0.ne']
  have rRet : R.mem.regs 10 ≠ .word 0 :=
    (run_private_register junk ω hReturn ⟨0, A, .running⟩ time).symm ▸ aRet
  have rPtr : R.mem.regs 8 = .ptr entry := by
    refine (run_private_register junk ω hPtr ⟨0, A, .running⟩ time).trans ?_
    simpa [A, referenceUpdateStart, loadedReferenceMem, Mem.setReg, Function.update] using ptr
  have rEntry : R.mem.heap entry = some B := (congrFun rHeap entry).trans atEntry
  have fRun : run junk storeReferenceCount ω ⟨0, R.mem, .running⟩ 9 = ⟨8, finish, .halted⟩ :=
    storeReferenceCount_run junk ω R.mem entry B hw size own rEntry rPtr
  have trace : FragmentSequenceTrace junk ω 10 (updateReferenceStages body) (9 + (time + 9)) start finish := by
    change FragmentSequenceTrace junk ω 10 [loadReferenceCount, body, storeReferenceCount] (9 + (time + 9)) start _
    refine .consIndexed (by decide) (by decide) startRet (congrArg Config.status aRun) ?_
    rw [aRun]
    refine .cons hLen hBody hReturn aRet rH ?_
    change FragmentSequenceTrace junk ω 10 [storeReferenceCount] (9 + 0) R.mem finish
    refine .consIndexed (by decide) (by decide) rRet (congrArg Config.status fRun) ?_
    rw [fRun]
    exact .nil _
  have hFirst : run junk (updateReferenceCount body) ω ⟨0, m, .running⟩ 1 = ⟨1, start, .running⟩ := by
    have h0 : (updateReferenceCount body)[0]? = some (.const 10 1) := by
      unfold updateReferenceCount updateReferencePrologue
      rfl
    simp [run, step, h0, start]
  rw [show time + 20 = 1 + ((9 + (time + 9)) + 1) by omega, run_add_steps, hFirst]
  simpa only [updateReferenceCount, show updateReferencePrologue.length = 1 from rfl] using
    trace.haltAt junk ω 10 updateReferencePrologue

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2600000 in
/-- Release updates precisely the counter cells, retains allocation and
all unrelated blocks, and reports that the last owner dropped its reference. -/
theorem releaseReferenceCount_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (entry : ℕ) (B : Block w) (a b c d : BitVec w) (hw : 2 ≤ w)
    (size : 4 ≤ B.size) (own : B.callerOwned = false)
    (atEntry : m.heap entry = some B) (ptr : m.regs 8 = .ptr entry)
    (ha : B.data 0 = .word a) (hb : B.data 1 = .word b) (hc : B.data 2 = .word c) (hd : B.data 3 = .word d)
    (positive : 0 < referenceCountValue a b c d) :
    let out := run junk releaseReferenceCount ω ⟨0, m, .running⟩ 39
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      (∀ j, j ≠ entry → out.mem.heap j = m.heap j) ∧
      out.mem.regs 5 = .word (if referenceCountValue a b c d = 1 then 1 else 0) ∧
      ∃ a' b' c' d', out.mem.heap entry = some (writeReferenceDigits B (.word a') (.word b') (.word c') (.word d')) ∧
        referenceCountValue a' b' c' d' = referenceCountValue a b c d - 1 := by
  intro out
  let aMem := referenceUpdateStart m B
  let r := run junk decrementReferenceCount ω ⟨0, aMem, .running⟩ 19
  let finish := storedReferenceMem r.mem entry B
  have hw0 : 0 < w := by omega
  obtain ⟨rH, rHeap, rNext, rCoin, a', b', c', d', hA, hB, hC, hD, count, flag⟩ :=
    decrementReferenceCount_correct junk ω aMem a b c d hw0 positive
      (by simpa [aMem, referenceUpdateStart, loadedReferenceMem, Mem.setReg, Function.update] using ha)
      (by simpa [aMem, referenceUpdateStart, loadedReferenceMem, Mem.setReg, Function.update] using hb)
      (by simpa [aMem, referenceUpdateStart, loadedReferenceMem, Mem.setReg, Function.update] using hc)
      (by simpa [aMem, referenceUpdateStart, loadedReferenceMem, Mem.setReg, Function.update] using hd)
  have closed := checkLinkedFragmentIndexed_sound
    (show checkLinkedFragmentIndexed decrementReferenceCount 10 = true by decide)
  have hOut : out = ⟨1 + (linkSequence 10 1 (updateReferenceStages decrementReferenceCount)).length,
      finish, .halted⟩ :=
    updateReferenceCount_run junk ω m entry B hw size own atEntry ptr decrementReferenceCount 19 closed.1
      (by decide) closed.2
      (writesBelow_private (show writesBelow decrementReferenceCount 8 = true by decide) le_rfl) rH rHeap
  rw [hOut]
  refine ⟨rfl, rNext, rCoin, ?_, ?_, a', b', c', d', ?_, count⟩
  · intro j hj
    have preserved : r.mem.heap j = m.heap j := congrFun rHeap j
    simpa [finish, storedReferenceMem, Function.update, hj] using preserved
  · simpa [finish, storedReferenceMem, Mem.setReg, Function.update] using flag
  · change r.mem.regs 0 = .word a' at hA
    change r.mem.regs 1 = .word b' at hB
    change r.mem.regs 2 = .word c' at hC
    change r.mem.regs 3 = .word d' at hD
    simp [finish, storedReferenceMem, Function.update, hA, hB, hC, hD]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2600000 in
/-- Retain changes only the counter cells and preserves the rest of the
heap. The input bound guarantees that the increment fits. -/
theorem retainReferenceCount_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (entry : ℕ) (B : Block w) (a b c d : BitVec w) (hw : 2 ≤ w)
    (size : 4 ≤ B.size) (own : B.callerOwned = false)
    (atEntry : m.heap entry = some B) (ptr : m.regs 8 = .ptr entry)
    (ha : B.data 0 = .word a) (hb : B.data 1 = .word b) (hc : B.data 2 = .word c) (hd : B.data 3 = .word d)
    (room : referenceCountValue a b c d < (2 ^ w) ^ 4 - 1) :
    let out := run junk retainReferenceCount ω ⟨0, m, .running⟩ 57
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      (∀ j, j ≠ entry → out.mem.heap j = m.heap j) ∧
      ∃ a' b' c' d', out.mem.heap entry = some (writeReferenceDigits B (.word a') (.word b') (.word c') (.word d')) ∧
        referenceCountValue a' b' c' d' = referenceCountValue a b c d + 1 := by
  intro out
  let aMem := referenceUpdateStart m B
  let r := run junk incrementReferenceCount ω ⟨0, aMem, .running⟩ 37
  let finish := storedReferenceMem r.mem entry B
  have hw0 : 0 < w := by omega
  obtain ⟨rH, rHeap, rNext, rCoin, a', b', c', d', hA, hB, hC, hD, count⟩ :=
    incrementReferenceCount_correct junk ω aMem a b c d hw0 room
      (by simpa [aMem, referenceUpdateStart, loadedReferenceMem, Mem.setReg, Function.update] using ha)
      (by simpa [aMem, referenceUpdateStart, loadedReferenceMem, Mem.setReg, Function.update] using hb)
      (by simpa [aMem, referenceUpdateStart, loadedReferenceMem, Mem.setReg, Function.update] using hc)
      (by simpa [aMem, referenceUpdateStart, loadedReferenceMem, Mem.setReg, Function.update] using hd)
  have closed := checkLinkedFragmentIndexed_sound
    (show checkLinkedFragmentIndexed incrementReferenceCount 10 = true by decide)
  have privatePtr := checkLinkedFragmentIndexed_sound
    (show checkLinkedFragmentIndexed incrementReferenceCount 8 = true by decide)
  have hOut : out = ⟨1 + (linkSequence 10 1 (updateReferenceStages incrementReferenceCount)).length,
      finish, .halted⟩ :=
    updateReferenceCount_run junk ω m entry B hw size own atEntry ptr incrementReferenceCount 37 closed.1
      (by decide) closed.2 privatePtr.2 rH rHeap
  rw [hOut]
  refine ⟨rfl, rNext, rCoin, ?_, a', b', c', d', ?_, count⟩
  · intro j hj
    have preserved : r.mem.heap j = m.heap j := congrFun rHeap j
    simpa [finish, storedReferenceMem, Function.update, hj] using preserved
  · change r.mem.regs 0 = .word a' at hA
    change r.mem.regs 1 = .word b' at hB
    change r.mem.regs 2 = .word c' at hC
    change r.mem.regs 3 = .word d' at hD
    simp [finish, storedReferenceMem, Function.update, hA, hB, hC, hD]

end DynStrings.Supplement

open DynStrings.Supplement

theorem solution :
    ∀ {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
      (entry : ℕ) (B : Block w) (a b c d : BitVec w),
      2 ≤ w → 4 ≤ B.size → B.callerOwned = false → m.heap entry = some B → m.regs 8 = .ptr entry →
      B.data 0 = .word a → B.data 1 = .word b → B.data 2 = .word c → B.data 3 = .word d →
      (0 < referenceCountValue a b c d →
        let out := run junk releaseReferenceCount ω ⟨0, m, .running⟩ 39
        out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
          (∀ j, j ≠ entry → out.mem.heap j = m.heap j) ∧
          out.mem.regs 5 = .word (if referenceCountValue a b c d = 1 then 1 else 0) ∧
          ∃ a' b' c' d', out.mem.heap entry = some (writeReferenceDigits B (.word a') (.word b') (.word c') (.word d')) ∧
            referenceCountValue a' b' c' d' = referenceCountValue a b c d - 1) ∧
      (referenceCountValue a b c d < (2 ^ w) ^ 4 - 1 →
        let out := run junk retainReferenceCount ω ⟨0, m, .running⟩ 57
        out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
          (∀ j, j ≠ entry → out.mem.heap j = m.heap j) ∧
          ∃ a' b' c' d', out.mem.heap entry = some (writeReferenceDigits B (.word a') (.word b') (.word c') (.word d')) ∧
            referenceCountValue a' b' c' d' = referenceCountValue a b c d + 1) := by
  intro w junk ω m entry B a b c d hw size own atEntry ptr ha hb hc hd
  exact ⟨releaseReferenceCount_correct junk ω m entry B a b c d hw size own atEntry ptr ha hb hc hd,
    retainReferenceCount_correct junk ω m entry B a b c d hw size own atEntry ptr ha hb hc hd⟩
