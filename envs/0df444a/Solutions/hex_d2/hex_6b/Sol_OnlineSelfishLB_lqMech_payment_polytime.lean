-- Prove2me | solution 1 for OnlineSelfishLB.lqMech_payment_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:02:32.332312+00:00
-- url     : https://prove2.me/submissions/a681c595-27e1-494c-adc5-436bad1d8a58

import Mathlib
import Definitions.hex_d4.hex_f2.Def_BlottoFPTAS_Main_BitRAM
import Definitions.hex_fe.hex_fe.Def_BlottoFPTAS_Main_Sizes
import Definitions.hex_a1.hex_06.Def_OnlineSelfishLB_PolyTime
import Definitions.hex_13.hex_e9.Def_OnlineSelfishLB_CertMech
import Definitions.hex_27.hex_e4.Def_OnlineSelfishLB_SpeedSizeFeasible
import Definitions.hex_0a.hex_e0.Def_OnlineSelfishLB_LqMech
import Theorems.hex_c1.hex_33.Thm_OnlineSelfishLB_lemma_18
import Theorems.hex_7d.hex_04.Thm_OnlineSelfishLB_lemma_8

-- ===== Solutions.Work.RamCore =====
section
/-!
# A structured layer over the log-cost rational RAM `BlottoFPTAS.Main.BitRAM`

Structured statements (straight-line code, sequencing, conditionals and while loops) compiled to
instruction lists with absolute jump targets, a big-step semantics on machine states, and the
simulation theorem: a big-step execution is realized by the compiled code.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-- Plain instructions: no jump and no halt. -/
def Plain : Instr → Prop
  | .jle _ _ => False
  | .halt => False
  | _ => True

/-- The effect of a plain instruction on a state (the program counter is not touched). -/
noncomputable def eff (inp : List Bool) (ω : ℕ → Bool) (i : Instr) (s : State) : State :=
  match i with
  | .const d q => { s with regs := s.regs.update d q, cost := s.cost + 1 + ratSize q }
  | .add d a b => { s with regs := s.regs.update d (s.regs a + s.regs b), cost := s.cost + 1 + ratSize (s.regs a) + ratSize (s.regs b) }
  | .sub d a b => { s with regs := s.regs.update d (s.regs a - s.regs b), cost := s.cost + 1 + ratSize (s.regs a) + ratSize (s.regs b) }
  | .mul d a b => { s with regs := s.regs.update d (s.regs a * s.regs b), cost := s.cost + 1 + ratSize (s.regs a) + ratSize (s.regs b) }
  | .div d a b => { s with regs := s.regs.update d (s.regs a / s.regs b), cost := s.cost + 1 + ratSize (s.regs a) + ratSize (s.regs b) }
  | .floor d a => { s with regs := s.regs.update d (⌊s.regs a⌋ : ℚ), cost := s.cost + 1 + ratSize (s.regs a) }
  | .gcd d a b => { s with regs := s.regs.update d ((Int.gcd ⌊s.regs a⌋ ⌊s.regs b⌋ : ℕ) : ℚ), cost := s.cost + 1 + ratSize (s.regs a) + ratSize (s.regs b) }
  | .load d a => { s with regs := s.regs.update d (s.mem ⌊s.regs a⌋), cost := s.cost + 1 + ratSize (s.regs a) + ratSize (s.mem ⌊s.regs a⌋) }
  | .store a src => { s with mem := s.mem.update ⌊s.regs a⌋ (s.regs src), cost := s.cost + 1 + ratSize (s.regs a) + ratSize (s.regs src) }
  | .coin d => { s with regs := s.regs.update d (bitVal (ω s.coins)), coins := s.coins + 1, cost := s.cost + 1 }
  | .inBit d => { s with regs := s.regs.update d (match inp[s.inPos]? with | some bit => bitVal bit | none => 2), inPos := s.inPos + 1, cost := s.cost + 1 }
  | .inBitAt d a => { s with regs := s.regs.update d (match (if 0 ≤ ⌊s.regs a⌋ then inp[(⌊s.regs a⌋).toNat]? else none) with | some bit => bitVal bit | none => 2), cost := s.cost + 1 + ratSize (s.regs a) }
  | .outBit src => { s with out := s.out ++ [decide (s.regs src ≠ 0)], cost := s.cost + 1 }
  | .jle _ _ => s
  | .halt => s

theorem step_plain (P : Program) (inp : List Bool) (ω : ℕ → Bool) (s : State) (i : Instr)
    (hP : P[s.pc]? = some i) (hi : Plain i) (hs : s.halted = false) :
    step P inp ω s = { eff inp ω i s with pc := s.pc + 1 } := by
  cases i <;> simp_all [step, eff, Plain] <;> congr 1

theorem eff_halted (inp : List Bool) (ω : ℕ → Bool) (i : Instr) (s : State) :
    (eff inp ω i s).halted = s.halted := by
  cases i <;> rfl

/-- Run straight-line plain code. -/
noncomputable def runP (inp : List Bool) (ω : ℕ → Bool) : List Instr → State → State
  | [], s => s
  | i :: is, s => runP inp ω is (eff inp ω i s)

theorem runP_append (inp : List Bool) (ω : ℕ → Bool) (c d : List Instr) (s : State) :
    runP inp ω (c ++ d) s = runP inp ω d (runP inp ω c s) := by
  induction c generalizing s with
  | nil => rfl
  | cons i is ih => exact ih _

theorem runP_halted (inp : List Bool) (ω : ℕ → Bool) (c : List Instr) (s : State) :
    (runP inp ω c s).halted = s.halted := by
  induction c generalizing s with
  | nil => rfl
  | cons i is ih => simp only [runP]; rw [ih, eff_halted]

/-- The register used by the unconditional jumps of compiled code. -/
def JR : ℕ := 1000

/-- Structured statements. `ifle c r s t`: run `c`, then if `r[r] ≤ 0` run `s` else `t`.
`wh c r s`: repeat { run `c`; if `r[r] ≤ 0` exit; run `s` }. -/
inductive St where
  | code (cs : List Instr)
  | seq (s t : St)
  | ifle (c : List Instr) (r : ℕ) (s t : St)
  | wh (c : List Instr) (r : ℕ) (s : St)

/-- Length of the compiled code. -/
def St.len : St → ℕ
  | .code cs => cs.length
  | .seq s t => s.len + t.len
  | .ifle c _ s t => c.length + 1 + t.len + 2 + s.len
  | .wh c _ s => c.length + 1 + s.len + 2

/-- Compile at absolute address `b`. -/
def St.comp : St → ℕ → List Instr
  | .code cs, _ => cs
  | .seq s t, b => s.comp b ++ t.comp (b + s.len)
  | .ifle c r s t, b =>
      c ++ [.jle r (b + c.length + 1 + t.len + 2)] ++ t.comp (b + c.length + 1) ++
        [.const JR 0, .jle JR (b + c.length + 1 + t.len + 2 + s.len)] ++
        s.comp (b + c.length + 1 + t.len + 2)
  | .wh c r s, b =>
      c ++ [.jle r (b + c.length + 1 + s.len + 2)] ++ s.comp (b + c.length + 1) ++
        [.const JR 0, .jle JR b]

theorem St.comp_length (s : St) (b : ℕ) : (s.comp b).length = s.len := by
  induction s generalizing b with
  | code cs => rfl
  | seq s t ihs iht => simp [St.comp, St.len, ihs, iht]
  | ifle c r s t ihs iht => simp [St.comp, St.len, ihs, iht]; omega
  | wh c r s ihs => simp [St.comp, St.len, ihs]; omega

/-- Cost of a conditional jump on register `r`. -/
def jc (r : ℕ) (a : State) : State := { a with cost := a.cost + 1 + ratSize (a.regs r) }

/-- Effect of the unconditional jump `const JR 0; jle JR _`. -/
noncomputable def jmp (a : State) : State := { a with regs := a.regs.update JR 0, cost := a.cost + 6 }

/-- Big-step semantics. -/
inductive Exec (inp : List Bool) (ω : ℕ → Bool) : St → State → State → Prop
  | code (cs : List Instr) (a : State) (h : ∀ i ∈ cs, Plain i) :
      Exec inp ω (.code cs) a (runP inp ω cs a)
  | seq {s t : St} {a b c : State} : Exec inp ω s a b → Exec inp ω t b c → Exec inp ω (.seq s t) a c
  | ifle_le {c : List Instr} {r : ℕ} {s t : St} {a b : State} (hc : ∀ i ∈ c, Plain i)
      (hr : (runP inp ω c a).regs r ≤ 0) (hs : Exec inp ω s (jc r (runP inp ω c a)) b) :
      Exec inp ω (.ifle c r s t) a b
  | ifle_gt {c : List Instr} {r : ℕ} {s t : St} {a b : State} (hc : ∀ i ∈ c, Plain i)
      (hr : 0 < (runP inp ω c a).regs r) (ht : Exec inp ω t (jc r (runP inp ω c a)) b) :
      Exec inp ω (.ifle c r s t) a (jmp b)
  | wh_done {c : List Instr} {r : ℕ} {s : St} {a : State} (hc : ∀ i ∈ c, Plain i)
      (hr : (runP inp ω c a).regs r ≤ 0) :
      Exec inp ω (.wh c r s) a (jc r (runP inp ω c a))
  | wh_step {c : List Instr} {r : ℕ} {s : St} {a b d : State} (hc : ∀ i ∈ c, Plain i)
      (hr : 0 < (runP inp ω c a).regs r) (hs : Exec inp ω s (jc r (runP inp ω c a)) b)
      (hw : Exec inp ω (.wh c r s) (jmp b) d) :
      Exec inp ω (.wh c r s) a d

theorem Exec.halted {inp : List Bool} {ω : ℕ → Bool} {s : St} {a b : State}
    (h : Exec inp ω s a b) : b.halted = a.halted := by
  induction h with
  | code cs a _ => exact runP_halted _ _ _ _
  | seq _ _ ih1 ih2 => rw [ih2, ih1]
  | ifle_le _ _ _ ih => rw [ih]; simp [jc, runP_halted]
  | ifle_gt _ _ _ ih => simp only [jmp]; rw [ih]; simp [jc, runP_halted]
  | wh_done _ _ => simp [jc, runP_halted]
  | wh_step _ _ _ _ ih1 ih2 => rw [ih2]; simp only [jmp]; rw [ih1]; simp [jc, runP_halted]

/-- `cs` is placed at address `b` of `P`. -/
def At (P : Program) (b : ℕ) (cs : List Instr) : Prop :=
  ∀ k < cs.length, P[b + k]? = cs[k]?

theorem At.left {P : Program} {b : ℕ} {c d : List Instr} (h : At P b (c ++ d)) : At P b c := by
  intro k hk
  rw [h k (by simp; omega)]
  simp [List.getElem?_append_left hk]

theorem At.right {P : Program} {b : ℕ} {c d : List Instr} (h : At P b (c ++ d)) :
    At P (b + c.length) d := by
  intro k hk
  rw [add_assoc, h (c.length + k) (by simp; omega)]
  rw [List.getElem?_append_right (by omega)]
  simp

theorem At.base_eq {P : Program} {b b' : ℕ} {cs : List Instr} (h : At P b cs) (e : b = b') :
    At P b' cs := e ▸ h

theorem runP_iter (P : Program) (inp : List Bool) (ω : ℕ → Bool) (c : List Instr) (b : ℕ)
    (hP : At P b c) (hc : ∀ i ∈ c, Plain i) (a : State) (ha : a.halted = false) :
    (step P inp ω)^[c.length] { a with pc := b } = { runP inp ω c a with pc := b + c.length } := by
  induction c generalizing a b with
  | nil => simp [runP]
  | cons i is ih =>
    have hP0 : P[b]? = some i := by simpa using hP 0 (by simp)
    have hi : Plain i := hc i (by simp)
    rw [List.length_cons, Function.iterate_succ_apply]
    have e1 : step P inp ω { a with pc := b } = { eff inp ω i a with pc := b + 1 } := by
      rw [step_plain P inp ω { a with pc := b } i hP0 hi ha]
      cases i <;> simp [eff]
    rw [e1]
    have hP' : At P (b + 1) is := by
      intro k hk
      have := hP (k + 1) (by simp; omega)
      rw [show b + (k + 1) = b + 1 + k by omega] at this
      simpa using this
    have := ih (b + 1) hP' (fun j hj => hc j (by simp [hj])) (eff inp ω i a)
      (by rw [eff_halted]; exact ha)
    rw [this]
    simp only [runP]
    congr 1
    omega

theorem step_jle (P : Program) (inp : List Bool) (ω : ℕ → Bool) (s : State) (r t : ℕ)
    (hP : P[s.pc]? = some (.jle r t)) (hs : s.halted = false) :
    step P inp ω s = { s with pc := if s.regs r ≤ 0 then t else s.pc + 1, cost := s.cost + 1 + ratSize (s.regs r) } := by
  simp [step, hP, hs]

theorem jump_iter (P : Program) (inp : List Bool) (ω : ℕ → Bool) (b t : ℕ)
    (hP : At P b [.const JR 0, .jle JR t]) (a : State) (ha : a.halted = false) :
    (step P inp ω)^[2] { a with pc := b } = { jmp a with pc := t } := by
  have h0 : P[b]? = some (.const JR 0) := by simpa using hP 0 (by simp)
  have h1 : P[b + 1]? = some (.jle JR t) := by simpa using hP 1 (by simp)
  rw [show 2 = 1 + 1 from rfl, Function.iterate_succ_apply, Function.iterate_one]
  rw [step_plain P inp ω { a with pc := b } _ h0 trivial ha]
  rw [step_jle P inp ω _ JR t (by simpa [eff] using h1) (by simpa [eff] using ha)]
  simp [eff, jmp, Finsupp.update_apply, ratSize]

theorem sim {inp : List Bool} {ω : ℕ → Bool} {s : St} {a b : State}
    (h : Exec inp ω s a b) :
    ∀ (P : Program) (base : ℕ), At P base (s.comp base) → a.halted = false →
      ∃ n, (step P inp ω)^[n] { a with pc := base } = { b with pc := base + s.len } := by
  induction h with
  | code cs a hc =>
    intro P base hP ha
    exact ⟨cs.length, runP_iter P inp ω cs base hP hc a ha⟩
  | @seq s t a b c hs ht ih1 ih2 =>
    intro P base hP ha
    simp only [St.comp] at hP
    obtain ⟨n1, h1⟩ := ih1 P base hP.left ha
    have hP2 := hP.right
    rw [St.comp_length] at hP2
    obtain ⟨n2, h2⟩ := ih2 P (base + s.len) hP2 (by rw [hs.halted]; exact ha)
    refine ⟨n2 + n1, ?_⟩
    rw [Function.iterate_add_apply, h1, h2]
    simp only [St.len]
    congr 1
    omega
  | @ifle_le c r s t a b hc hr hs ih =>
    intro P base hP ha
    simp only [St.comp] at hP
    have hPc : At P base c := hP.left.left.left.left
    have hPj : At P (base + c.length) [.jle r (base + c.length + 1 + t.len + 2)] := by
      have := hP.left.left.left.right; exact this
    have hPs : At P (base + c.length + 1 + t.len + 2) (s.comp (base + c.length + 1 + t.len + 2)) :=
      hP.right.base_eq (by simp [St.comp_length]; omega)
    have e1 := runP_iter P inp ω c base hPc hc a ha
    set a1 := runP inp ω c a with ha1
    have ha1h : a1.halted = false := by rw [ha1, runP_halted]; exact ha
    have hj : P[base + c.length]? = some (.jle r (base + c.length + 1 + t.len + 2)) := by
      simpa using hPj 0 (by simp)
    have e2 : step P inp ω { a1 with pc := base + c.length } =
        { jc r a1 with pc := base + c.length + 1 + t.len + 2 } := by
      rw [step_jle P inp ω { a1 with pc := base + c.length } r _ hj ha1h]
      simp [jc, hr]
    obtain ⟨n3, h3⟩ := ih P (base + c.length + 1 + t.len + 2) hPs (by simp [jc]; exact ha1h)
    refine ⟨n3 + 1 + c.length, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, e1, Function.iterate_one, e2, h3]
    simp only [St.len]
    congr 1
    omega
  | @ifle_gt c r s t a b hc hr ht ih =>
    intro P base hP ha
    simp only [St.comp] at hP
    have hPc : At P base c := hP.left.left.left.left
    have hPj : At P (base + c.length) [.jle r (base + c.length + 1 + t.len + 2)] :=
      hP.left.left.left.right
    have hPt : At P (base + c.length + 1) (t.comp (base + c.length + 1)) :=
      hP.left.left.right.base_eq (by simp; omega)
    have hPk : At P (base + c.length + 1 + t.len)
        [.const JR 0, .jle JR (base + c.length + 1 + t.len + 2 + s.len)] :=
      hP.left.right.base_eq (by simp [St.comp_length]; omega)
    have e1 := runP_iter P inp ω c base hPc hc a ha
    set a1 := runP inp ω c a with ha1
    have ha1h : a1.halted = false := by rw [ha1, runP_halted]; exact ha
    have hj : P[base + c.length]? = some (.jle r (base + c.length + 1 + t.len + 2)) := by
      simpa using hPj 0 (by simp)
    have e2 : step P inp ω { a1 with pc := base + c.length } =
        { jc r a1 with pc := base + c.length + 1 } := by
      rw [step_jle P inp ω { a1 with pc := base + c.length } r _ hj ha1h]
      simp [jc, not_le.mpr hr]
    obtain ⟨n3, h3⟩ := ih P (base + c.length + 1) hPt (by simp [jc]; exact ha1h)
    have hbh : b.halted = false := by rw [ht.halted]; simp [jc]; exact ha1h
    have e4 := jump_iter P inp ω (base + c.length + 1 + t.len)
      (base + c.length + 1 + t.len + 2 + s.len) hPk b hbh
    refine ⟨2 + n3 + 1 + c.length, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply, e1,
      Function.iterate_one, e2, h3, e4]
    simp only [St.len]
    congr 1
    omega
  | @wh_done c r s a hc hr =>
    intro P base hP ha
    simp only [St.comp] at hP
    have hPc : At P base c := hP.left.left.left
    have hPj : At P (base + c.length) [.jle r (base + c.length + 1 + s.len + 2)] :=
      hP.left.left.right
    have e1 := runP_iter P inp ω c base hPc hc a ha
    set a1 := runP inp ω c a with ha1
    have ha1h : a1.halted = false := by rw [ha1, runP_halted]; exact ha
    have hj : P[base + c.length]? = some (.jle r (base + c.length + 1 + s.len + 2)) := by
      simpa using hPj 0 (by simp)
    have e2 : step P inp ω { a1 with pc := base + c.length } =
        { jc r a1 with pc := base + c.length + 1 + s.len + 2 } := by
      rw [step_jle P inp ω { a1 with pc := base + c.length } r _ hj ha1h]
      simp [jc, hr]
    refine ⟨1 + c.length, ?_⟩
    rw [Function.iterate_add_apply, e1, Function.iterate_one, e2]
    simp only [St.len]
    congr 1
    omega
  | @wh_step c r s a b d hc hr hs hw ih1 ih2 =>
    intro P base hP ha
    have hP0 := hP
    simp only [St.comp] at hP
    have hPc : At P base c := hP.left.left.left
    have hPj : At P (base + c.length) [.jle r (base + c.length + 1 + s.len + 2)] :=
      hP.left.left.right
    have hPs : At P (base + c.length + 1) (s.comp (base + c.length + 1)) :=
      hP.left.right.base_eq (by simp; omega)
    have hPk : At P (base + c.length + 1 + s.len) [.const JR 0, .jle JR base] :=
      hP.right.base_eq (by simp [St.comp_length]; omega)
    have e1 := runP_iter P inp ω c base hPc hc a ha
    set a1 := runP inp ω c a with ha1
    have ha1h : a1.halted = false := by rw [ha1, runP_halted]; exact ha
    have hj : P[base + c.length]? = some (.jle r (base + c.length + 1 + s.len + 2)) := by
      simpa using hPj 0 (by simp)
    have e2 : step P inp ω { a1 with pc := base + c.length } =
        { jc r a1 with pc := base + c.length + 1 } := by
      rw [step_jle P inp ω { a1 with pc := base + c.length } r _ hj ha1h]
      simp [jc, not_le.mpr hr]
    obtain ⟨n3, h3⟩ := ih1 P (base + c.length + 1) hPs (by simp [jc]; exact ha1h)
    have hbh : b.halted = false := by rw [hs.halted]; simp [jc]; exact ha1h
    have e4 := jump_iter P inp ω (base + c.length + 1 + s.len) base hPk b hbh
    obtain ⟨n5, h5⟩ := ih2 P base hP0 (by simp [jmp]; exact hbh)
    refine ⟨n5 + 2 + n3 + 1 + c.length, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
      Function.iterate_add_apply, e1, Function.iterate_one, e2, h3]
    rw [show base + c.length + 1 + s.len = base + c.length + 1 + s.len from rfl] at e4
    rw [e4]
    exact h5

/-- The full program: compiled code followed by `halt`. -/
def prog (s : St) : Program := s.comp 0 ++ [.halt]

theorem run_prog {inp : List Bool} {ω : ℕ → Bool} {s : St} {b : State}
    (h : Exec inp ω s initState b) :
    ∃ n, run (prog s) inp ω n = { b with pc := s.len + 1, halted := true, cost := b.cost + 1 } := by
  have hAt : At (prog s) 0 (s.comp 0) := by
    intro k hk
    simp only [prog, zero_add]
    rw [List.getElem?_append_left hk]
  obtain ⟨n, hn⟩ := sim h (prog s) 0 hAt rfl
  refine ⟨n + 1, ?_⟩
  have hb : b.halted = false := by rw [h.halted]; rfl
  unfold run
  rw [Function.iterate_succ_apply', show initState = { initState with pc := 0 } from rfl, hn]
  have hP : (prog s)[s.len]? = some .halt := by
    simp [prog, ← St.comp_length s 0]
  simp [step, hb, hP]

theorem finalState_eq {P : Program} {inp : List Bool} {ω : ℕ → Bool} {n : ℕ}
    (h : (run P inp ω n).halted = true) : finalState P inp ω = run P inp ω n := by
  classical
  have hex : ∃ k, (run P inp ω k).halted = true := ⟨n, h⟩
  unfold finalState haltStep
  rw [dif_pos hex]
  have hle : Nat.find hex ≤ n := Nat.find_min' hex h
  have hfix : ∀ k, (run P inp ω k).halted = true → ∀ t, run P inp ω (k + t) = run P inp ω k := by
    intro k hk t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← add_assoc]
      unfold run at ih hk ⊢
      rw [Function.iterate_succ_apply', ih]
      simp [step, hk]
  have := hfix _ (Nat.find_spec hex) (n - Nat.find hex)
  rw [show Nat.find hex + (n - Nat.find hex) = n by omega] at this
  exact this.symm

/-- Main interface: a big-step execution of `s` from the initial state gives a halting run of
`prog s` with the same output and cost `+1`. -/
theorem prog_spec {inp : List Bool} {ω : ℕ → Bool} {s : St} {b : State}
    (h : Exec inp ω s initState b) :
    Halts (prog s) inp ω ∧ output (prog s) inp ω = b.out ∧ bitCost (prog s) inp ω = b.cost + 1 := by
  obtain ⟨n, hn⟩ := run_prog h
  have hh : (run (prog s) inp ω n).halted = true := by rw [hn]
  refine ⟨⟨n, hh⟩, ?_, ?_⟩
  · unfold output; rw [finalState_eq hh, hn]
  · unfold bitCost; rw [finalState_eq hh, hn]

end RamKit

end

-- ===== Solutions.Work.RamExpr =====
section
/-!
# Expressions for the structured RAM layer

Expressions over registers and memory, compiled to straight-line code that writes the value into
a destination register using temporaries at addresses `≥ t`. User registers are `< 1000`
(`1000` is the jump register `JR`, temporaries start at `TB = 1001`).
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-- Expressions. -/
inductive Ex where
  | r (k : ℕ)
  | c (q : ℚ)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  | div (a b : Ex)
  | fl (a : Ex)
  | gcd (a b : Ex)
  | ld (a : Ex)

/-- Value of an expression in a state. -/
noncomputable def Ex.ev : Ex → State → ℚ
  | .r k, s => s.regs k
  | .c q, _ => q
  | .add a b, s => a.ev s + b.ev s
  | .sub a b, s => a.ev s - b.ev s
  | .mul a b, s => a.ev s * b.ev s
  | .div a b, s => a.ev s / b.ev s
  | .fl a, s => (⌊a.ev s⌋ : ℚ)
  | .gcd a b, s => ((Int.gcd ⌊a.ev s⌋ ⌊b.ev s⌋ : ℕ) : ℚ)
  | .ld a, s => s.mem ⌊a.ev s⌋

/-- Temporary registers used. -/
def Ex.nodes : Ex → ℕ
  | .r _ => 1
  | .c _ => 1
  | .add a b => a.nodes + 1 + b.nodes + 1
  | .sub a b => a.nodes + 1 + b.nodes + 1
  | .mul a b => a.nodes + 1 + b.nodes + 1
  | .div a b => a.nodes + 1 + b.nodes + 1
  | .fl a => a.nodes + 1
  | .gcd a b => a.nodes + 1 + b.nodes + 1
  | .ld a => a.nodes + 1

/-- Is a register expression. -/
def Ex.isR : Ex → Bool
  | .r _ => true
  | _ => false

/-- The register holding the operand value: the register itself, or the temporary `t`. -/
def Ex.reg : Ex → ℕ → ℕ
  | .r k, _ => k
  | _, t => t

/-- Operand code: nothing for a register, otherwise the given code. -/
def Ex.opc (e : Ex) (code : List Instr) : List Instr := if e.isR then [] else code

/-- Code writing the value of `e` into `d`, temporaries from `t`. -/
def Ex.to : Ex → ℕ → ℕ → List Instr
  | .r k, d, t => [.const t 0, .add d k t]
  | .c q, d, _ => [.const d q]
  | .add a b, d, t => a.opc (a.to t (t + 1)) ++ b.opc (b.to (t + a.nodes + 1) (t + a.nodes + 2)) ++ [.add d (a.reg t) (b.reg (t + a.nodes + 1))]
  | .sub a b, d, t => a.opc (a.to t (t + 1)) ++ b.opc (b.to (t + a.nodes + 1) (t + a.nodes + 2)) ++ [.sub d (a.reg t) (b.reg (t + a.nodes + 1))]
  | .mul a b, d, t => a.opc (a.to t (t + 1)) ++ b.opc (b.to (t + a.nodes + 1) (t + a.nodes + 2)) ++ [.mul d (a.reg t) (b.reg (t + a.nodes + 1))]
  | .div a b, d, t => a.opc (a.to t (t + 1)) ++ b.opc (b.to (t + a.nodes + 1) (t + a.nodes + 2)) ++ [.div d (a.reg t) (b.reg (t + a.nodes + 1))]
  | .fl a, d, t => a.opc (a.to t (t + 1)) ++ [.floor d (a.reg t)]
  | .gcd a b, d, t => a.opc (a.to t (t + 1)) ++ b.opc (b.to (t + a.nodes + 1) (t + a.nodes + 2)) ++ [.gcd d (a.reg t) (b.reg (t + a.nodes + 1))]
  | .ld a, d, t => a.opc (a.to t (t + 1)) ++ [.load d (a.reg t)]

/-- Code making the operand value available in `e.reg t` (nothing for a register). -/
def Ex.op (e : Ex) (t : ℕ) : List Instr := e.opc (e.to t (t + 1))

/-- All registers read by `e` are `< t`. -/
def Ex.wf : Ex → ℕ → Prop
  | .r k, t => k < t
  | .c _, _ => True
  | .add a b, t => a.wf t ∧ b.wf t
  | .sub a b, t => a.wf t ∧ b.wf t
  | .mul a b, t => a.wf t ∧ b.wf t
  | .div a b, t => a.wf t ∧ b.wf t
  | .fl a, t => a.wf t
  | .gcd a b, t => a.wf t ∧ b.wf t
  | .ld a, t => a.wf t

theorem Ex.wf_mono {e : Ex} {t t' : ℕ} (h : e.wf t) (ht : t ≤ t') : e.wf t' := by
  induction e <;> simp_all [Ex.wf] <;> omega

/-- Cost of making an operand available. -/
noncomputable def Ex.opCost (e : Ex) (s : State) (cost : ℕ) : ℕ :=
  if e.isR then 0 else cost

/-- Exact cost of `e.to d t`. -/
noncomputable def Ex.cost : Ex → State → ℕ
  | .r k, s => 6 + ratSize (s.regs k)
  | .c q, _ => 1 + ratSize q
  | .add a b, s => a.opCost s (a.cost s) + b.opCost s (b.cost s) + 1 + ratSize (a.ev s) + ratSize (b.ev s)
  | .sub a b, s => a.opCost s (a.cost s) + b.opCost s (b.cost s) + 1 + ratSize (a.ev s) + ratSize (b.ev s)
  | .mul a b, s => a.opCost s (a.cost s) + b.opCost s (b.cost s) + 1 + ratSize (a.ev s) + ratSize (b.ev s)
  | .div a b, s => a.opCost s (a.cost s) + b.opCost s (b.cost s) + 1 + ratSize (a.ev s) + ratSize (b.ev s)
  | .fl a, s => a.opCost s (a.cost s) + 1 + ratSize (a.ev s)
  | .gcd a b, s => a.opCost s (a.cost s) + b.opCost s (b.cost s) + 1 + ratSize (a.ev s) + ratSize (b.ev s)
  | .ld a, s => a.opCost s (a.cost s) + 1 + ratSize (a.ev s) + ratSize (s.mem ⌊a.ev s⌋)

/-- Two states agree on registers below `t` and on everything except registers and cost. -/
structure Same (t : ℕ) (s s' : State) : Prop where
  regs : ∀ k < t, s'.regs k = s.regs k
  mem : s'.mem = s.mem
  inPos : s'.inPos = s.inPos
  out : s'.out = s.out
  coins : s'.coins = s.coins
  halted : s'.halted = s.halted
  pc : s'.pc = s.pc

theorem Ex.ev_same {e : Ex} {t : ℕ} {s s' : State} (he : e.wf t) (h : Same t s s') :
    e.ev s' = e.ev s := by
  induction e with
  | r k => exact h.regs k he
  | c q => rfl
  | add a b iha ihb => simp only [Ex.ev]; rw [iha he.1, ihb he.2]
  | sub a b iha ihb => simp only [Ex.ev]; rw [iha he.1, ihb he.2]
  | mul a b iha ihb => simp only [Ex.ev]; rw [iha he.1, ihb he.2]
  | div a b iha ihb => simp only [Ex.ev]; rw [iha he.1, ihb he.2]
  | fl a iha => simp only [Ex.ev]; rw [iha he]
  | gcd a b iha ihb => simp only [Ex.ev]; rw [iha he.1, ihb he.2]
  | ld a iha => simp only [Ex.ev]; rw [iha he, h.mem]

theorem Ex.cost_same {e : Ex} {t : ℕ} {s s' : State} (he : e.wf t) (h : Same t s s') :
    e.cost s' = e.cost s := by
  induction e with
  | r k => simp only [Ex.cost]; rw [h.regs k he]
  | c q => rfl
  | add a b iha ihb =>
    simp only [Ex.cost, Ex.opCost]; rw [iha he.1, ihb he.2, Ex.ev_same he.1 h, Ex.ev_same he.2 h]
  | sub a b iha ihb =>
    simp only [Ex.cost, Ex.opCost]; rw [iha he.1, ihb he.2, Ex.ev_same he.1 h, Ex.ev_same he.2 h]
  | mul a b iha ihb =>
    simp only [Ex.cost, Ex.opCost]; rw [iha he.1, ihb he.2, Ex.ev_same he.1 h, Ex.ev_same he.2 h]
  | div a b iha ihb =>
    simp only [Ex.cost, Ex.opCost]; rw [iha he.1, ihb he.2, Ex.ev_same he.1 h, Ex.ev_same he.2 h]
  | fl a iha => simp only [Ex.cost, Ex.opCost]; rw [iha he, Ex.ev_same (e := a) he h]
  | gcd a b iha ihb =>
    simp only [Ex.cost, Ex.opCost]; rw [iha he.1, ihb he.2, Ex.ev_same he.1 h, Ex.ev_same he.2 h]
  | ld a iha => simp only [Ex.cost, Ex.opCost]; rw [iha he, Ex.ev_same (e := a) he h, h.mem]

theorem Same.refl (t : ℕ) (s : State) : Same t s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Same.trans {t : ℕ} {a b c : State} (h1 : Same t a b) (h2 : Same t b c) : Same t a c :=
  ⟨fun k hk => (h2.regs k hk).trans (h1.regs k hk), h2.mem.trans h1.mem, h2.inPos.trans h1.inPos,
    h2.out.trans h1.out, h2.coins.trans h1.coins, h2.halted.trans h1.halted, h2.pc.trans h1.pc⟩

theorem Same.mono {t t' : ℕ} {a b : State} (h : Same t a b) (ht : t' ≤ t) : Same t' a b :=
  ⟨fun k hk => h.regs k (by omega), h.mem, h.inPos, h.out, h.coins, h.halted, h.pc⟩

theorem all_plain_append {c d : List Instr} (hc : ∀ i ∈ c, Plain i) (hd : ∀ i ∈ d, Plain i) :
    ∀ i ∈ c ++ d, Plain i := by
  intro i hi; rcases List.mem_append.mp hi with h | h; exact hc i h; exact hd i h

/-- Specification of the "to" code of `e`. -/
def ToSpec (inp : List Bool) (ω : ℕ → Bool) (e : Ex) : Prop :=
  ∀ (d t : ℕ) (s : State), e.wf t → d < t →
      (∀ i ∈ e.to d t, Plain i) ∧
      (runP inp ω (e.to d t) s).regs d = e.ev s ∧
      Same d s (runP inp ω (e.to d t) s) ∧
      (∀ k, d < k → k < t → (runP inp ω (e.to d t) s).regs k = s.regs k) ∧
      (runP inp ω (e.to d t) s).cost = s.cost + e.cost s

/-- Specification of the operand code of `e`. -/
def OpSpec (inp : List Bool) (ω : ℕ → Bool) (e : Ex) : Prop :=
  ∀ (t : ℕ) (s : State), e.wf t →
      (∀ i ∈ e.op t, Plain i) ∧
      (runP inp ω (e.op t) s).regs (e.reg t) = e.ev s ∧
      Same t s (runP inp ω (e.op t) s) ∧
      (runP inp ω (e.op t) s).cost = s.cost + e.opCost s (e.cost s)

theorem Ex.reg_le (e : Ex) (t : ℕ) (he : e.wf t) : e.reg t ≤ t := by
  cases e <;> simp_all [Ex.reg, Ex.wf] <;> omega

theorem opSpec_of_toSpec {inp : List Bool} {ω : ℕ → Bool} {e : Ex} (hR : e.isR = false)
    (hreg : ∀ t, e.reg t = t) (h : ToSpec inp ω e) :
    OpSpec inp ω e := by
  intro t s he
  obtain ⟨h1, h2, h3, _, h5⟩ := h t (t + 1) s (Ex.wf_mono he (by omega)) (by omega)
  have hop : e.op t = e.to t (t + 1) := by simp [Ex.op, Ex.opc, hR]
  rw [hop, hreg]
  exact ⟨h1, h2, h3, by rw [h5]; simp [Ex.opCost, hR]⟩

/-- Binary operation case. -/
theorem bin_case {inp : List Bool} {ω : ℕ → Bool} (a b : Ex) (mk : ℕ → ℕ → ℕ → Instr)
    (g : ℚ → ℚ → ℚ) (hpl : ∀ d x y, Plain (mk d x y))
    (heff : ∀ d x y (s : State), eff inp ω (mk d x y) s =
      { s with regs := s.regs.update d (g (s.regs x) (s.regs y)), cost := s.cost + 1 + ratSize (s.regs x) + ratSize (s.regs y) })
    (ha : OpSpec inp ω a) (hb : OpSpec inp ω b)
    (d t : ℕ) (s : State) (hwa : a.wf t) (hwb : b.wf t) (hd : d < t) :
    let code := a.op t ++ b.op (t + a.nodes + 1) ++ [mk d (a.reg t) (b.reg (t + a.nodes + 1))]
    (∀ i ∈ code, Plain i) ∧
      (runP inp ω code s).regs d = g (a.ev s) (b.ev s) ∧
      Same d s (runP inp ω code s) ∧
      (∀ k, d < k → k < t → (runP inp ω code s).regs k = s.regs k) ∧
      (runP inp ω code s).cost = s.cost + (a.opCost s (a.cost s) + b.opCost s (b.cost s) + 1 +
        ratSize (a.ev s) + ratSize (b.ev s)) := by
  intro code
  set t2 := t + a.nodes + 1 with ht2
  obtain ⟨pa, va, sa, ca⟩ := ha t s hwa
  set s1 := runP inp ω (a.op t) s with hs1
  have hwb2 : b.wf t2 := Ex.wf_mono hwb (by omega)
  obtain ⟨pb, vb, sb, cb⟩ := hb t2 s1 hwb2
  set s2 := runP inp ω (b.op t2) s1 with hs2
  have hra : a.reg t ≤ t := Ex.reg_le a t hwa
  have v1 : s2.regs (a.reg t) = a.ev s := by rw [sb.regs _ (by omega)]; exact va
  have evb : b.ev s1 = b.ev s := Ex.ev_same hwb sa
  have cstb : b.cost s1 = b.cost s := Ex.cost_same hwb sa
  have s12 : Same t s s2 := sa.trans (sb.mono (by omega))
  have hrun : runP inp ω code s = eff inp ω (mk d (a.reg t) (b.reg t2)) s2 := by
    simp only [code, runP_append, runP]; rfl
  rw [hrun, heff]
  refine ⟨all_plain_append (all_plain_append pa pb) (by simp [hpl]), ?_, ?_, ?_, ?_⟩
  · simp [Finsupp.update_apply, v1, vb, evb]
  · exact ⟨fun k hk => by simp [Finsupp.update_apply, show k ≠ d by omega]; exact s12.regs k (by omega),
      s12.mem, s12.inPos, s12.out, s12.coins, s12.halted, s12.pc⟩
  · intro k hk1 hk2
    simp [Finsupp.update_apply, show k ≠ d by omega]
    exact s12.regs k hk2
  · show s2.cost + 1 + ratSize (s2.regs (a.reg t)) + ratSize (s2.regs (b.reg t2)) = _
    rw [v1, vb, evb, cb, ca, cstb]
    simp only [Ex.opCost]
    omega

/-- Unary operation case. -/
theorem un_case {inp : List Bool} {ω : ℕ → Bool} (a : Ex) (mk : ℕ → ℕ → Instr)
    (g : State → ℚ → ℚ) (extra : State → ℚ → ℕ) (hpl : ∀ d x, Plain (mk d x))
    (heff : ∀ d x (s : State), eff inp ω (mk d x) s =
      { s with regs := s.regs.update d (g s (s.regs x)), cost := s.cost + 1 + ratSize (s.regs x) + extra s (s.regs x) })
    (ha : OpSpec inp ω a) (d t : ℕ) (s : State) (hwa : a.wf t) (hd : d < t)
    (hg : ∀ s', Same t s s' → g s' = g s) (hx : ∀ s', Same t s s' → extra s' = extra s) :
    let code := a.op t ++ [mk d (a.reg t)]
    (∀ i ∈ code, Plain i) ∧
      (runP inp ω code s).regs d = g s (a.ev s) ∧
      Same d s (runP inp ω code s) ∧
      (∀ k, d < k → k < t → (runP inp ω code s).regs k = s.regs k) ∧
      (runP inp ω code s).cost = s.cost + (a.opCost s (a.cost s) + 1 + ratSize (a.ev s) +
        extra s (a.ev s)) := by
  intro code
  obtain ⟨pa, va, sa, ca⟩ := ha t s hwa
  set s1 := runP inp ω (a.op t) s with hs1
  have hrun : runP inp ω code s = eff inp ω (mk d (a.reg t)) s1 := by
    simp only [code, runP_append, runP]; rfl
  rw [hrun, heff, va, hg s1 sa, hx s1 sa]
  refine ⟨all_plain_append pa (by simp [hpl]), ?_, ?_, ?_, ?_⟩
  · simp [Finsupp.update_apply]
  · exact ⟨fun k hk => by simp [Finsupp.update_apply, show k ≠ d by omega]; exact sa.regs k (by omega),
      sa.mem, sa.inPos, sa.out, sa.coins, sa.halted, sa.pc⟩
  · intro k hk1 hk2
    simp [Finsupp.update_apply, show k ≠ d by omega]
    exact sa.regs k hk2
  · rw [ca]; dsimp only; omega

theorem Ex.spec (inp : List Bool) (ω : ℕ → Bool) (e : Ex) :
    ToSpec inp ω e ∧ OpSpec inp ω e := by
  induction e with
  | r k =>
    refine ⟨?_, ?_⟩
    · intro d t s he hd
      simp only [Ex.wf] at he
      refine ⟨by simp [Ex.to, Plain], ?_, ?_, ?_, ?_⟩
      · simp [Ex.to, runP, eff, Finsupp.update_apply, Ex.ev, show k ≠ t by omega]
      · exact ⟨fun j hj => by simp [Ex.to, runP, eff, Finsupp.update_apply,
          show j ≠ d by omega, show j ≠ t by omega], rfl, rfl, rfl, rfl, rfl, by simp [Ex.to, runP, eff]⟩
      · intro j hj1 hj2
        simp [Ex.to, runP, eff, Finsupp.update_apply, show j ≠ d by omega, show j ≠ t by omega]
      · simp [Ex.to, runP, eff, Finsupp.update_apply, Ex.cost, ratSize, show k ≠ t by omega]
        omega
    · intro t s he
      exact ⟨by simp [Ex.op, Ex.opc, Ex.isR], by simp [Ex.op, Ex.opc, Ex.isR, runP, Ex.reg, Ex.ev],
        by simp [Ex.op, Ex.opc, Ex.isR, runP]; exact Same.refl _ _,
        by simp [Ex.op, Ex.opc, runP, Ex.opCost, Ex.isR]⟩
  | c q =>
    have hto : ToSpec inp ω (.c q) := by
      intro d t s he hd
      refine ⟨by simp [Ex.to, Plain], ?_, ?_, ?_, ?_⟩
      · simp [Ex.to, runP, eff, Finsupp.update_apply, Ex.ev]
      · exact ⟨fun j hj => by simp [Ex.to, runP, eff, Finsupp.update_apply, show j ≠ d by omega],
          rfl, rfl, rfl, rfl, rfl, by simp [Ex.to, runP, eff]⟩
      · intro j hj1 hj2
        simp [Ex.to, runP, eff, Finsupp.update_apply, show j ≠ d by omega]
      · simp [Ex.to, runP, eff, Ex.cost]; omega
    exact ⟨hto, opSpec_of_toSpec rfl (fun _ => rfl) hto⟩
  | add a b iha ihb =>
    have hto : ToSpec inp ω (.add a b) := by
      intro d t s he hd
      have := bin_case (inp := inp) (ω := ω) a b Instr.add (· + ·) (fun _ _ _ => trivial) (fun _ _ _ _ => rfl)
        iha.2 ihb.2 d t s he.1 he.2 hd
      exact this
    exact ⟨hto, opSpec_of_toSpec rfl (fun _ => rfl) hto⟩
  | sub a b iha ihb =>
    have hto : ToSpec inp ω (.sub a b) := by
      intro d t s he hd
      have := bin_case (inp := inp) (ω := ω) a b Instr.sub (· - ·) (fun _ _ _ => trivial) (fun _ _ _ _ => rfl)
        iha.2 ihb.2 d t s he.1 he.2 hd
      exact this
    exact ⟨hto, opSpec_of_toSpec rfl (fun _ => rfl) hto⟩
  | mul a b iha ihb =>
    have hto : ToSpec inp ω (.mul a b) := by
      intro d t s he hd
      have := bin_case (inp := inp) (ω := ω) a b Instr.mul (· * ·) (fun _ _ _ => trivial) (fun _ _ _ _ => rfl)
        iha.2 ihb.2 d t s he.1 he.2 hd
      exact this
    exact ⟨hto, opSpec_of_toSpec rfl (fun _ => rfl) hto⟩
  | div a b iha ihb =>
    have hto : ToSpec inp ω (.div a b) := by
      intro d t s he hd
      have := bin_case (inp := inp) (ω := ω) a b Instr.div (· / ·) (fun _ _ _ => trivial) (fun _ _ _ _ => rfl)
        iha.2 ihb.2 d t s he.1 he.2 hd
      exact this
    exact ⟨hto, opSpec_of_toSpec rfl (fun _ => rfl) hto⟩
  | gcd a b iha ihb =>
    have hto : ToSpec inp ω (.gcd a b) := by
      intro d t s he hd
      have := bin_case (inp := inp) (ω := ω) a b Instr.gcd (fun x y => ((Int.gcd ⌊x⌋ ⌊y⌋ : ℕ) : ℚ)) (fun _ _ _ => trivial)
        (fun _ _ _ _ => rfl) iha.2 ihb.2 d t s he.1 he.2 hd
      exact this
    exact ⟨hto, opSpec_of_toSpec rfl (fun _ => rfl) hto⟩
  | fl a iha =>
    have hto : ToSpec inp ω (.fl a) := by
      intro d t s he hd
      have := un_case (inp := inp) (ω := ω) a Instr.floor (fun _ x => (⌊x⌋ : ℚ)) (fun _ _ => 0) (fun _ _ => trivial)
        (fun _ _ _ => by simp [eff]) iha.2 d t s he hd (fun _ _ => rfl) (fun _ _ => rfl)
      exact this
    exact ⟨hto, opSpec_of_toSpec rfl (fun _ => rfl) hto⟩
  | ld a iha =>
    have hto : ToSpec inp ω (.ld a) := by
      intro d t s he hd
      have := un_case (inp := inp) (ω := ω) a Instr.load (fun s x => s.mem ⌊x⌋) (fun s x => ratSize (s.mem ⌊x⌋))
        (fun _ _ => trivial) (fun _ _ _ => rfl) iha.2 d t s he hd
        (fun s' h => by rw [h.mem]) (fun s' h => by rw [h.mem])
      exact this
    exact ⟨hto, opSpec_of_toSpec rfl (fun _ => rfl) hto⟩

end RamKit

end

-- ===== Solutions.Work.RamHL =====
section
/-!
# High-level statements and Hoare-style rules

User registers are `< 1000`; `TB = 1001` is the base of the expression temporaries.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-- Base of the temporaries. -/
def TB : ℕ := 1001

/-- `r[d] := e`. -/
def sSet (d : ℕ) (e : Ex) : St := .code (e.to d TB)

/-- `M[⌊a⌋] := v`. -/
def sStore (a v : Ex) : St :=
  .code (a.op TB ++ v.op (TB + a.nodes + 1) ++ [.store (a.reg TB) (v.reg (TB + a.nodes + 1))])

/-- `r[d] :=` next coin. -/
def sCoin (d : ℕ) : St := .code [.coin d]

/-- `r[d] :=` next input bit. -/
def sIn (d : ℕ) : St := .code [.inBit d]

/-- Output the bit `e ≠ 0`. -/
def sOut (e : Ex) : St := .code (e.op TB ++ [.outBit (e.reg TB)])

/-- `if e ≤ 0 then s else t`. -/
def sIf (e : Ex) (s t : St) : St := .ifle (e.op TB) (e.reg TB) s t

/-- `while 0 < e do s`. -/
def sWhile (e : Ex) (s : St) : St := .wh (e.op TB) (e.reg TB) s

/-- Total-correctness triple. -/
def HT (inp : List Bool) (ω : ℕ → Bool) (P : State → Prop) (c : St) (Q : State → Prop) : Prop :=
  ∀ s, P s → s.halted = false → ∃ s', Exec inp ω c s s' ∧ Q s'

theorem HT.seq {inp : List Bool} {ω : ℕ → Bool} {P Q R : State → Prop} {a b : St}
    (h1 : HT inp ω P a Q) (h2 : HT inp ω Q b R) : HT inp ω P (.seq a b) R := by
  intro s hs hh
  obtain ⟨s1, e1, q1⟩ := h1 s hs hh
  obtain ⟨s2, e2, q2⟩ := h2 s1 q1 (by rw [e1.halted]; exact hh)
  exact ⟨s2, .seq e1 e2, q2⟩

theorem HT.conseq {inp : List Bool} {ω : ℕ → Bool} {P P' Q Q' : State → Prop} {a : St}
    (h : HT inp ω P a Q) (hp : ∀ s, P' s → P s) (hq : ∀ s, Q s → Q' s) : HT inp ω P' a Q' := by
  intro s hs hh
  obtain ⟨s1, e1, q1⟩ := h s (hp s hs) hh
  exact ⟨s1, e1, hq s1 q1⟩

theorem HT.pre {inp : List Bool} {ω : ℕ → Bool} {P P' Q : State → Prop} {a : St}
    (h : HT inp ω P a Q) (hp : ∀ s, P' s → P s) : HT inp ω P' a Q := h.conseq hp (fun _ h => h)

/-! ## Effect of `set` -/

/-- The state after `r[d] := e`. -/
noncomputable def setS (inp : List Bool) (ω : ℕ → Bool) (d : ℕ) (e : Ex) (s : State) : State :=
  runP inp ω (e.to d TB) s

theorem setS_spec (inp : List Bool) (ω : ℕ → Bool) (d : ℕ) (e : Ex) (s : State) (he : e.wf TB)
    (hd : d < TB) :
    (∀ i ∈ e.to d TB, Plain i) ∧ (setS inp ω d e s).regs d = e.ev s ∧
      (∀ k < TB, k ≠ d → (setS inp ω d e s).regs k = s.regs k) ∧
      (setS inp ω d e s).mem = s.mem ∧ (setS inp ω d e s).inPos = s.inPos ∧
      (setS inp ω d e s).out = s.out ∧ (setS inp ω d e s).coins = s.coins ∧
      (setS inp ω d e s).halted = s.halted ∧
      (setS inp ω d e s).cost = s.cost + e.cost s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (Ex.spec inp ω e).1 d TB s he hd
  refine ⟨h1, h2, ?_, h3.mem, h3.inPos, h3.out, h3.coins, h3.halted, h5⟩
  intro k hk hkd
  rcases lt_or_gt_of_ne hkd with h | h
  · exact h3.regs k h
  · exact h4 k h hk

theorem HT.set {inp : List Bool} {ω : ℕ → Bool} {Q : State → Prop} (d : ℕ) (e : Ex)
    (he : e.wf TB) (hd : d < TB) :
    HT inp ω (fun s => Q (setS inp ω d e s)) (sSet d e) Q := by
  intro s hs _
  exact ⟨_, .code _ s (setS_spec inp ω d e s he hd).1, hs⟩

/-! ## Effects of `store`, `coin`, `in`, `out` -/

/-- The state after `M[⌊a⌋] := v`. -/
noncomputable def storeS (inp : List Bool) (ω : ℕ → Bool) (a v : Ex) (s : State) : State :=
  runP inp ω (a.op TB ++ v.op (TB + a.nodes + 1) ++ [.store (a.reg TB) (v.reg (TB + a.nodes + 1))]) s

theorem storeS_spec (inp : List Bool) (ω : ℕ → Bool) (a v : Ex) (s : State) (ha : a.wf TB)
    (hv : v.wf TB) :
    (∀ i ∈ a.op TB ++ v.op (TB + a.nodes + 1) ++ [.store (a.reg TB) (v.reg (TB + a.nodes + 1))],
        Plain i) ∧
      (∀ k < TB, (storeS inp ω a v s).regs k = s.regs k) ∧
      (storeS inp ω a v s).mem = s.mem.update ⌊a.ev s⌋ (v.ev s) ∧
      (storeS inp ω a v s).inPos = s.inPos ∧
      (storeS inp ω a v s).out = s.out ∧ (storeS inp ω a v s).coins = s.coins ∧
      (storeS inp ω a v s).halted = s.halted ∧
      (storeS inp ω a v s).cost = s.cost + (a.opCost s (a.cost s) + v.opCost s (v.cost s) + 1 +
        ratSize (a.ev s) + ratSize (v.ev s)) := by
  set t2 := TB + a.nodes + 1 with ht2
  obtain ⟨pa, va, sa, ca⟩ := (Ex.spec inp ω a).2 TB s ha
  set s1 := runP inp ω (a.op TB) s with hs1
  have hv2 : v.wf t2 := Ex.wf_mono hv (by omega)
  obtain ⟨pb, vb, sb, cb⟩ := (Ex.spec inp ω v).2 t2 s1 hv2
  set s2 := runP inp ω (v.op t2) s1 with hs2
  have hra : a.reg TB ≤ TB := Ex.reg_le a TB ha
  have v1 : s2.regs (a.reg TB) = a.ev s := by rw [sb.regs _ (by omega)]; exact va
  have evb : v.ev s1 = v.ev s := Ex.ev_same hv sa
  have cstb : v.cost s1 = v.cost s := Ex.cost_same hv sa
  have s12 : Same TB s s2 := sa.trans (sb.mono (by omega))
  have hrun : storeS inp ω a v s = eff inp ω (.store (a.reg TB) (v.reg t2)) s2 := by
    simp only [storeS, runP_append, runP]; rfl
  rw [hrun]
  refine ⟨all_plain_append (all_plain_append pa pb) (by simp [Plain]), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk; simp only [eff]; exact s12.regs k hk
  · simp only [eff]; rw [v1, vb, evb, s12.mem]
  · simp only [eff]; exact s12.inPos
  · simp only [eff]; exact s12.out
  · simp only [eff]; exact s12.coins
  · simp only [eff]; exact s12.halted
  · simp only [eff]; rw [v1, vb, evb, cb, ca, cstb]; simp only [Ex.opCost]; omega

theorem HT.store {inp : List Bool} {ω : ℕ → Bool} {Q : State → Prop} (a v : Ex)
    (ha : a.wf TB) (hv : v.wf TB) :
    HT inp ω (fun s => Q (storeS inp ω a v s)) (sStore a v) Q := by
  intro s hs _
  exact ⟨_, .code _ s (storeS_spec inp ω a v s ha hv).1, hs⟩

theorem HT.coin {inp : List Bool} {ω : ℕ → Bool} {Q : State → Prop} (d : ℕ) :
    HT inp ω (fun s => Q (eff inp ω (.coin d) s)) (sCoin d) Q := by
  intro s hs _
  exact ⟨_, .code _ s (by simp [Plain]), hs⟩

theorem HT.inBit {inp : List Bool} {ω : ℕ → Bool} {Q : State → Prop} (d : ℕ) :
    HT inp ω (fun s => Q (eff inp ω (.inBit d) s)) (sIn d) Q := by
  intro s hs _
  exact ⟨_, .code _ s (by simp [Plain]), hs⟩

/-- The state after outputting the bit `e ≠ 0`. -/
noncomputable def outS (inp : List Bool) (ω : ℕ → Bool) (e : Ex) (s : State) : State :=
  runP inp ω (e.op TB ++ [.outBit (e.reg TB)]) s

theorem outS_spec (inp : List Bool) (ω : ℕ → Bool) (e : Ex) (s : State) (he : e.wf TB) :
    (∀ i ∈ e.op TB ++ [.outBit (e.reg TB)], Plain i) ∧
      (∀ k < TB, (outS inp ω e s).regs k = s.regs k) ∧
      (outS inp ω e s).mem = s.mem ∧ (outS inp ω e s).inPos = s.inPos ∧
      (outS inp ω e s).out = s.out ++ [decide (e.ev s ≠ 0)] ∧ (outS inp ω e s).coins = s.coins ∧
      (outS inp ω e s).halted = s.halted ∧
      (outS inp ω e s).cost = s.cost + e.opCost s (e.cost s) + 1 := by
  obtain ⟨pa, va, sa, ca⟩ := (Ex.spec inp ω e).2 TB s he
  have hrun : outS inp ω e s = eff inp ω (.outBit (e.reg TB)) (runP inp ω (e.op TB) s) := by
    simp only [outS, runP_append, runP]
  rw [hrun]
  refine ⟨all_plain_append pa (by simp [Plain]), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk; simp only [eff]; exact sa.regs k hk
  · simp only [eff]; exact sa.mem
  · simp only [eff]; exact sa.inPos
  · simp only [eff]; rw [va, sa.out]
  · simp only [eff]; exact sa.coins
  · simp only [eff]; exact sa.halted
  · simp only [eff]; rw [ca]

theorem HT.out {inp : List Bool} {ω : ℕ → Bool} {Q : State → Prop} (e : Ex) (he : e.wf TB) :
    HT inp ω (fun s => Q (outS inp ω e s)) (sOut e) Q := by
  intro s hs _
  exact ⟨_, .code _ s (outS_spec inp ω e s he).1, hs⟩

/-! ## Conditions -/

/-- The state after evaluating a condition `e` and the conditional jump. -/
noncomputable def condS (inp : List Bool) (ω : ℕ → Bool) (e : Ex) (s : State) : State :=
  jc (e.reg TB) (runP inp ω (e.op TB) s)

theorem condS_spec (inp : List Bool) (ω : ℕ → Bool) (e : Ex) (s : State) (he : e.wf TB) :
    (∀ i ∈ e.op TB, Plain i) ∧ (runP inp ω (e.op TB) s).regs (e.reg TB) = e.ev s ∧
      Same TB s (condS inp ω e s) ∧
      (condS inp ω e s).cost = s.cost + e.opCost s (e.cost s) + 1 + ratSize (e.ev s) := by
  obtain ⟨pa, va, sa, ca⟩ := (Ex.spec inp ω e).2 TB s he
  refine ⟨pa, va, ⟨sa.regs, sa.mem, sa.inPos, sa.out, sa.coins, sa.halted, sa.pc⟩, ?_⟩
  simp only [condS, jc]; rw [va, ca]

/-- While rule with an invariant `I` and a natural-number variant `V`. -/
theorem HT.whileRule {inp : List Bool} {ω : ℕ → Bool} (I : State → Prop) (V : State → ℕ)
    (e : Ex) (he : e.wf TB) (body : St)
    (hbody : ∀ s, I s → s.halted = false → 0 < e.ev s →
      ∃ s', Exec inp ω body (condS inp ω e s) s' ∧ I (jmp s') ∧ V (jmp s') < V s) :
    HT inp ω I (sWhile e body) (fun s' => ∃ s, I s ∧ e.ev s ≤ 0 ∧ s' = condS inp ω e s) := by
  intro s
  induction h : V s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro hs hh
    obtain ⟨pa, va, sa, _⟩ := condS_spec inp ω e s he
    rcases le_or_gt (e.ev s) 0 with hle | hgt
    · exact ⟨_, .wh_done pa (by rw [va]; exact hle), s, hs, hle, rfl⟩
    · obtain ⟨s', e', hI, hV⟩ := hbody s hs hh hgt
      have hh' : (jmp s').halted = false := by
        simp only [jmp]; rw [e'.halted, sa.halted]; exact hh
      obtain ⟨s'', e'', q''⟩ := ih (V (jmp s')) (h ▸ hV) (jmp s') rfl hI hh'
      exact ⟨s'', .wh_step pa (by rw [va]; exact hgt) e' e'', q''⟩

end RamKit

end

-- ===== Solutions.Work.RamIO =====
section
/-!
# Simp lemmas for statement effects, size lemmas, and reading `encNat`
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-! ## Well-formedness simp lemmas (use `simp (maxDischargeDepth := 8)`) -/

@[simp] theorem wf_c (q : ℚ) (t : ℕ) : (Ex.c q).wf t := trivial
@[simp] theorem wf_r (k t : ℕ) (h : k < t) : (Ex.r k).wf t := h
@[simp] theorem wf_add (a b : Ex) (t : ℕ) (ha : a.wf t) (hb : b.wf t) : (Ex.add a b).wf t := ⟨ha, hb⟩
@[simp] theorem wf_sub (a b : Ex) (t : ℕ) (ha : a.wf t) (hb : b.wf t) : (Ex.sub a b).wf t := ⟨ha, hb⟩
@[simp] theorem wf_mul (a b : Ex) (t : ℕ) (ha : a.wf t) (hb : b.wf t) : (Ex.mul a b).wf t := ⟨ha, hb⟩
@[simp] theorem wf_div (a b : Ex) (t : ℕ) (ha : a.wf t) (hb : b.wf t) : (Ex.div a b).wf t := ⟨ha, hb⟩
@[simp] theorem wf_gcd (a b : Ex) (t : ℕ) (ha : a.wf t) (hb : b.wf t) : (Ex.gcd a b).wf t := ⟨ha, hb⟩
@[simp] theorem wf_fl (a : Ex) (t : ℕ) (ha : a.wf t) : (Ex.fl a).wf t := ha
@[simp] theorem wf_ld (a : Ex) (t : ℕ) (ha : a.wf t) : (Ex.ld a).wf t := ha

@[simp] theorem ev_r (k : ℕ) (s : State) : (Ex.r k).ev s = s.regs k := rfl
@[simp] theorem ev_c (q : ℚ) (s : State) : (Ex.c q).ev s = q := rfl
@[simp] theorem ev_add (a b : Ex) (s : State) : (Ex.add a b).ev s = a.ev s + b.ev s := rfl
@[simp] theorem ev_sub (a b : Ex) (s : State) : (Ex.sub a b).ev s = a.ev s - b.ev s := rfl
@[simp] theorem ev_mul (a b : Ex) (s : State) : (Ex.mul a b).ev s = a.ev s * b.ev s := rfl
@[simp] theorem ev_div (a b : Ex) (s : State) : (Ex.div a b).ev s = a.ev s / b.ev s := rfl
@[simp] theorem ev_fl (a : Ex) (s : State) : (Ex.fl a).ev s = (⌊a.ev s⌋ : ℚ) := rfl
@[simp] theorem ev_gcd (a b : Ex) (s : State) :
    (Ex.gcd a b).ev s = ((Int.gcd ⌊a.ev s⌋ ⌊b.ev s⌋ : ℕ) : ℚ) := rfl
@[simp] theorem ev_ld (a : Ex) (s : State) : (Ex.ld a).ev s = s.mem ⌊a.ev s⌋ := rfl

/-! ## Simp lemmas for `setS`, `eff`, `jmp`, `condS` -/

section simps
variable (inp : List Bool) (ω : ℕ → Bool)

@[simp] theorem setS_regs_self (d : ℕ) (e : Ex) (s : State) (he : e.wf TB) (hd : d < TB) :
    (setS inp ω d e s).regs d = e.ev s := (setS_spec inp ω d e s he hd).2.1
@[simp] theorem setS_regs_ne (d : ℕ) (e : Ex) (s : State) (he : e.wf TB) (hd : d < TB) (k : ℕ)
    (hk : k < TB) (hkd : k ≠ d) : (setS inp ω d e s).regs k = s.regs k :=
  (setS_spec inp ω d e s he hd).2.2.1 k hk hkd
@[simp] theorem setS_mem (d : ℕ) (e : Ex) (s : State) (he : e.wf TB) (hd : d < TB) :
    (setS inp ω d e s).mem = s.mem := (setS_spec inp ω d e s he hd).2.2.2.1
@[simp] theorem setS_inPos (d : ℕ) (e : Ex) (s : State) (he : e.wf TB) (hd : d < TB) :
    (setS inp ω d e s).inPos = s.inPos := (setS_spec inp ω d e s he hd).2.2.2.2.1
@[simp] theorem setS_out (d : ℕ) (e : Ex) (s : State) (he : e.wf TB) (hd : d < TB) :
    (setS inp ω d e s).out = s.out := (setS_spec inp ω d e s he hd).2.2.2.2.2.1
@[simp] theorem setS_coins (d : ℕ) (e : Ex) (s : State) (he : e.wf TB) (hd : d < TB) :
    (setS inp ω d e s).coins = s.coins := (setS_spec inp ω d e s he hd).2.2.2.2.2.2.1
@[simp] theorem setS_halted (d : ℕ) (e : Ex) (s : State) (he : e.wf TB) (hd : d < TB) :
    (setS inp ω d e s).halted = s.halted := (setS_spec inp ω d e s he hd).2.2.2.2.2.2.2.1
@[simp] theorem setS_cost (d : ℕ) (e : Ex) (s : State) (he : e.wf TB) (hd : d < TB) :
    (setS inp ω d e s).cost = s.cost + e.cost s := (setS_spec inp ω d e s he hd).2.2.2.2.2.2.2.2

/-- Value of an input read. -/
def inVal : Option Bool → ℚ
  | some bit => bitVal bit
  | none => 2

@[simp] theorem inBit_regs (d : ℕ) (s : State) (k : ℕ) :
    (eff inp ω (.inBit d) s).regs k = if k = d then inVal inp[s.inPos]? else s.regs k := by
  simp only [eff, Finsupp.update_apply]
  split_ifs
  · cases inp[s.inPos]? <;> rfl
  · rfl
@[simp] theorem inBit_mem (d : ℕ) (s : State) : (eff inp ω (.inBit d) s).mem = s.mem := rfl
@[simp] theorem inBit_inPos (d : ℕ) (s : State) :
    (eff inp ω (.inBit d) s).inPos = s.inPos + 1 := rfl
@[simp] theorem inBit_out (d : ℕ) (s : State) : (eff inp ω (.inBit d) s).out = s.out := rfl
@[simp] theorem inBit_coins (d : ℕ) (s : State) : (eff inp ω (.inBit d) s).coins = s.coins := rfl
@[simp] theorem inBit_halted (d : ℕ) (s : State) : (eff inp ω (.inBit d) s).halted = s.halted := rfl
@[simp] theorem inBit_cost (d : ℕ) (s : State) : (eff inp ω (.inBit d) s).cost = s.cost + 1 := rfl

@[simp] theorem coin_regs (d : ℕ) (s : State) (k : ℕ) :
    (eff inp ω (.coin d) s).regs k = if k = d then bitVal (ω s.coins) else s.regs k := by
  simp [eff, Finsupp.update_apply]
@[simp] theorem coin_mem (d : ℕ) (s : State) : (eff inp ω (.coin d) s).mem = s.mem := rfl
@[simp] theorem coin_inPos (d : ℕ) (s : State) : (eff inp ω (.coin d) s).inPos = s.inPos := rfl
@[simp] theorem coin_out (d : ℕ) (s : State) : (eff inp ω (.coin d) s).out = s.out := rfl
@[simp] theorem coin_coins (d : ℕ) (s : State) :
    (eff inp ω (.coin d) s).coins = s.coins + 1 := rfl
@[simp] theorem coin_halted (d : ℕ) (s : State) : (eff inp ω (.coin d) s).halted = s.halted := rfl
@[simp] theorem coin_cost (d : ℕ) (s : State) : (eff inp ω (.coin d) s).cost = s.cost + 1 := rfl

@[simp] theorem jmp_regs (s : State) (k : ℕ) (hk : k < 1000) : (jmp s).regs k = s.regs k := by
  simp [jmp, Finsupp.update_apply, JR]; omega
@[simp] theorem jmp_mem (s : State) : (jmp s).mem = s.mem := rfl
@[simp] theorem jmp_inPos (s : State) : (jmp s).inPos = s.inPos := rfl
@[simp] theorem jmp_out (s : State) : (jmp s).out = s.out := rfl
@[simp] theorem jmp_coins (s : State) : (jmp s).coins = s.coins := rfl
@[simp] theorem jmp_halted (s : State) : (jmp s).halted = s.halted := rfl
@[simp] theorem jmp_cost' (s : State) : (jmp s).cost = s.cost + 6 := rfl

@[simp] theorem condS_regs (e : Ex) (s : State) (he : e.wf TB) (k : ℕ) (hk : k < TB) :
    (condS inp ω e s).regs k = s.regs k := (condS_spec inp ω e s he).2.2.1.regs k hk
@[simp] theorem condS_mem (e : Ex) (s : State) (he : e.wf TB) :
    (condS inp ω e s).mem = s.mem := (condS_spec inp ω e s he).2.2.1.mem
@[simp] theorem condS_inPos (e : Ex) (s : State) (he : e.wf TB) :
    (condS inp ω e s).inPos = s.inPos := (condS_spec inp ω e s he).2.2.1.inPos
@[simp] theorem condS_out (e : Ex) (s : State) (he : e.wf TB) :
    (condS inp ω e s).out = s.out := (condS_spec inp ω e s he).2.2.1.out
@[simp] theorem condS_coins (e : Ex) (s : State) (he : e.wf TB) :
    (condS inp ω e s).coins = s.coins := (condS_spec inp ω e s he).2.2.1.coins
@[simp] theorem condS_halted (e : Ex) (s : State) (he : e.wf TB) :
    (condS inp ω e s).halted = s.halted := (condS_spec inp ω e s he).2.2.1.halted
@[simp] theorem condS_cost (e : Ex) (s : State) (he : e.wf TB) :
    (condS inp ω e s).cost = s.cost + e.opCost s (e.cost s) + 1 + ratSize (e.ev s) :=
  (condS_spec inp ω e s he).2.2.2

end simps

/-! ## Sizes -/

theorem ratSize_nat (n : ℕ) : ratSize (n : ℚ) = Nat.size n + 2 := by
  simp [ratSize, Nat.size_one]

theorem ratSize_int (z : ℤ) : ratSize (z : ℚ) = Nat.size z.natAbs + 2 := by
  simp [ratSize, Nat.size_one]

theorem size_le_self (n : ℕ) : Nat.size n ≤ n := by
  rw [Nat.size_le]; exact Nat.lt_two_pow_self

/-! ## Reading `encNat` -/

theorem encNat_zero : encNat 0 = [false] := by simp [encNat]

theorem encNat_pos {k : ℕ} (hk : 0 < k) :
    encNat k = true :: decide (k % 2 = 1) :: encNat (k / 2) := by
  unfold encNat
  have hk2 : k = Nat.bit (decide (k % 2 = 1)) (k / 2) := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · simp [Nat.bit, h]; omega
    · simp [Nat.bit, h]; omega
  have hne : k / 2 = 0 → decide (k % 2 = 1) = true := by
    intro h; have : k = 1 := by omega
    subst this; rfl
  have := Nat.bits_append_bit (k / 2) (decide (k % 2 = 1)) hne
  rw [← hk2] at this
  rw [this]
  simp

/-- `bitVal` of a read bit, as a value in `{0, 1}`. -/
theorem bitVal_decide (k : ℕ) : bitVal (decide (k % 2 = 1)) = ((k % 2 : ℕ) : ℚ) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [bitVal, h]

theorem getElem?_of_drop {l : List Bool} {n : ℕ} {b : Bool} {tl : List Bool}
    (h : l.drop n = b :: tl) : l[n]? = some b := by
  have := congrArg (fun x : List Bool => x[0]?) h
  simpa [List.getElem?_drop] using this

theorem drop_succ_of_drop {l : List Bool} {n : ℕ} {b : Bool} {tl : List Bool}
    (h : l.drop n = b :: tl) : l.drop (n + 1) = tl := by
  have := congrArg List.tail h
  simpa [List.tail_drop] using this

/-! ## Exec builders -/

theorem exec_set {inp : List Bool} {ω : ℕ → Bool} (d : ℕ) (e : Ex) (s : State) (he : e.wf TB)
    (hd : d < TB) : Exec inp ω (sSet d e) s (setS inp ω d e s) :=
  .code _ s (setS_spec inp ω d e s he hd).1

theorem exec_in {inp : List Bool} {ω : ℕ → Bool} (d : ℕ) (s : State) :
    Exec inp ω (sIn d) s (eff inp ω (.inBit d) s) := .code _ s (by simp [Plain])

theorem exec_store {inp : List Bool} {ω : ℕ → Bool} (a v : Ex) (s : State) (ha : a.wf TB)
    (hv : v.wf TB) : Exec inp ω (sStore a v) s (storeS inp ω a v s) :=
  .code _ s (storeS_spec inp ω a v s ha hv).1

theorem exec_out {inp : List Bool} {ω : ℕ → Bool} (e : Ex) (s : State) (he : e.wf TB) :
    Exec inp ω (sOut e) s (outS inp ω e s) :=
  .code _ s (outS_spec inp ω e s he).1

/-- Loop rule in relational form: from `s`, a loop with invariant `I` and variant `V`. -/
theorem while_exec {inp : List Bool} {ω : ℕ → Bool} (I : State → Prop) (V : State → ℕ)
    (e : Ex) (he : e.wf TB) (body : St)
    (hbody : ∀ s, I s → s.halted = false → 0 < e.ev s →
      ∃ s', Exec inp ω body (condS inp ω e s) s' ∧ I (jmp s') ∧ V (jmp s') < V s)
    (s : State) (hs : I s) (hh : s.halted = false) :
    ∃ s0 s', Exec inp ω (sWhile e body) s s' ∧ I s0 ∧ e.ev s0 ≤ 0 ∧ s' = condS inp ω e s0 := by
  obtain ⟨s', h1, s0, h2, h3, h4⟩ := HT.whileRule I V e he body hbody s hs hh
  exact ⟨s0, s', h1, h2, h3, h4⟩

end RamKit

end

-- ===== Solutions.Work.RamSize =====
section
/-!
# Size bounds for rationals (`ratSize`)
-/

open BlottoFPTAS.Main

namespace RamKit

theorem size_mul_le' (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem size_add_le' (a b : ℕ) : Nat.size (a + b) ≤ max (Nat.size a) (Nat.size b) + 1 := by
  rw [Nat.size_le, pow_succ]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ Nat.size a ≤ 2 ^ max (Nat.size a) (Nat.size b) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h2 : 2 ^ Nat.size b ≤ 2 ^ max (Nat.size a) (Nat.size b) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  omega

theorem size_mono {a b : ℕ} (h : a ≤ b) : Nat.size a ≤ Nat.size b := Nat.size_le_size h

/-- The key lemma: if `x * D` is an integer `z` with `D > 0`, then
`ratSize x ≤ size |z| + size D + 1`. -/
theorem ratSize_le_of_mul (x : ℚ) (D : ℕ) (z : ℤ) (hD : 0 < D) (h : x * D = z) :
    ratSize x ≤ Nat.size z.natAbs + Nat.size D + 1 := by
  unfold ratSize
  have hxd : x * x.den = x.num := Rat.mul_den_eq_num x
  have hden : (x.den : ℤ) ∣ x.num * D := by
    have h1 : (x.num : ℚ) * D = x.den * z := by rw [← hxd, ← h]; ring
    exact ⟨z, by exact_mod_cast h1⟩
  have hcop : IsCoprime (x.den : ℤ) x.num := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := x.reduced
    rw [Int.gcd_comm]; exact_mod_cast this
  have hdD : (x.den : ℤ) ∣ D := hcop.dvd_of_dvd_mul_left hden
  have hdD' : x.den ∣ D := by exact_mod_cast hdD
  have hdle : x.den ≤ D := Nat.le_of_dvd hD hdD'
  obtain ⟨c, hc⟩ := hdD'
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · simp [h0] at hc; omega
    · exact h0
  have hz : z = x.num * c := by
    have : (z : ℚ) = x.num * c := by
      rw [← h, hc, ← hxd]; push_cast; ring
    exact_mod_cast this
  have hnum : x.num.natAbs ≤ z.natAbs := by
    rw [hz, Int.natAbs_mul]
    simp only [Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ hcpos
  have := size_mono hnum
  have := size_mono hdle
  omega

theorem ratSize_mul_le (a b : ℚ) : ratSize (a * b) ≤ ratSize a + ratSize b := by
  have h : a * b * ((a.den * b.den : ℕ) : ℚ) = ((a.num * b.num : ℤ) : ℚ) := by
    push_cast
    have ha : a * a.den = a.num := Rat.mul_den_eq_num a
    have hb : b * b.den = b.num := Rat.mul_den_eq_num b
    rw [← ha, ← hb]; ring
  have := ratSize_le_of_mul (a * b) (a.den * b.den) (a.num * b.num)
    (Nat.mul_pos a.den_pos b.den_pos) h
  have h1 := size_mul_le' a.num.natAbs b.num.natAbs
  have h2 := size_mul_le' a.den b.den
  rw [Int.natAbs_mul] at this
  unfold ratSize at *
  omega

theorem ratSize_neg (a : ℚ) : ratSize (-a) = ratSize a := by
  simp [ratSize]

theorem ratSize_inv_le (a : ℚ) : ratSize a⁻¹ ≤ ratSize a := by
  rcases eq_or_ne a 0 with h | h
  · subst h; simp
  · have hn : a.num ≠ 0 := Rat.num_ne_zero.mpr h
    have hxd : a * a.den = a.num := Rat.mul_den_eq_num a
    have key : a⁻¹ * ((a.num.natAbs : ℕ) : ℚ) = ((Int.sign a.num * a.den : ℤ) : ℚ) := by
      have e1 : ((a.num.natAbs : ℕ) : ℚ) = ((Int.sign a.num * a.num : ℤ) : ℚ) := by
        rw [Int.sign_mul_self_eq_natAbs]; simp
      rw [e1]; push_cast; rw [← hxd]; field_simp
    have hx := ratSize_le_of_mul a⁻¹ a.num.natAbs _ (Int.natAbs_pos.mpr hn) key
    have : (Int.sign a.num * (a.den : ℤ)).natAbs = a.den := by
      rw [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hn]; simp
    rw [this] at hx
    unfold ratSize at *
    omega

theorem ratSize_div_le (a b : ℚ) : ratSize (a / b) ≤ ratSize a + ratSize b := by
  rw [div_eq_mul_inv]
  exact (ratSize_mul_le a b⁻¹).trans (by have := ratSize_inv_le b; omega)

theorem ratSize_add_le (a b : ℚ) : ratSize (a + b) ≤ 2 * (ratSize a + ratSize b) := by
  have h : (a + b) * ((a.den * b.den : ℕ) : ℚ) = ((a.num * b.den + b.num * a.den : ℤ) : ℚ) := by
    push_cast
    have ha : a * a.den = a.num := Rat.mul_den_eq_num a
    have hb : b * b.den = b.num := Rat.mul_den_eq_num b
    rw [← ha, ← hb]; ring
  have := ratSize_le_of_mul (a + b) (a.den * b.den) _ (Nat.mul_pos a.den_pos b.den_pos) h
  have h1 : (a.num * b.den + b.num * a.den).natAbs ≤ a.num.natAbs * b.den + b.num.natAbs * a.den := by
    have := Int.natAbs_add_le (a.num * b.den) (b.num * a.den)
    simpa [Int.natAbs_mul] using this
  have h2 := size_mono h1
  have h3 := size_add_le' (a.num.natAbs * b.den) (b.num.natAbs * a.den)
  have h4 := size_mul_le' a.num.natAbs b.den
  have h5 := size_mul_le' b.num.natAbs a.den
  have h6 := size_mul_le' a.den b.den
  unfold ratSize at *
  omega

theorem ratSize_sub_le (a b : ℚ) : ratSize (a - b) ≤ 2 * (ratSize a + ratSize b) := by
  rw [sub_eq_add_neg]; have := ratSize_add_le a (-b); rw [ratSize_neg] at this; exact this

theorem ratSize_natCast (n : ℕ) : ratSize (n : ℚ) = Nat.size n + 2 := by
  simp [ratSize, Nat.size_one]

theorem ratSize_intCast (z : ℤ) : ratSize (z : ℚ) = Nat.size z.natAbs + 2 := by
  simp [ratSize, Nat.size_one]

theorem ratSize_floor_le (a : ℚ) : ratSize (⌊a⌋ : ℚ) ≤ ratSize a + 1 := by
  rw [ratSize_intCast]
  have h : ⌊a⌋.natAbs ≤ a.num.natAbs := by
    rw [Rat.floor_def']
    exact Int.natAbs_ediv_le_natAbs a.num a.den
  have := size_mono h
  have hd : 1 ≤ Nat.size a.den := Nat.size_pos.mpr a.den_pos
  unfold ratSize
  omega

theorem ratSize_two_zpow (z : ℤ) : ratSize ((2 : ℚ) ^ z) = z.natAbs + 3 := by
  rcases le_or_gt 0 z with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [zpow_natCast]
    have : ((2 : ℚ) ^ n) = ((2 ^ n : ℕ) : ℚ) := by push_cast; rfl
    rw [this, ratSize_natCast, Nat.size_pow]; simp
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, z = -((n + 1 : ℕ) : ℤ) := ⟨(-z - 1).toNat, by omega⟩
    subst hn
    rw [zpow_neg, zpow_natCast]
    have : ((2 : ℚ) ^ (n + 1)) = ((2 ^ (n + 1) : ℕ) : ℚ) := by push_cast; rfl
    rw [this]
    unfold ratSize
    have h1 : (((2 ^ (n + 1) : ℕ) : ℚ)⁻¹).num = 1 := by
      rw [Rat.inv_natCast_num]; simp
    have h2 : (((2 ^ (n + 1) : ℕ) : ℚ)⁻¹).den = 2 ^ (n + 1) := by
      rw [Rat.inv_natCast_den]; simp
    rw [h1, h2, Nat.size_pow]
    simp [Nat.size_one]
    omega

end RamKit

end

-- ===== Solutions.Work.RamRead =====
section
open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-! ## Reading a natural number -/

/-- Read `encNat k` into register `v` (scratch registers `pw`, `c`, `d`). -/
def rdNat (v pw c d : ℕ) : St :=
  .seq (sSet v (.c 0)) (.seq (sSet pw (.c 1)) (.seq (sIn c)
    (sWhile (.r c) (.seq (sIn d) (.seq (sSet v (.add (.r v) (.mul (.r d) (.r pw))))
      (.seq (sSet pw (.add (.r pw) (.r pw))) (sIn c)))))))

theorem encNat_length (k : ℕ) : (encNat k).length = 2 * Nat.size k + 1 := by
  simp [encNat, List.length_flatMap, ← Nat.size_eq_bits_len]
  ring

theorem ratSize_two_pow (i : ℕ) : ratSize ((2 : ℚ) ^ i) = i + 3 := by
  have : ((2 : ℚ) ^ i) = ((2 ^ i : ℕ) : ℚ) := by push_cast; rfl
  rw [this, ratSize_nat, Nat.size_pow]

theorem ratSize_nat_lt (n i : ℕ) (h : n < 2 ^ i) : ratSize (n : ℚ) ≤ i + 2 := by
  rw [ratSize_nat]; have := Nat.size_le.mpr h; omega

theorem size_div_two (r : ℕ) (hr : 0 < r) : Nat.size r = Nat.size (r / 2) + 1 := by
  have h := Nat.size_bit (b := decide (r % 2 = 1)) (n := r / 2)
  have hb : Nat.bit (decide (r % 2 = 1)) (r / 2) = r := by
    rcases Nat.mod_two_eq_zero_or_one r with h' | h' <;> simp [Nat.bit, h'] <;> omega
  rw [hb] at h
  exact h (by omega)

theorem aux_ineq_rd (n : ℕ) : n * (7 * n + 51) + 15 ≤ 60 * (n + 1) ^ 2 := by nlinarith

theorem rdNat_spec (inp : List Bool) (ω : ℕ → Bool) (v pw c d : ℕ) (hv : v < 1000)
    (hpw : pw < 1000) (hc : c < 1000) (hd : d < 1000) (h1 : v ≠ pw) (h2 : v ≠ c) (h3 : v ≠ d)
    (h4 : pw ≠ c) (h5 : pw ≠ d) (h6 : c ≠ d) (k : ℕ) (rest : List Bool) (s : State)
    (hin : inp.drop s.inPos = encNat k ++ rest) (hh : s.halted = false) :
    ∃ s', Exec inp ω (rdNat v pw c d) s s' ∧ s'.regs v = k ∧
      s'.inPos = s.inPos + (encNat k).length ∧
      (∀ r < 1000, r ≠ v → r ≠ pw → r ≠ c → r ≠ d → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.out = s.out ∧ s'.coins = s.coins ∧
      s'.cost ≤ s.cost + 60 * (Nat.size k + 1) ^ 2 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set sk := Nat.size k with hsk
  -- initial part
  set s1 := setS inp ω v (.c 0) s with hs1
  set s2 := setS inp ω pw (.c 1) s1 with hs2
  set s3 := eff inp ω (.inBit c) s2 with hs3
  -- loop invariant
  let I : State → Prop := fun t => ∃ r i : ℕ,
    (t.regs v : ℚ) + t.regs pw * r = k ∧ t.regs pw = 2 ^ i ∧ t.regs v < 2 ^ i ∧
    0 ≤ t.regs v ∧ (∃ nv : ℕ, t.regs v = nv) ∧
    i + Nat.size r = sk ∧ t.regs c = (if 0 < r then 1 else 0) ∧
    inp.drop t.inPos = (encNat r).tail ++ rest ∧ t.inPos = s.inPos + 1 + 2 * i ∧
    (∀ x < 1000, x ≠ v → x ≠ pw → x ≠ c → x ≠ d → t.regs x = s.regs x) ∧
    t.mem = s.mem ∧ t.out = s.out ∧ t.coins = s.coins ∧ t.halted = s.halted ∧
    t.cost ≤ s.cost + 12 + i * (7 * sk + 51)
  have hv' := hTB v hv
  have hpw' := hTB pw hpw
  have hc' := hTB c hc
  have hd' := hTB d hd
  have hh3 : s3.halted = false := by simp (maxDischargeDepth := 8) [hs3, hs2, hs1, hv', hpw']; exact hh
  -- the first marker
  have hI3 : I s3 := by
    have hfirst : inp.drop s.inPos = (if 0 < k then true else false) :: ((encNat k).tail ++ rest) := by
      rw [hin]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp [encNat_zero]
      · rw [encNat_pos hk]; simp [hk]
    have hget := getElem?_of_drop hfirst
    have hdrop := drop_succ_of_drop hfirst
    refine ⟨k, 0, ?_, ?_, ?_, ?_, ⟨0, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp (maxDischargeDepth := 8) [hs3, hs2, hs1, hv', hpw', hc', h1, h2, h4,
      h1.symm, h2.symm, h4.symm, hget, hdrop, inVal, Ex.cost, ratSize, Nat.size_one]
    all_goals try exact hsk.symm
    all_goals try (rcases Nat.eq_zero_or_pos k with hk | hk <;> simp [hk, bitVal]; done)
    all_goals try (intro x hx hxv hxpw hxc _; simp (maxDischargeDepth := 8) [hxc, hTB x hx, hxv, hxpw, hv', hpw']; done)
  -- the loop body
  have hbody : ∀ t, I t → t.halted = false → 0 < (Ex.r c).ev t →
      ∃ t', Exec inp ω (.seq (sIn d) (.seq (sSet v (.add (.r v) (.mul (.r d) (.r pw))))
        (.seq (sSet pw (.add (.r pw) (.r pw))) (sIn c)))) (condS inp ω (.r c) t) t' ∧
        I (jmp t') ∧ (fun t => inp.length - t.inPos) (jmp t') < (fun t => inp.length - t.inPos) t := by
    intro t ⟨r, i, hk, hpwv, hvlt, hv0, ⟨nv, hnv⟩, hsz, hcv, hdrop, hpos, hfr, hmem, hout, hcoins,
      hhalt, hcost⟩ _ hpos'
    have hr : 0 < r := by
      by_contra h
      simp only [not_lt, Nat.le_zero] at h
      subst h
      simp [hcv] at hpos'
    set t0 := condS inp ω (.r c) t with ht0
    set t1 := eff inp ω (.inBit d) t0 with ht1
    set t2 := setS inp ω v (.add (.r v) (.mul (.r d) (.r pw))) t1 with ht2
    set t3 := setS inp ω pw (.add (.r pw) (.r pw)) t2 with ht3
    set t4 := eff inp ω (.inBit c) t3 with ht4
    have hex : Exec inp ω (.seq (sIn d) (.seq (sSet v (.add (.r v) (.mul (.r d) (.r pw))))
        (.seq (sSet pw (.add (.r pw) (.r pw))) (sIn c)))) t0 t4 :=
      Exec.seq (exec_in d t0) (Exec.seq (exec_set v _ t1 (by simp (maxDischargeDepth := 8) [hv', hpw', hd']) hv')
        (Exec.seq (exec_set pw _ t2 (by simp (maxDischargeDepth := 8) [hpw']) hpw') (exec_in c t3)))
    have hE := encNat_pos hr
    have hd1 : inp.drop t.inPos = decide (r % 2 = 1) :: (encNat (r / 2) ++ rest) := by
      rw [hdrop, hE]; simp
    have hg1 := getElem?_of_drop hd1
    have hd2 := drop_succ_of_drop hd1
    have hd3 : inp.drop (t.inPos + 1) =
        (if 0 < r / 2 then true else false) :: ((encNat (r / 2)).tail ++ rest) := by
      rw [hd2]
      rcases Nat.eq_zero_or_pos (r / 2) with h0 | h0
      · rw [h0]; simp [encNat_zero]
      · rw [encNat_pos h0]; simp [h0]
    have hg2 := getElem?_of_drop hd3
    have hd4 := drop_succ_of_drop hd3
    -- register values
    have e0 : ∀ x < TB, t0.regs x = t.regs x := fun x hx => by
      simp (maxDischargeDepth := 8) [ht0, hc', hx]
    have p0 : t0.inPos = t.inPos := by simp (maxDischargeDepth := 8) [ht0, hc']
    have e1d : t1.regs d = ((r % 2 : ℕ) : ℚ) := by
      simp [ht1, p0, hg1, inVal, bitVal_decide]
    have e1 : ∀ x < TB, x ≠ d → t1.regs x = t.regs x := fun x hx hxd => by
      simp [ht1, hxd, e0 x hx]
    have e2v : t2.regs v = nv + ((r % 2 : ℕ) : ℚ) * 2 ^ i := by
      simp (maxDischargeDepth := 8) [ht2, hv', hpw', hd', e1 v hv' h3, e1 pw hpw' h5, e1d, hnv, hpwv]
    have e2 : ∀ x < TB, x ≠ v → t2.regs x = t1.regs x := fun x hx hxv => by
      simp (maxDischargeDepth := 8) [ht2, hv', hpw', hd', hx, hxv]
    have e3pw : t3.regs pw = 2 ^ (i + 1) := by
      simp (maxDischargeDepth := 8) [ht3, hpw', e2 pw hpw' h1.symm, e1 pw hpw' h5, hpwv]; ring
    have e3 : ∀ x < TB, x ≠ pw → t3.regs x = t2.regs x := fun x hx hxpw => by
      simp (maxDischargeDepth := 8) [ht3, hpw', hx, hxpw]
    have p3 : t3.inPos = t.inPos + 1 := by
      simp (maxDischargeDepth := 8) [ht3, ht2, ht1, hv', hpw', hd', p0]
    have e4c : t4.regs c = if 0 < r / 2 then 1 else 0 := by
      simp [ht4, p3, hg2, inVal]; split_ifs <;> simp [bitVal] <;> omega
    have e4 : ∀ x < TB, x ≠ c → t4.regs x = t3.regs x := fun x hx hxc => by
      simp [ht4, hxc]
    have p4 : t4.inPos = t.inPos + 2 := by simp [ht4, p3]
    have hsr := size_div_two r hr
    have hilt : i < sk := by have := Nat.size_pos.mpr hr; omega
    have hpw4 : t4.regs pw = 2 ^ (i + 1) := by rw [e4 pw hpw' h4, e3pw]
    have hv4 : t4.regs v = nv + ((r % 2 : ℕ) : ℚ) * 2 ^ i := by
      rw [e4 v hv' h2, e3 v hv' h1, e2v]
    have hnv' : nv < 2 ^ i := by exact_mod_cast (hnv ▸ hvlt)
    have hr2 : r % 2 < 2 := Nat.mod_lt _ (by norm_num)
    -- frame and other components of t4
    have hfr4 : ∀ x < 1000, x ≠ v → x ≠ pw → x ≠ c → x ≠ d → t4.regs x = s.regs x := by
      intro x hx hxv hxpw hxc hxd
      rw [e4 x (hTB x hx) hxc, e3 x (hTB x hx) hxpw, e2 x (hTB x hx) hxv, e1 x (hTB x hx) hxd]
      exact hfr x hx hxv hxpw hxc hxd
    have hmem4 : t4.mem = s.mem := by
      simp (maxDischargeDepth := 8) [ht4, ht3, ht2, ht1, ht0, hv', hpw', hd', hc', hmem]
    have hout4 : t4.out = s.out := by
      simp (maxDischargeDepth := 8) [ht4, ht3, ht2, ht1, ht0, hv', hpw', hd', hc', hout]
    have hcoins4 : t4.coins = s.coins := by
      simp (maxDischargeDepth := 8) [ht4, ht3, ht2, ht1, ht0, hv', hpw', hd', hc', hcoins]
    have hhalt4 : t4.halted = s.halted := by
      simp (maxDischargeDepth := 8) [ht4, ht3, ht2, ht1, ht0, hv', hpw', hd', hc', hhalt]
    -- cost
    have hcv1 : t.regs c = 1 := by rw [hcv]; simp [hr]
    have c0 : t0.cost = t.cost + 4 := by
      simp (maxDischargeDepth := 8) [ht0, hc', Ex.opCost, Ex.isR, hcv1, ratSize]
    have c2 : t2.cost ≤ t1.cost + (3 * i + 13) := by
      have hb1 : ratSize (t1.regs d) ≤ 3 := by
        rw [e1d, ratSize_nat]; have := Nat.size_le.mpr (show r % 2 < 2 ^ 1 by omega); omega
      have hb2 : ratSize (t1.regs pw) = i + 3 := by rw [e1 pw hpw' h5, hpwv, ratSize_two_pow]
      have hb3 : ratSize (t1.regs v) ≤ i + 2 := by
        rw [e1 v hv' h3, hnv]; exact ratSize_nat_lt nv i hnv'
      have hb4 : ratSize (t1.regs d * t1.regs pw) ≤ i + 3 := by
        rw [e1d, e1 pw hpw' h5, hpwv]
        have : ((r % 2 : ℕ) : ℚ) * 2 ^ i = (((r % 2) * 2 ^ i : ℕ) : ℚ) := by push_cast; ring
        rw [this]
        have : (r % 2) * 2 ^ i < 2 ^ (i + 1) := by
          rw [pow_succ]; have := Nat.two_pow_pos i
          nlinarith
        exact (ratSize_nat_lt _ _ this).trans (by omega)
      simp (maxDischargeDepth := 8) [ht2, hv', hpw', hd', Ex.cost, Ex.opCost, Ex.isR]
      omega
    have c3 : t3.cost = t2.cost + (2 * i + 7) := by
      simp (maxDischargeDepth := 8) [ht3, hpw', Ex.cost, Ex.opCost, Ex.isR]
      rw [e2 pw hpw' h1.symm, e1 pw hpw' h5, hpwv, ratSize_two_pow]; ring
    have c1 : t1.cost = t0.cost + 1 := by simp [ht1]
    have c4 : t4.cost = t3.cost + 1 := by simp [ht4]
    clear_value t0 t1 t2 t3 t4
    refine ⟨t4, hex, ⟨r / 2, i + 1, ?_, ?_, ?_, ?_, ⟨nv + (r % 2) * 2 ^ i, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩, ?_⟩
    · rw [jmp_regs _ _ hv, jmp_regs _ _ hpw, hv4, hpw4, ← hk, hnv, hpwv]
      have : (r : ℚ) = ((r % 2 : ℕ) : ℚ) + 2 * ((r / 2 : ℕ) : ℚ) := by
        have := Nat.mod_add_div r 2; exact_mod_cast this.symm
      rw [this]; ring
    · rw [jmp_regs _ _ hpw, hpw4]
    · rw [jmp_regs _ _ hv, hv4, pow_succ]
      have : ((r % 2 : ℕ) : ℚ) ≤ 1 := by exact_mod_cast (show r % 2 ≤ 1 by omega)
      have h2i : (0 : ℚ) < 2 ^ i := by positivity
      have : (nv : ℚ) < 2 ^ i := by exact_mod_cast hnv'
      nlinarith
    · rw [jmp_regs _ _ hv, hv4]; positivity
    · rw [jmp_regs _ _ hv, hv4]; push_cast; ring
    · omega
    · rw [jmp_regs _ _ hc, e4c]
    · simp only [jmp_inPos, p4]
      rw [show t.inPos + 2 = t.inPos + 1 + 1 by omega, hd4]
    · simp only [jmp_inPos, p4, hpos]; ring
    · intro x hx hxv hxpw hxc hxd
      rw [jmp_regs _ _ hx]; exact hfr4 x hx hxv hxpw hxc hxd
    · simp [hmem4]
    · simp [hout4]
    · simp [hcoins4]
    · simp [hhalt4]
    · simp only [jmp_cost']
      have : t4.cost + 6 ≤ t.cost + (5 * i + 32) := by omega
      have : (i + 1) * (7 * sk + 51) = i * (7 * sk + 51) + (7 * sk + 51) := by ring
      omega
    · simp only [jmp_inPos, p4]
      have : t.inPos + 2 ≤ inp.length := by
        have := congrArg List.length hd3
        simp at this; omega
      omega
  obtain ⟨s0, s', hloop, ⟨r, i, hk, hpwv, hvlt, hv0, ⟨nv, hnv⟩, hsz, hcv, hdrop, hpos, hfr, hmem, hout,
    hcoins, hhalt, hcost⟩, hle, rfl⟩ := while_exec I (fun t => inp.length - t.inPos) (.r c)
      (by simp (maxDischargeDepth := 8) [hc']) _ hbody s3 hI3 hh3
  have hr0 : r = 0 := by
    by_contra h
    have : 0 < r := Nat.pos_of_ne_zero h
    rw [ev_r, hcv, if_pos this] at hle; norm_num at hle
  subst hr0
  have hex : Exec inp ω (rdNat v pw c d) s (condS inp ω (.r c) s0) :=
    Exec.seq (exec_set v _ s (by simp) hv') (Exec.seq (exec_set pw _ s1 (by simp) hpw')
      (Exec.seq (exec_in c s2) hloop))
  have hi : i = sk := by simpa using hsz
  subst hi
  clear_value s1 s2 s3
  refine ⟨_, hex, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [condS_regs _ _ _ _ (by simp (maxDischargeDepth := 8) [hc']) v hv']; simpa using hk
  · rw [condS_inPos _ _ _ _ (by simp (maxDischargeDepth := 8) [hc']), hpos, encNat_length]; ring
  · intro x hx hxv hxpw hxc hxd
    rw [condS_regs _ _ _ _ (by simp (maxDischargeDepth := 8) [hc']) x (hTB x hx)]
    exact hfr x hx hxv hxpw hxc hxd
  · rw [condS_mem _ _ _ _ (by simp (maxDischargeDepth := 8) [hc']), hmem]
  · rw [condS_out _ _ _ _ (by simp (maxDischargeDepth := 8) [hc']), hout]
  · rw [condS_coins _ _ _ _ (by simp (maxDischargeDepth := 8) [hc']), hcoins]
  · rw [condS_cost _ _ _ _ (by simp (maxDischargeDepth := 8) [hc'])]
    simp only [Ex.opCost, Ex.isR, ev_r, hcv]
    simp only [lt_self_iff_false, if_false, if_true]
    have h0 : ratSize (0 : ℚ) = 2 := by simp [ratSize]
    rw [h0]
    clear_value sk
    have := aux_ineq_rd sk
    omega

end RamKit

namespace RamKit

/-- Read a natural number into register 0 (scratch 1, 2, 3). -/
def RN : St := rdNat 0 1 2 3

theorem RN_spec (inp : List Bool) (ω : ℕ → Bool) (k : ℕ) (rest : List Bool) (s : State)
    (hin : inp.drop s.inPos = encNat k ++ rest) (hh : s.halted = false) :
    ∃ s', Exec inp ω RN s s' ∧ s'.regs 0 = k ∧ s'.inPos = s.inPos + (encNat k).length ∧
      (∀ r < 1000, 4 ≤ r → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = s.halted ∧
      s'.cost ≤ s.cost + 60 * (Nat.size k + 1) ^ 2 := by
  obtain ⟨s', e, h1, h2, h3, h4, h5, h6, h7⟩ :=
    rdNat_spec inp ω 0 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k rest s hin hh
  exact ⟨s', e, h1, h2, fun r hr h4r => h3 r hr (by omega) (by omega) (by omega) (by omega),
    h4, h5, h6, e.halted, h7⟩

/-- Read a rational into register 6 (scratch 0–5). -/
def RR : St :=
  .seq (sIn 4) (.seq RN (.seq (sSet 5 (.r 0)) (.seq RN
    (sSet 6 (.div (.mul (.sub (.c 1) (.mul (.c 2) (.r 4))) (.r 5)) (.r 0))))))

theorem ratSize_den_le (q : ℚ) : Nat.size q.den + 1 ≤ ratSize q := by
  unfold ratSize; omega

end RamKit

end

-- ===== Solutions.Work.RamLoop =====
section
/-!
# Counted loops

`sFor ir nr body`: `ir := 0; while ir < r[nr] do { body; ir := ir + 1 }`.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-- `for ir := 0 to r[nr] - 1 do body`. -/
def sFor (ir nr : ℕ) (body : St) : St :=
  .seq (sSet ir (.c 0)) (sWhile (.sub (.r nr) (.r ir)) (.seq body (sSet ir (.add (.r ir) (.c 1)))))

/-- A state predicate that only depends on the user registers other than `ir`, the memory,
the input position, the output and the coins. -/
def Stable (ir : ℕ) (J : State → Prop) : Prop :=
  ∀ s t, J s → (∀ x < 1000, x ≠ ir → t.regs x = s.regs x) → t.mem = s.mem → t.inPos = s.inPos →
    t.out = s.out → t.coins = s.coins → J t

theorem ratSize_nat_le (n N : ℕ) (h : n ≤ N) : ratSize (n : ℚ) ≤ Nat.size N + 2 := by
  rw [ratSize_nat]; have := Nat.size_le_size h; omega

theorem for_spec {inp : List Bool} {ω : ℕ → Bool} (ir nr : ℕ) (hir : ir < 1000) (hnr : nr < 1000)
    (hne : ir ≠ nr) (N : ℕ) (body : St) (J : ℕ → State → Prop) (Bd : ℕ)
    (hst : ∀ k, Stable ir (J k))
    (hbody : ∀ k < N, ∀ s, J k s → s.halted = false → s.regs ir = k → s.regs nr = N →
      ∃ s', Exec inp ω body s s' ∧ J (k + 1) s' ∧ s'.regs ir = k ∧ s'.regs nr = N ∧
        s'.cost ≤ s.cost + Bd)
    (s : State) (hJ : J 0 s) (hh : s.halted = false) (hN : s.regs nr = N) :
    ∃ s', Exec inp ω (sFor ir nr body) s s' ∧ J N s' ∧ s'.regs ir = N ∧ s'.regs nr = N ∧
      s'.cost ≤ s.cost + N * (Bd + 4 * Nat.size N + 26) + 3 * Nat.size N + 11 := by
  have hir' : ir < TB := by unfold TB; omega
  have hnr' : nr < TB := by unfold TB; omega
  set s1 := setS inp ω ir (.c 0) s with hs1
  have e1 : Exec inp ω (sSet ir (.c 0)) s s1 := exec_set ir _ s (by simp) hir'
  -- invariant
  let I : State → Prop := fun t => ∃ k ≤ N, J k t ∧ t.regs ir = k ∧ t.regs nr = N ∧
    t.halted = false ∧ t.cost ≤ s.cost + 3 + k * (Bd + 4 * Nat.size N + 26)
  have hI1 : I s1 := by
    refine ⟨0, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_⟩
    · exact hst 0 s s1 hJ (fun x hx hxi => by simp (maxDischargeDepth := 8) [hs1, hir', hxi, show x < TB by unfold TB; omega])
        (by simp [hs1, hir']) (by simp [hs1, hir']) (by simp [hs1, hir']) (by simp [hs1, hir'])
    · simp [hs1, hir']
    · simp (maxDischargeDepth := 8) [hs1, hir', hnr', hne.symm, hN]
    · simp [hs1, hir', hh]
    · simp [hs1, hir', Ex.cost, ratSize]
  have hwf : (Ex.sub (.r nr) (.r ir)).wf TB := by simp (maxDischargeDepth := 8) [hir', hnr']
  let V : State → ℕ := fun t => N - (⌊t.regs ir⌋).toNat
  have hbody' : ∀ t, I t → t.halted = false → 0 < (Ex.sub (.r nr) (.r ir)).ev t →
      ∃ t', Exec inp ω (.seq body (sSet ir (.add (.r ir) (.c 1))))
        (condS inp ω (.sub (.r nr) (.r ir)) t) t' ∧ I (jmp t') ∧ V (jmp t') < V t := by
    intro t ⟨k, hkN, hJk, hik, hnk, hht, hct⟩ _ hpos
    have hkN' : k < N := by
      simp only [ev_sub, ev_r, hik, hnk] at hpos
      exact_mod_cast (sub_pos.mp hpos)
    set t0 := condS inp ω (.sub (.r nr) (.r ir)) t with ht0
    have h0r : ∀ x < TB, t0.regs x = t.regs x := fun x hx => by
      simp (maxDischargeDepth := 8) [ht0, hwf, hx]
    have hJ0 : J k t0 := hst k t t0 hJk (fun x hx _ => h0r x (by unfold TB; omega))
      (by simp [ht0, hwf]) (by simp [ht0, hwf]) (by simp [ht0, hwf]) (by simp [ht0, hwf])
    obtain ⟨t1, ex1, hJ1, hi1, hn1, hc1⟩ := hbody k hkN' t0 hJ0
      (by simp [ht0, hwf, hht]) (by rw [h0r ir hir', hik]) (by rw [h0r nr hnr', hnk])
    set t2 := setS inp ω ir (.add (.r ir) (.c 1)) t1 with ht2
    have ex2 : Exec inp ω (sSet ir (.add (.r ir) (.c 1))) t1 t2 :=
      exec_set ir _ t1 (by simp (maxDischargeDepth := 8) [hir']) hir'
    have hi2 : t2.regs ir = ((k + 1 : ℕ) : ℚ) := by
      simp (maxDischargeDepth := 8) [ht2, hir', hi1]
    have hn2 : t2.regs nr = N := by simp (maxDischargeDepth := 8) [ht2, hir', hnr', hne.symm, hn1]
    have hJ2 : J (k + 1) t2 := hst (k + 1) t1 t2 hJ1
      (fun x hx hxi => by simp (maxDischargeDepth := 8) [ht2, hir', hxi, show x < TB by unfold TB; omega])
      (by simp (maxDischargeDepth := 8) [ht2, hir']) (by simp (maxDischargeDepth := 8) [ht2, hir'])
      (by simp (maxDischargeDepth := 8) [ht2, hir']) (by simp (maxDischargeDepth := 8) [ht2, hir'])
    have hh1 : t1.halted = false := by rw [ex1.halted]; simp [ht0, hwf, hht]
    have hc0 : t0.cost ≤ t.cost + 3 * Nat.size N + 8 := by
      simp (maxDischargeDepth := 8) [ht0, hwf, Ex.opCost, Ex.isR, Ex.cost, hik, hnk]
      have e1 := ratSize_nat_le k N hkN
      have e2 := ratSize_nat_le N N le_rfl
      have e3 : ratSize ((N : ℚ) - k) ≤ Nat.size N + 2 := by
        rw [show ((N : ℚ) - k) = ((N - k : ℕ) : ℚ) by push_cast [hkN]; ring]
        exact ratSize_nat_le _ N (by omega)
      omega
    have hc2 : t2.cost ≤ t1.cost + Nat.size N + 10 := by
      simp (maxDischargeDepth := 8) [ht2, hir', Ex.opCost, Ex.isR, Ex.cost, hi1]
      have e1 := ratSize_nat_le k N hkN
      have : ratSize (1 : ℚ) = 3 := by simp [ratSize]
      omega
    clear_value t0 t2
    refine ⟨t2, .seq ex1 ex2, ⟨k + 1, hkN', ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact hst (k + 1) t2 (jmp t2) hJ2 (fun x hx _ => jmp_regs t2 x hx) rfl rfl rfl rfl
    · rw [jmp_regs _ _ hir, hi2]
    · rw [jmp_regs _ _ hnr, hn2]
    · simp only [jmp_halted]; rw [ht2]; simp (maxDischargeDepth := 8) [hir', hh1]
    · simp only [jmp_cost']
      have : (k + 1) * (Bd + 4 * Nat.size N + 26) = k * (Bd + 4 * Nat.size N + 26) + (Bd + 4 * Nat.size N + 26) := by ring
      omega
    · simp only [V, jmp_regs _ _ hir, hi2, hik]
      rw [show ((k + 1 : ℕ) : ℚ) = ((k + 1 : ℤ) : ℚ) by push_cast; rfl, Int.floor_intCast,
        show ((k : ℕ) : ℚ) = ((k : ℤ) : ℚ) by push_cast; rfl, Int.floor_intCast]
      simp; omega
  obtain ⟨t, t', hloop, ⟨k, hkN, hJk, hik, hnk, hht, hct⟩, hle, rfl⟩ :=
    while_exec I V _ hwf _ hbody' s1 hI1 (by simp [hs1, hir', hh])
  have hkN' : k = N := by
    simp only [ev_sub, ev_r, hik, hnk, sub_nonpos] at hle
    have : N ≤ k := by exact_mod_cast hle
    omega
  subst hkN'
  refine ⟨_, .seq e1 hloop, ?_, ?_, ?_, ?_⟩
  · exact hst k t _ hJk (fun x hx _ => by simp (maxDischargeDepth := 8) [hwf, show x < TB by unfold TB; omega])
      (by simp [hwf]) (by simp [hwf]) (by simp [hwf]) (by simp [hwf])
  · simp (maxDischargeDepth := 8) [hwf, hir', hik]
  · simp (maxDischargeDepth := 8) [hwf, hnr', hnk]
  · simp (maxDischargeDepth := 8) [hwf, Ex.opCost, Ex.isR, Ex.cost, hik, hnk]
    have e2 := ratSize_nat_le k k le_rfl
    have : ratSize (0 : ℚ) = 2 := by simp [ratSize]
    omega

end RamKit

end

-- ===== Solutions.Work.RamBase =====
section
/-!
# Uniform cost bounds for expressions

`Ex.SzLe e s W`: every subexpression of `e` (and every loaded memory value) has `ratSize ≤ W`
in state `s`. Then `e.cost s ≤ e.nodes * (2 * W + 6)`.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-- All subexpression values have size at most `W`. -/
def Ex.SzLe : Ex → State → ℕ → Prop
  | .r k, s, W => ratSize (s.regs k) ≤ W
  | .c q, _, W => ratSize q ≤ W
  | .add a b, s, W => a.SzLe s W ∧ b.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (b.ev s) ≤ W
  | .sub a b, s, W => a.SzLe s W ∧ b.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (b.ev s) ≤ W
  | .mul a b, s, W => a.SzLe s W ∧ b.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (b.ev s) ≤ W
  | .div a b, s, W => a.SzLe s W ∧ b.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (b.ev s) ≤ W
  | .fl a, s, W => a.SzLe s W ∧ ratSize (a.ev s) ≤ W
  | .gcd a b, s, W => a.SzLe s W ∧ b.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (b.ev s) ≤ W
  | .ld a, s, W => a.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (s.mem ⌊a.ev s⌋) ≤ W

@[simp] theorem SzLe_r (k : ℕ) (s : State) (W : ℕ) : (Ex.r k).SzLe s W ↔ ratSize (s.regs k) ≤ W :=
  Iff.rfl
@[simp] theorem SzLe_c (q : ℚ) (s : State) (W : ℕ) : (Ex.c q).SzLe s W ↔ ratSize q ≤ W := Iff.rfl
@[simp] theorem SzLe_add (a b : Ex) (s : State) (W : ℕ) : (Ex.add a b).SzLe s W ↔
    a.SzLe s W ∧ b.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (b.ev s) ≤ W := Iff.rfl
@[simp] theorem SzLe_sub (a b : Ex) (s : State) (W : ℕ) : (Ex.sub a b).SzLe s W ↔
    a.SzLe s W ∧ b.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (b.ev s) ≤ W := Iff.rfl
@[simp] theorem SzLe_mul (a b : Ex) (s : State) (W : ℕ) : (Ex.mul a b).SzLe s W ↔
    a.SzLe s W ∧ b.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (b.ev s) ≤ W := Iff.rfl
@[simp] theorem SzLe_div (a b : Ex) (s : State) (W : ℕ) : (Ex.div a b).SzLe s W ↔
    a.SzLe s W ∧ b.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (b.ev s) ≤ W := Iff.rfl
@[simp] theorem SzLe_fl (a : Ex) (s : State) (W : ℕ) : (Ex.fl a).SzLe s W ↔
    a.SzLe s W ∧ ratSize (a.ev s) ≤ W := Iff.rfl
@[simp] theorem SzLe_gcd (a b : Ex) (s : State) (W : ℕ) : (Ex.gcd a b).SzLe s W ↔
    a.SzLe s W ∧ b.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (b.ev s) ≤ W := Iff.rfl
@[simp] theorem SzLe_ld (a : Ex) (s : State) (W : ℕ) : (Ex.ld a).SzLe s W ↔
    a.SzLe s W ∧ ratSize (a.ev s) ≤ W ∧ ratSize (s.mem ⌊a.ev s⌋) ≤ W := Iff.rfl

theorem Ex.opCost_le (e : Ex) (s : State) (c : ℕ) : e.opCost s c ≤ c := by
  unfold Ex.opCost; split_ifs <;> omega

theorem Ex.cost_le (e : Ex) (s : State) (W : ℕ) (h : e.SzLe s W) :
    e.cost s ≤ e.nodes * (2 * W + 6) := by
  induction e with
  | r k => simp only [Ex.SzLe] at h; simp only [Ex.cost, Ex.nodes]; omega
  | c q => simp only [Ex.SzLe] at h; simp only [Ex.cost, Ex.nodes]; omega
  | add a b iha ihb =>
    obtain ⟨ha, hb, h1, h2⟩ := h
    have := iha ha; have := ihb hb
    have := Ex.opCost_le a s (a.cost s); have := Ex.opCost_le b s (b.cost s)
    simp only [Ex.cost, Ex.nodes]; nlinarith
  | sub a b iha ihb =>
    obtain ⟨ha, hb, h1, h2⟩ := h
    have := iha ha; have := ihb hb
    have := Ex.opCost_le a s (a.cost s); have := Ex.opCost_le b s (b.cost s)
    simp only [Ex.cost, Ex.nodes]; nlinarith
  | mul a b iha ihb =>
    obtain ⟨ha, hb, h1, h2⟩ := h
    have := iha ha; have := ihb hb
    have := Ex.opCost_le a s (a.cost s); have := Ex.opCost_le b s (b.cost s)
    simp only [Ex.cost, Ex.nodes]; nlinarith
  | div a b iha ihb =>
    obtain ⟨ha, hb, h1, h2⟩ := h
    have := iha ha; have := ihb hb
    have := Ex.opCost_le a s (a.cost s); have := Ex.opCost_le b s (b.cost s)
    simp only [Ex.cost, Ex.nodes]; nlinarith
  | fl a iha =>
    obtain ⟨ha, h1⟩ := h
    have := iha ha; have := Ex.opCost_le a s (a.cost s)
    simp only [Ex.cost, Ex.nodes]; nlinarith
  | gcd a b iha ihb =>
    obtain ⟨ha, hb, h1, h2⟩ := h
    have := iha ha; have := ihb hb
    have := Ex.opCost_le a s (a.cost s); have := Ex.opCost_le b s (b.cost s)
    simp only [Ex.cost, Ex.nodes]; nlinarith
  | ld a iha =>
    obtain ⟨ha, h1, h2⟩ := h
    have := iha ha; have := Ex.opCost_le a s (a.cost s)
    simp only [Ex.cost, Ex.nodes]; nlinarith

/-- Cost of a condition test: `e.opCost + 1 + ratSize (e.ev s)`. -/
theorem Ex.condCost_le (e : Ex) (s : State) (W : ℕ) (h : e.SzLe s W)
    (hv : ratSize (e.ev s) ≤ W) :
    e.opCost s (e.cost s) + 1 + ratSize (e.ev s) ≤ e.nodes * (2 * W + 6) + W + 1 := by
  have := Ex.cost_le e s W h; have := Ex.opCost_le e s (e.cost s); omega

end RamKit

end

-- ===== Solutions.Work.RamRR =====
section
open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

theorem sign_val (z : ℤ) : (1 - 2 * bitVal (decide (z < 0))) * ((z.natAbs : ℕ) : ℚ) = z := by
  unfold bitVal
  by_cases h : z < 0
  · simp only [h, decide_true, if_true]
    have : ((z.natAbs : ℕ) : ℚ) = -z := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast h)]
    rw [this]; ring
  · simp only [h, decide_false]
    have : ((z.natAbs : ℕ) : ℚ) = z := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by push_neg at h; exact_mod_cast h)]
    simp [this]

theorem bitVal_size (b : Bool) : ratSize (bitVal b) ≤ 3 := by
  cases b <;> simp [bitVal, ratSize]

theorem aux_rr (a d : ℕ) (W : ℕ) (hW : W = a + d + 5) :
    1 + 60 * (a + 1) ^ 2 + (6 + (a + 2)) + 60 * (d + 1) ^ 2 + 13 * (2 * W + 6) ≤
      200 * (a + d + 2) ^ 2 := by
  subst hW; nlinarith

theorem size_two : Nat.size 2 = 2 := by
  have := Nat.size_pow (n := 1); simpa using this

theorem RR_spec (inp : List Bool) (ω : ℕ → Bool) (q : ℚ) (rest : List Bool) (s : State)
    (hin : inp.drop s.inPos = encRat q ++ rest) (hh : s.halted = false) :
    ∃ s', Exec inp ω RR s s' ∧ s'.regs 6 = q ∧ s'.inPos = s.inPos + (encRat q).length ∧
      (∀ r < 1000, 7 ≤ r → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 200 * (ratSize q + 1) ^ 2 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set sg := decide (q.num < 0) with hsg
  have hin' : inp.drop s.inPos = sg :: (encNat q.num.natAbs ++ (encNat q.den ++ rest)) := by
    rw [hin]; simp [encRat, encInt, sg]
  set s1 := eff inp ω (.inBit 4) s with hs1
  have e1 : Exec inp ω (sIn 4) s s1 := exec_in 4 s
  have h1in : inp.drop s1.inPos = encNat q.num.natAbs ++ (encNat q.den ++ rest) := by
    simp only [hs1, inBit_inPos]; exact drop_succ_of_drop hin'
  have h1r4 : s1.regs 4 = bitVal sg := by
    simp [hs1, inVal, getElem?_of_drop hin']
  have h1h : s1.halted = false := by simp [hs1, hh]
  obtain ⟨s2, e2, h2v, h2p, h2f, h2m, h2o, h2c, h2h, h2cost⟩ :=
    RN_spec inp ω q.num.natAbs _ s1 h1in h1h
  set s3 := setS inp ω 5 (.r 0) s2 with hs3
  have e3 : Exec inp ω (sSet 5 (.r 0)) s2 s3 := exec_set 5 _ s2 (by simp [TB]) (by simp [TB])
  have h3in : inp.drop s3.inPos = encNat q.den ++ rest := by
    simp (maxDischargeDepth := 8) [hs3, h2p, hTB]
    rw [← List.drop_drop, h1in, List.drop_left]
  have h3h : s3.halted = false := by simp (maxDischargeDepth := 8) [hs3, h2h, hTB, h1h]
  obtain ⟨s4, e4, h4v, h4p, h4f, h4m, h4o, h4c, h4h, h4cost⟩ :=
    RN_spec inp ω q.den _ s3 h3in h3h
  let E : Ex := .div (.mul (.sub (.c 1) (.mul (.c 2) (.r 4))) (.r 5)) (.r 0)
  have hEwf : E.wf TB := by simp (maxDischargeDepth := 8) [E, hTB]
  set s5 := setS inp ω 6 E s4 with hs5
  have e5 : Exec inp ω (sSet 6 E) s4 s5 := exec_set 6 _ s4 hEwf (by simp [TB])
  -- register values in s4
  have r4 : s4.regs 4 = bitVal sg := by
    rw [h4f 4 (by norm_num) le_rfl]
    simp (maxDischargeDepth := 8) [hs3, hTB]
    rw [h2f 4 (by norm_num) le_rfl, h1r4]
  have r5 : s4.regs 5 = (q.num.natAbs : ℚ) := by
    rw [h4f 5 (by norm_num) (by norm_num)]
    simp (maxDischargeDepth := 8) [hs3, hTB, h2v]
  have r0 : s4.regs 0 = (q.den : ℚ) := h4v
  have hval : E.ev s4 = q := by
    simp only [E, ev_div, ev_mul, ev_sub, ev_c, ev_r, r4, r5, r0]
    rw [sign_val q.num]; exact Rat.num_div_den q
  obtain ⟨_, v6, fr5, m5, p5, o5, c5, hl5, cost5⟩ := setS_spec inp ω 6 E s4 hEwf (hTB 6 (by norm_num))
  refine ⟨s5, .seq e1 (.seq e2 (.seq e3 (.seq e4 e5))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [v6, hval]
  · rw [p5, h4p]
    simp (maxDischargeDepth := 8) [hs3, hTB, h2p, hs1, encRat, encInt]
    omega
  · intro r hr h7
    rw [fr5 r (hTB r hr) (by omega), h4f r hr (by omega)]
    simp (maxDischargeDepth := 8) [hs3, hTB, hr, show r ≠ 5 by omega]
    rw [h2f r hr (by omega)]
    simp [hs1, show r ≠ 4 by omega]
  · rw [m5, h4m]; simp (maxDischargeDepth := 8) [hs3, hTB, h2m, hs1]
  · rw [o5, h4o]; simp (maxDischargeDepth := 8) [hs3, hTB, h2o, hs1]
  · rw [c5, h4c]; simp (maxDischargeDepth := 8) [hs3, hTB, h2c, hs1]
  · rw [hl5, h4h, h3h]
  · -- cost
    set a := Nat.size q.num.natAbs with ha
    set d := Nat.size q.den with hd
    have hq : ratSize q = a + d + 1 := rfl
    set W := a + d + 5 with hW
    have hnum : ratSize ((q.num.natAbs : ℕ) : ℚ) = a + 2 := ratSize_nat _
    have hden : ratSize ((q.den : ℕ) : ℚ) = d + 2 := ratSize_nat _
    have hc5 : s5.cost = s4.cost + E.cost s4 := cost5
    have hsz : E.SzLe s4 W := by
      simp only [E, SzLe_div, SzLe_mul, SzLe_sub, SzLe_c, SzLe_r, ev_mul, ev_sub, ev_c, ev_r,
        r4, r5, r0, hnum, hden]
      have hb := bitVal_size sg
      have h1 : ratSize (1 : ℚ) = 3 := by simp [ratSize]
      have h2 : ratSize (2 : ℚ) = 4 := by
        have := ratSize_nat 2; rw [size_two] at this; exact_mod_cast this
      have h3 : ratSize (2 * bitVal sg) ≤ 4 := by
        cases sg
        · simp [bitVal, ratSize]
        · simp only [bitVal]; norm_num; omega
      have h4 : ratSize (1 - 2 * bitVal sg) ≤ 3 := by cases sg <;> simp [bitVal, ratSize] <;> norm_num <;> rfl
      have h5 : ratSize ((1 - 2 * bitVal sg) * ((q.num.natAbs : ℕ) : ℚ)) ≤ a + 2 := by
        rw [hsg, sign_val q.num, ratSize_int]
      omega
    have hEc := Ex.cost_le E s4 W hsz
    have hEn : E.nodes = 13 := rfl
    have h3c : s3.cost = s2.cost + (6 + ratSize (s2.regs 0)) := by
      simp (maxDischargeDepth := 8) [hs3, hTB, Ex.cost]
    have h1c : s1.cost = s.cost + 1 := by simp [hs1]
    rw [h2v, hnum] at h3c
    have := aux_rr a d W hW
    rw [hEn] at hEc
    rw [hq]
    have e : (a + d + 1 + 1) = a + d + 2 := by ring
    rw [e]
    omega

end RamKit

end

-- ===== Solutions.Work.RamArr =====
section
open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

theorem encRat_length_ge (q : ℚ) : ratSize q ≤ (encRat q).length := by
  simp only [encRat, encInt, List.length_append, List.length_cons, encNat_length, ratSize]
  omega

theorem encRats_take_succ (L : List ℚ) (k : ℕ) (hk : k < L.length) :
    encRats (L.take (k + 1)) = encRats (L.take k) ++ encRat L[k] := by
  unfold encRats
  rw [List.take_succ_eq_append_getElem hk, List.flatMap_append]
  simp

theorem encRats_split (L : List ℚ) (k : ℕ) (hk : k < L.length) :
    encRats L = encRats (L.take k) ++ (encRat L[k] ++ encRats (L.drop (k + 1))) := by
  unfold encRats
  conv_lhs => rw [← List.take_append_drop k L]
  rw [List.flatMap_append, List.drop_eq_getElem_cons hk, List.flatMap_cons]

theorem ratSize_le_encRats (L : List ℚ) (k : ℕ) (hk : k < L.length) :
    ratSize L[k] ≤ (encRats L).length := by
  rw [encRats_split L k hk]
  have := encRat_length_ge L[k]
  simp only [List.length_append]; omega

/-- Address `stride * r[ir] + off`. -/
def addrE (stride off ir : ℕ) : Ex := .add (.mul (.c stride) (.r ir)) (.c off)

theorem addrE_ev (stride off ir : ℕ) (s : State) (k : ℕ) (h : s.regs ir = k) :
    (addrE stride off ir).ev s = ((stride * k + off : ℕ) : ℚ) := by
  simp [addrE, h]

/-- Read `r[nr]` rationals into `M[stride * i + off]`; loop counter `ir`. -/
def rdRats (ir nr stride off : ℕ) : St :=
  sFor ir nr (.seq RR (sStore (addrE stride off ir) (.r 6)))

theorem floor_natCast_q (n : ℕ) : ⌊((n : ℕ) : ℚ)⌋ = (n : ℤ) := by
  exact_mod_cast Int.floor_natCast n

theorem aux_addr (stride N k off : ℕ) (hst : 0 < stride) (hk : k < N) :
    k ≤ stride * N + off ∧ stride * k ≤ stride * N + off ∧ stride ≤ stride * N + off := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem aux_addr2 (stride N k off : ℕ) (hk : k < N) :
    stride * k + off ≤ stride * N + off := by
  have := Nat.mul_le_mul_left stride hk.le; omega

theorem aux_rdrats (Lb A : ℕ) :
    200 * (Lb + 1) ^ 2 + (7 * (2 * (A + 2) + 6) + 1 + (A + 2) + Lb) ≤
      300 * (Lb + A + 3) ^ 2 := by nlinarith

theorem rdRats_spec (inp : List Bool) (ω : ℕ → Bool) (ir nr stride off : ℕ) (hir : ir < 1000)
    (hnr : nr < 1000) (hir7 : 7 ≤ ir) (hnr7 : 7 ≤ nr) (hne : ir ≠ nr) (hst : 0 < stride)
    (L : List ℚ) (rest : List Bool) (s : State)
    (hin : inp.drop s.inPos = encRats L ++ rest) (hh : s.halted = false)
    (hN : s.regs nr = L.length) :
    ∃ s', Exec inp ω (rdRats ir nr stride off) s s' ∧
      (∀ i (hi : i < L.length), s'.mem ((stride * i + off : ℕ) : ℤ) = L[i]) ∧
      (∀ a : ℤ, (∀ i < L.length, a ≠ ((stride * i + off : ℕ) : ℤ)) → s'.mem a = s.mem a) ∧
      s'.inPos = s.inPos + (encRats L).length ∧
      (∀ r < 1000, 7 ≤ r → r ≠ ir → s'.regs r = s.regs r) ∧ s'.regs nr = L.length ∧
      s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + (L.length + 1) * (300 * ((encRats L).length +
        Nat.size (stride * L.length + off) + 3) ^ 2 + 4 * Nat.size L.length + 26) +
        3 * Nat.size L.length + 11 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set N := L.length with hNdef
  set Lb := (encRats L).length with hLb
  set A := Nat.size (stride * N + off) with hA
  let J : ℕ → State → Prop := fun k t =>
    t.inPos = s.inPos + (encRats (L.take k)).length ∧
    (∀ i (hi : i < N), i < k → t.mem ((stride * i + off : ℕ) : ℤ) = L[i]) ∧
    (∀ a : ℤ, (∀ i < k, a ≠ ((stride * i + off : ℕ) : ℤ)) → t.mem a = s.mem a) ∧
    (∀ r < 1000, 7 ≤ r → r ≠ ir → t.regs r = s.regs r) ∧ t.out = s.out ∧ t.coins = s.coins
  have hstJ : ∀ k, Stable ir (J k) := by
    intro k t t' hJ hr hm hp ho hc
    obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hJ
    refine ⟨hp ▸ j1, fun i hi hik => hm ▸ j2 i hi hik, fun a ha => hm ▸ j3 a ha,
      fun r hr1 hr7 hri => (hr r hr1 hri).trans (j4 r hr1 hr7 hri), ho ▸ j5, hc ▸ j6⟩
  have hbody : ∀ k < N, ∀ t, J k t → t.halted = false → t.regs ir = k → t.regs nr = N →
      ∃ t', Exec inp ω (.seq RR (sStore (addrE stride off ir) (.r 6))) t t' ∧ J (k + 1) t' ∧
        t'.regs ir = k ∧ t'.regs nr = N ∧
        t'.cost ≤ t.cost + 300 * (Lb + A + 3) ^ 2 := by
    intro k hk t ⟨j1, j2, j3, j4, j5, j6⟩ hht hik hnk
    have hin1 : inp.drop t.inPos = encRat L[k] ++ (encRats (L.drop (k + 1)) ++ rest) := by
      rw [j1, ← List.drop_drop, hin, encRats_split L k hk]
      simp only [List.append_assoc]
      rw [List.drop_left]
    obtain ⟨t1, e1, v1, p1, f1, m1, o1, c1, h1, cost1⟩ := RR_spec inp ω L[k] _ t hin1 hht
    have hawf : (addrE stride off ir).wf TB := by simp (maxDischargeDepth := 8) [addrE, hTB, hir]
    have hvwf : (Ex.r 6).wf TB := by simp [hTB]
    obtain ⟨_, sr2, sm2, sp2, so2, sc2, sh2, scost2⟩ := storeS_spec inp ω (addrE stride off ir)
      (.r 6) t1 hawf hvwf
    set t2 := storeS inp ω (addrE stride off ir) (.r 6) t1 with ht2
    have e2 := exec_store (inp := inp) (ω := ω) (addrE stride off ir) (.r 6) t1 hawf hvwf
    have i1 : t1.regs ir = k := by rw [f1 ir hir hir7, hik]
    have n1 : t1.regs nr = N := by rw [f1 nr hnr hnr7, hnk]
    have hav : (addrE stride off ir).ev t1 = ((stride * k + off : ℕ) : ℚ) := addrE_ev _ _ _ _ k i1
    have hmem2 : t2.mem = t1.mem.update ((stride * k + off : ℕ) : ℤ) L[k] := by
      rw [sm2, hav, floor_natCast_q]; simp [v1]
    have hinj : ∀ i, ((stride * i + off : ℕ) : ℤ) = ((stride * k + off : ℕ) : ℤ) → i = k := by
      intro i h
      have h' : stride * i + off = stride * k + off := by exact_mod_cast h
      have : stride * i = stride * k := by omega
      exact Nat.eq_of_mul_eq_mul_left hst this
    refine ⟨t2, .seq e1 e2, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [sp2, p1, j1, encRats_take_succ L k hk, List.length_append]; ring
    · intro i hi hik1
      rw [hmem2, Finsupp.update_apply]
      split_ifs with heq
      · have := hinj i heq; subst this; rfl
      · rw [m1]; exact j2 i hi (by
          rcases Nat.lt_or_ge i k with h | h
          · exact h
          · exfalso; have : i = k := by omega
            subst this; exact heq rfl)
    · intro a ha
      rw [hmem2, Finsupp.update_apply, if_neg (ha k (by omega)), m1]
      exact j3 a (fun i hi => ha i (by omega))
    · intro r hr hr7 hri
      rw [sr2 r (hTB r hr), f1 r hr hr7]; exact j4 r hr hr7 hri
    · rw [so2, o1, j5]
    · rw [sc2, c1, j6]
    · rw [sr2 ir (hTB ir hir), i1]
    · rw [sr2 nr (hTB nr hnr), n1]
    · -- cost
      have hsz : (addrE stride off ir).SzLe t1 (A + 2) := by
        obtain ⟨hk', hsk, hst'⟩ := aux_addr stride N k off hst hk
        simp only [addrE, SzLe_add, SzLe_mul, SzLe_c, SzLe_r, ev_mul, ev_c, ev_r, i1]
        have e1 : ratSize ((stride : ℕ) : ℚ) ≤ A + 2 := ratSize_nat_le _ _ hst'
        have e2 : ratSize ((k : ℕ) : ℚ) ≤ A + 2 := ratSize_nat_le _ _ hk'
        have e3 : ratSize ((off : ℕ) : ℚ) ≤ A + 2 := ratSize_nat_le _ _ (by omega)
        have e4 : ratSize (((stride : ℕ) : ℚ) * ((k : ℕ) : ℚ)) ≤ A + 2 := by
          rw [← Nat.cast_mul]; exact ratSize_nat_le _ _ hsk
        exact ⟨⟨e1, e2, e1, e2⟩, e3, e4, e3⟩
      have hac := Ex.cost_le _ t1 _ hsz
      have hnodes : (addrE stride off ir).nodes = 7 := rfl
      have hop := Ex.opCost_le (addrE stride off ir) t1 ((addrE stride off ir).cost t1)
      have hav' : ratSize ((addrE stride off ir).ev t1) ≤ A + 2 := by
        rw [hav]; exact ratSize_nat_le _ _ (aux_addr2 stride N k off hk)
      have hvv : ratSize ((Ex.r 6).ev t1) ≤ Lb := by
        simp only [ev_r, v1]; exact ratSize_le_encRats L k hk
      have hrr : ratSize L[k] ≤ Lb := ratSize_le_encRats L k hk
      have hop6 : (Ex.r 6).opCost t1 ((Ex.r 6).cost t1) = 0 := rfl
      have := aux_rdrats Lb A
      have h1' : (ratSize L[k] + 1) ^ 2 ≤ (Lb + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [hnodes] at hac
      rw [scost2]
      omega
  have hJ0 : J 0 s := ⟨by simp [encRats], fun i _ h => absurd h (by omega),
    fun a _ => rfl, fun r _ _ _ => rfl, rfl, rfl⟩
  obtain ⟨s', ex, hJ, hiN, hnN, hcost⟩ := for_spec ir nr hir hnr hne N _ J _ hstJ hbody s hJ0 hh hN
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hJ
  refine ⟨s', ex, fun i hi => j2 i hi hi, fun a ha => j3 a ha, ?_, j4, hnN, j5, j6, ?_, ?_⟩
  · rw [j1, List.take_length]
  · rw [ex.halted, hh]
  · have : N * (300 * (Lb + A + 3) ^ 2 + 4 * Nat.size N + 26) ≤
        (N + 1) * (300 * (Lb + A + 3) ^ 2 + 4 * Nat.size N + 26) := by nlinarith
    rw [← hNdef]
    omega

end RamKit

end

-- ===== Solutions.Work.RamOut =====
section
/-!
# Writing naturals and rationals; decoding outputs
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

section simps
variable (inp : List Bool) (ω : ℕ → Bool)

@[simp] theorem outS_regs (e : Ex) (s : State) (he : e.wf TB) (k : ℕ) (hk : k < TB) :
    (outS inp ω e s).regs k = s.regs k := (outS_spec inp ω e s he).2.1 k hk
@[simp] theorem outS_mem (e : Ex) (s : State) (he : e.wf TB) :
    (outS inp ω e s).mem = s.mem := (outS_spec inp ω e s he).2.2.1
@[simp] theorem outS_inPos (e : Ex) (s : State) (he : e.wf TB) :
    (outS inp ω e s).inPos = s.inPos := (outS_spec inp ω e s he).2.2.2.1
@[simp] theorem outS_out (e : Ex) (s : State) (he : e.wf TB) :
    (outS inp ω e s).out = s.out ++ [decide (e.ev s ≠ 0)] := (outS_spec inp ω e s he).2.2.2.2.1
@[simp] theorem outS_coins (e : Ex) (s : State) (he : e.wf TB) :
    (outS inp ω e s).coins = s.coins := (outS_spec inp ω e s he).2.2.2.2.2.1
@[simp] theorem outS_halted (e : Ex) (s : State) (he : e.wf TB) :
    (outS inp ω e s).halted = s.halted := (outS_spec inp ω e s he).2.2.2.2.2.2.1

theorem outS_cost_le (e : Ex) (s : State) (he : e.wf TB) (W : ℕ) (hW : e.SzLe s W) :
    (outS inp ω e s).cost ≤ s.cost + e.nodes * (2 * W + 6) + 1 := by
  rw [(outS_spec inp ω e s he).2.2.2.2.2.2.2]
  have := Ex.cost_le e s W hW; have := Ex.opCost_le e s (e.cost s); omega

theorem setS_cost_le (d : ℕ) (e : Ex) (s : State) (he : e.wf TB) (hd : d < TB) (W : ℕ)
    (hW : e.SzLe s W) : (setS inp ω d e s).cost ≤ s.cost + e.nodes * (2 * W + 6) := by
  rw [setS_cost inp ω d e s he hd]; have := Ex.cost_le e s W hW; omega

theorem condS_cost_le (e : Ex) (s : State) (he : e.wf TB) (W : ℕ) (hW : e.SzLe s W)
    (hv : ratSize (e.ev s) ≤ W) :
    (condS inp ω e s).cost ≤ s.cost + e.nodes * (2 * W + 6) + W + 1 := by
  rw [condS_cost inp ω e s he]; have := Ex.condCost_le e s W hW hv; omega

end simps

theorem exec_if_le {inp : List Bool} {ω : ℕ → Bool} (e : Ex) (he : e.wf TB) (a b : St)
    (s s' : State) (hle : e.ev s ≤ 0) (ha : Exec inp ω a (condS inp ω e s) s') :
    Exec inp ω (sIf e a b) s s' := by
  obtain ⟨pa, va, _, _⟩ := condS_spec inp ω e s he
  exact .ifle_le pa (by rw [va]; exact hle) ha

theorem exec_if_gt {inp : List Bool} {ω : ℕ → Bool} (e : Ex) (he : e.wf TB) (a b : St)
    (s s' : State) (hgt : 0 < e.ev s) (hb : Exec inp ω b (condS inp ω e s) s') :
    Exec inp ω (sIf e a b) s (jmp s') := by
  obtain ⟨pa, va, _, _⟩ := condS_spec inp ω e s he
  exact .ifle_gt pa (by rw [va]; exact hgt) hb

theorem ratSize_zero' : ratSize (0 : ℚ) = 2 := by simp [ratSize]
theorem ratSize_one' : ratSize (1 : ℚ) = 3 := by simp [ratSize]
theorem ratSize_two' : ratSize (2 : ℚ) = 4 := by
  have : ((2 : ℚ)) = ((2 : ℕ) : ℚ) := by norm_num
  rw [this, ratSize_natCast]; decide

/-! ## Writing a natural number -/

/-- Output `encNat k` for the natural `k` in register `v` (scratch `w`; `v` is clobbered). -/
def wrNat (v w : ℕ) : St :=
  .seq (sWhile (.r v) (.seq (sOut (.c 1)) (.seq (sSet w (.fl (.div (.r v) (.c 2))))
    (.seq (sOut (.sub (.r v) (.mul (.c 2) (.r w)))) (sSet v (.r w)))))) (sOut (.c 0))

theorem floor_half_nat (r : ℕ) : ⌊((r : ℚ) / 2)⌋ = ((r / 2 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  simp only [Int.cast_natCast]
  have h2 : r % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h3 : ((r / 2 : ℕ) : ℚ) * 2 ≤ r := by exact_mod_cast (by omega : r / 2 * 2 ≤ r)
  have h4 : (r : ℚ) < ((r / 2 : ℕ) : ℚ) * 2 + 2 := by
    exact_mod_cast (by omega : r < r / 2 * 2 + 2)
  constructor <;> linarith

theorem ratSize_nat_le' (r k : ℕ) (h : r ≤ k) : ratSize (r : ℚ) ≤ Nat.size k + 2 := by
  rw [ratSize_natCast]; have := size_mono h; omega

theorem wrNat_aux (n : ℕ) : n * (32 * n + 300) + 5 * n + 44 ≤ 400 * (n + 1) ^ 2 := by nlinarith

theorem wrNat_spec (inp : List Bool) (ω : ℕ → Bool) (v w : ℕ) (hv : v < 1000) (hw : w < 1000)
    (hvw : v ≠ w) (k : ℕ) (s : State) (hk : s.regs v = (k : ℚ)) (hh : s.halted = false) :
    ∃ s', Exec inp ω (wrNat v w) s s' ∧ s'.out = s.out ++ encNat k ∧
      (∀ r < 1000, r ≠ v → r ≠ w → s'.regs r = s.regs r) ∧ s'.mem = s.mem ∧
      s'.inPos = s.inPos ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 400 * (Nat.size k + 1) ^ 2 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  have hv' := hTB v hv
  have hw' := hTB w hw
  set W := Nat.size k + 6 with hW
  set B := 32 * Nat.size k + 300 with hB
  let I : State → Prop := fun t => ∃ r : ℕ, t.regs v = r ∧ r ≤ k ∧
    s.out ++ encNat k = t.out ++ encNat r ∧
    (∀ x < 1000, x ≠ v → x ≠ w → t.regs x = s.regs x) ∧
    t.mem = s.mem ∧ t.inPos = s.inPos ∧ t.coins = s.coins ∧ t.halted = false ∧
    t.cost + Nat.size r * B ≤ s.cost + Nat.size k * B
  have hI0 : I s := ⟨k, hk, le_rfl, rfl, fun _ _ _ _ => rfl, rfl, rfl, rfl, hh, le_rfl⟩
  have hbody : ∀ t, I t → t.halted = false → 0 < (Ex.r v).ev t →
      ∃ t', Exec inp ω (.seq (sOut (.c 1)) (.seq (sSet w (.fl (.div (.r v) (.c 2))))
        (.seq (sOut (.sub (.r v) (.mul (.c 2) (.r w)))) (sSet v (.r w)))))
        (condS inp ω (.r v) t) t' ∧ I (jmp t') ∧
        (fun t => (⌊t.regs v⌋).toNat) (jmp t') < (fun t => (⌊t.regs v⌋).toNat) t := by
    intro t ⟨r, hrv, hrk, hout, hfr, hmem, hpos, hcoins, hhalt, hcost⟩ _ hgt
    have hr : 0 < r := by
      simp only [ev_r, hrv] at hgt; exact_mod_cast hgt
    set t0 := condS inp ω (.r v) t with ht0
    set t1 := outS inp ω (.c 1) t0 with ht1
    set t2 := setS inp ω w (.fl (.div (.r v) (.c 2))) t1 with ht2
    set t3 := outS inp ω (.sub (.r v) (.mul (.c 2) (.r w))) t2 with ht3
    set t4 := setS inp ω v (.r w) t3 with ht4
    have hex : Exec inp ω (.seq (sOut (.c 1)) (.seq (sSet w (.fl (.div (.r v) (.c 2))))
        (.seq (sOut (.sub (.r v) (.mul (.c 2) (.r w)))) (sSet v (.r w))))) t0 t4 :=
      Exec.seq (exec_out _ t0 (by simp)) (Exec.seq (exec_set w _ t1
        (by simp (maxDischargeDepth := 8) [hv']) hw')
        (Exec.seq (exec_out _ t2 (by simp (maxDischargeDepth := 8) [hv', hw']))
          (exec_set v _ t3 (by simp (maxDischargeDepth := 8) [hw']) hv')))
    have e0 : ∀ x < TB, t0.regs x = t.regs x := fun x hx => by
      simp (maxDischargeDepth := 8) [ht0, hv', hx]
    have e1 : ∀ x < TB, t1.regs x = t.regs x := fun x hx => by
      rw [ht1, outS_regs _ _ _ _ (by simp) x hx, e0 x hx]
    have v1 : t1.regs v = r := by rw [e1 v hv', hrv]
    have hfl : ⌊(r : ℚ) / 2⌋ = ((r / 2 : ℕ) : ℤ) := floor_half_nat r
    have w2 : t2.regs w = ((r / 2 : ℕ) : ℚ) := by
      rw [ht2, setS_regs_self inp ω w _ t1 (by simp (maxDischargeDepth := 8) [hv']) hw', ev_fl,
        ev_div, ev_r, ev_c, v1, hfl]
      exact Int.cast_natCast _
    have e2 : ∀ x < TB, x ≠ w → t2.regs x = t1.regs x := fun x hx hxw => by
      simp (maxDischargeDepth := 8) [ht2, hv', hw', hx, hxw]
    have v2 : t2.regs v = r := by rw [e2 v hv' hvw, v1]
    have hbit : (r : ℚ) - 2 * ((r / 2 : ℕ) : ℚ) = ((r % 2 : ℕ) : ℚ) := by
      have := Nat.div_add_mod r 2
      have : (r : ℚ) = 2 * ((r / 2 : ℕ) : ℚ) + ((r % 2 : ℕ) : ℚ) := by exact_mod_cast this.symm
      linarith
    have e3 : ∀ x < TB, t3.regs x = t2.regs x := fun x hx => by
      rw [ht3, outS_regs _ _ _ _ (by simp (maxDischargeDepth := 8) [hv', hw']) x hx]
    have v4 : t4.regs v = ((r / 2 : ℕ) : ℚ) := by
      simp (maxDischargeDepth := 8) [ht4, hv', hw', e3 w hw', w2]
    have e4 : ∀ x < TB, x ≠ v → t4.regs x = t3.regs x := fun x hx hxv => by
      simp (maxDischargeDepth := 8) [ht4, hv', hw', hx, hxv]
    have o3 : t3.out = t2.out ++ [decide (((r % 2 : ℕ) : ℚ) ≠ 0)] := by
      rw [ht3, outS_out _ _ _ _ (by simp (maxDischargeDepth := 8) [hv', hw'])]
      simp only [ev_sub, ev_mul, ev_r, ev_c, v2, w2, hbit]
    have o2 : t2.out = t.out ++ [true] := by
      simp (maxDischargeDepth := 8) [ht2, ht1, ht0, hv', hw']
    have out4 : t4.out = t.out ++ [true, decide (r % 2 = 1)] := by
      rw [ht4, setS_out _ _ _ _ _ (by simp (maxDischargeDepth := 8) [hw']) hv', o3, o2]
      rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h]
    have misc4 : t4.mem = t.mem ∧ t4.inPos = t.inPos ∧ t4.coins = t.coins ∧
        t4.halted = t.halted := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp (maxDischargeDepth := 8) [ht4, ht3, ht2, ht1, ht0, hv', hw']
    -- costs
    have hsr := size_div_two r hr
    have hrk' : Nat.size r ≤ Nat.size k := size_mono hrk
    have sz_r : ratSize (r : ℚ) ≤ W := by have := ratSize_nat_le' r k hrk; omega
    have sz_r2 : ratSize ((r / 2 : ℕ) : ℚ) ≤ W := by
      have := ratSize_nat_le' (r / 2) k (by omega); omega
    have c0 : t0.cost ≤ t.cost + 1 * (2 * W + 6) + W + 1 := by
      have := condS_cost_le inp ω (.r v) t (by simp (maxDischargeDepth := 8) [hv']) W
        (by simp [hrv, sz_r]) (by simp [hrv, sz_r])
      simpa [Ex.nodes] using this
    have c1 : t1.cost ≤ t0.cost + 1 * (2 * W + 6) + 1 := by
      have := outS_cost_le inp ω (.c 1) t0 (by simp) W (by simp [ratSize_one']; omega)
      simpa [Ex.nodes] using this
    have c2 : t2.cost ≤ t1.cost + 5 * (2 * W + 6) := by
      have hdiv : ratSize ((r : ℚ) / 2) ≤ W := by
        have := ratSize_div_le (r : ℚ) 2
        rw [ratSize_two', ratSize_natCast] at this; omega
      have := setS_cost_le inp ω w (.fl (.div (.r v) (.c 2))) t1
        (by simp (maxDischargeDepth := 8) [hv']) hw' W
        (by simp [v1, sz_r, ratSize_two', hdiv]; omega)
      simpa [Ex.nodes] using this
    have c3 : t3.cost ≤ t2.cost + 7 * (2 * W + 6) + 1 := by
      have hmul : ratSize (2 * ((r / 2 : ℕ) : ℚ)) ≤ W := by
        have : 2 * ((r / 2 : ℕ) : ℚ) = ((2 * (r / 2) : ℕ) : ℚ) := by push_cast; ring
        rw [this]; have := ratSize_nat_le' (2 * (r / 2)) k (by omega); omega
      have := outS_cost_le inp ω (.sub (.r v) (.mul (.c 2) (.r w))) t2
        (by simp (maxDischargeDepth := 8) [hv', hw']) W
        (by simp [v2, w2, sz_r, sz_r2, ratSize_two', hmul]; omega)
      simpa [Ex.nodes] using this
    have c4 : t4.cost ≤ t3.cost + 1 * (2 * W + 6) := by
      have := setS_cost_le inp ω v (.r w) t3 (by simp (maxDischargeDepth := 8) [hw']) hv' W
        (by simp [e3 w hw', w2, sz_r2])
      simpa [Ex.nodes] using this
    clear_value t0 t1 t2 t3 t4
    refine ⟨t4, hex, ⟨r / 2, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [jmp_regs _ _ hv, v4]
    · rw [hout, encNat_pos hr, jmp_out, out4]; simp
    · intro x hx hxv hxw
      rw [jmp_regs _ _ hx, e4 x (hTB x hx) hxv, e3 x (hTB x hx), e2 x (hTB x hx) hxw,
        e1 x (hTB x hx)]
      exact hfr x hx hxv hxw
    · rw [jmp_mem, misc4.1, hmem]
    · rw [jmp_inPos, misc4.2.1, hpos]
    · rw [jmp_coins, misc4.2.2.1, hcoins]
    · rw [jmp_halted, misc4.2.2.2, hhalt]
    · rw [jmp_cost']
      rw [hsr] at hcost
      have : (Nat.size (r / 2) + 1) * B = Nat.size (r / 2) * B + B := by ring
      omega
    · simp only [jmp_regs _ _ hv, v4, hrv]
      have h1 : ⌊((r / 2 : ℕ) : ℚ)⌋ = ((r / 2 : ℕ) : ℤ) := Int.floor_natCast _
      have h2 : ⌊((r : ℕ) : ℚ)⌋ = ((r : ℕ) : ℤ) := Int.floor_natCast _
      rw [h1, h2]; simp; omega
  obtain ⟨s0, s1, hloop, ⟨r, hrv, hrk, hout, hfr, hmem, hpos, hcoins, hhalt, hcost⟩, hle, rfl⟩ :=
    while_exec I (fun t => (⌊t.regs v⌋).toNat) (.r v) (by simp (maxDischargeDepth := 8) [hv'])
      _ hbody s hI0 hh
  have hr0 : r = 0 := by
    simp only [ev_r, hrv] at hle; exact_mod_cast (le_antisymm hle (by positivity))
  subst hr0
  set u := condS inp ω (.r v) s0 with hu
  have hwf : (Ex.r v).wf TB := by simp (maxDischargeDepth := 8) [hv']
  have cu : u.cost ≤ s0.cost + 1 * (2 * W + 6) + W + 1 := by
    have := condS_cost_le inp ω (.r v) s0 hwf W (by simp [hrv, ratSize_zero']; omega)
      (by simp [hrv, ratSize_zero']; omega)
    simpa [Ex.nodes] using this
  have cf : (outS inp ω (.c 0) u).cost ≤ u.cost + 1 * (2 * W + 6) + 1 := by
    have := outS_cost_le inp ω (.c 0) u (by simp) W (by simp [ratSize_zero']; omega)
    simpa [Ex.nodes] using this
  refine ⟨outS inp ω (.c 0) u, .seq hloop (exec_out _ u (by simp)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [outS_out _ _ _ _ (by simp), hu, condS_out _ _ _ _ hwf, hout, encNat_zero]; simp
  · intro x hx hxv hxw
    rw [outS_regs _ _ _ _ (by simp) x (hTB x hx), hu, condS_regs _ _ _ _ hwf x (hTB x hx)]
    exact hfr x hx hxv hxw
  · rw [outS_mem _ _ _ _ (by simp), hu, condS_mem _ _ _ _ hwf, hmem]
  · rw [outS_inPos _ _ _ _ (by simp), hu, condS_inPos _ _ _ _ hwf, hpos]
  · rw [outS_coins _ _ _ _ (by simp), hu, condS_coins _ _ _ _ hwf, hcoins]
  · rw [outS_halted _ _ _ _ (by simp), hu, condS_halted _ _ _ _ hwf, hhalt]
  · clear_value u
    simp only [Nat.size_zero, zero_mul, add_zero] at hcost
    have := wrNat_aux (Nat.size k)
    rw [hW] at cu cf
    rw [hB] at hcost
    linarith

/-! ## Euclid's algorithm on rationals -/

theorem floor_natdiv (X Y : ℕ) : ⌊((X : ℚ) / Y)⌋ = ((X / Y : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos Y with h0 | hY
  · subst h0; simp
  rw [Int.floor_eq_iff]
  simp only [Int.cast_natCast]
  have hYq : (0 : ℚ) < Y := by exact_mod_cast hY
  have h3 : ((X / Y : ℕ) : ℚ) * Y ≤ X := by exact_mod_cast Nat.div_mul_le_self X Y
  have h4 : (X : ℚ) < (((X / Y : ℕ) : ℚ) + 1) * Y := by
    have := Nat.lt_div_mul_add (a := X) hY
    exact_mod_cast (by nlinarith [Nat.div_add_mod X Y, Nat.mod_lt X hY] : X < (X / Y + 1) * Y)
  constructor
  · rw [le_div_iff₀ hYq]; exact h3
  · rw [div_lt_iff₀ hYq]; exact h4

theorem ratSize_natdiv (N D : ℕ) : ratSize ((N : ℚ) / D) ≤ Nat.size N + Nat.size D + 4 := by
  have := ratSize_div_le (N : ℚ) D; rw [ratSize_natCast, ratSize_natCast] at this; omega

theorem size_two_mul (a : ℕ) (ha : 0 < a) : Nat.size (2 * a) = Nat.size a + 1 := by
  have := size_div_two (2 * a) (by omega)
  rw [show 2 * a / 2 = a by omega] at this; exact this

theorem size_lt_of_two_mul_le (a b : ℕ) (h : 2 * a ≤ b) (hb : 0 < b) :
    Nat.size a + 1 ≤ Nat.size b := by
  rcases Nat.eq_zero_or_pos a with h0 | ha
  · subst h0; simp; exact Nat.size_pos.mpr hb
  · rw [← size_two_mul a ha]; exact size_mono h

theorem euclid_halve (X Y : ℕ) (hYX : Y < X) (hY : 0 < Y) : 2 * (Y * (X % Y)) ≤ X * Y := by
  have h1 : X % Y < Y := Nat.mod_lt X hY
  have h2 : X % Y ≤ X - Y := by
    rw [Nat.mod_eq_sub_mod hYX.le]; exact Nat.mod_le _ _
  have : 2 * (X % Y) ≤ X := by omega
  nlinarith

theorem gcd_step (X Y : ℕ) : Nat.gcd Y (X % Y) = Nat.gcd X Y := by
  rw [Nat.gcd_comm Y, ← Nat.gcd_rec, Nat.gcd_comm]

/-- Euclid's loop body: `t := x − ⌊x/y⌋ y; x := y; y := t`. -/
def euBody (x y t : ℕ) : St :=
  .seq (sSet t (.sub (.r x) (.mul (.fl (.div (.r x) (.r y))) (.r y))))
    (.seq (sSet x (.r y)) (sSet y (.r t)))

theorem size_max_le (A D : ℕ) : Nat.size (max A D) ≤ Nat.size A + Nat.size D := by
  rcases le_total A D with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

theorem euclid_spec (inp : List Bool) (ω : ℕ → Bool) (x y t : ℕ) (hx : x < 1000) (hy : y < 1000)
    (ht : t < 1000) (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t) (A D : ℕ) (hD : 0 < D)
    (hcop : Nat.gcd A D = 1) (s : State) (hxv : s.regs x = (A : ℚ) / D)
    (hyv : s.regs y = (D : ℚ) / D) (hh : s.halted = false) :
    ∃ s', Exec inp ω (sWhile (.r y) (euBody x y t)) s s' ∧ s'.regs x = 1 / (D : ℚ) ∧
      (∀ r < 1000, r ≠ x → r ≠ y → r ≠ t → s'.regs r = s.regs r) ∧ s'.mem = s.mem ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + (2 + Nat.size A + Nat.size D) * (60 * (Nat.size A + Nat.size D) + 300) := by
  have hTB : ∀ z < 1000, z < TB := fun z hz => by unfold TB; omega
  have hx' := hTB x hx
  have hy' := hTB y hy
  have ht' := hTB t ht
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  set M := max A D with hM
  set S := Nat.size A + Nat.size D with hS
  have hSM : Nat.size M ≤ S := size_max_le A D
  set W := 2 * S + 6 with hW
  set B := 60 * S + 300 with hB
  have hND : ∀ N ≤ M, ratSize ((N : ℚ) / D) ≤ W := by
    intro N hN
    have := ratSize_natdiv N D; have := size_mono hN
    have : Nat.size D ≤ S := by omega
    omega
  have hNN : ∀ N ≤ M, ∀ N' ≤ M, ratSize ((N : ℚ) / N') ≤ W := by
    intro N hN N' hN'
    have := ratSize_natdiv N N'; have := size_mono hN; have := size_mono hN'
    omega
  have hNat : ∀ N ≤ M, ratSize (N : ℚ) ≤ W := by
    intro N hN; rw [ratSize_natCast]; have := size_mono hN; omega
  have hΦ0 : Nat.size (A * D) ≤ S := size_mul_le' A D
  let I : State → Prop := fun u => ∃ X Y i : ℕ, u.regs x = (X : ℚ) / D ∧ u.regs y = (Y : ℚ) / D ∧
    Nat.gcd X Y = 1 ∧ X ≤ M ∧ Y ≤ M ∧
    ((i = 0 ∧ X * Y ≤ A * D) ∨ (0 < i ∧ Y < X ∧ i + Nat.size (X * Y) ≤ 1 + Nat.size (A * D))) ∧
    (∀ r < 1000, r ≠ x → r ≠ y → r ≠ t → u.regs r = s.regs r) ∧ u.mem = s.mem ∧
    u.inPos = s.inPos ∧ u.out = s.out ∧ u.coins = s.coins ∧ u.halted = false ∧
    u.cost ≤ s.cost + i * B
  have hI0 : I s := ⟨A, D, 0, hxv, hyv, hcop, le_max_left _ _, le_max_right _ _, Or.inl ⟨rfl, le_rfl⟩,
    fun _ _ _ _ _ => rfl, rfl, rfl, rfl, rfl, hh, by simp⟩
  have hwfc : (Ex.r y).wf TB := by simp (maxDischargeDepth := 8) [hy']
  have hbody : ∀ u, I u → u.halted = false → 0 < (Ex.r y).ev u →
      ∃ u', Exec inp ω (euBody x y t) (condS inp ω (.r y) u) u' ∧ I (jmp u') ∧
        (fun u => (⌊u.regs y * D⌋).toNat) (jmp u') < (fun u => (⌊u.regs y * D⌋).toNat) u := by
    intro u ⟨X, Y, i, hXv, hYv, hg, hXM, hYM, hcase, hfr, hmem, hpos, hout, hcoins, hhalt, hcost⟩
      _ hgt
    have hY : 0 < Y := by
      simp only [ev_r, hYv] at hgt
      have : (0 : ℚ) < Y := by
        by_contra hc; push_neg at hc
        have : (Y : ℚ) / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc (by positivity)
        linarith
      exact_mod_cast this
    have hYq : (Y : ℚ) ≠ 0 := by exact_mod_cast hY.ne'
    set t0 := condS inp ω (.r y) u with ht0
    set t1 := setS inp ω t (.sub (.r x) (.mul (.fl (.div (.r x) (.r y))) (.r y))) t0 with ht1
    set t2 := setS inp ω x (.r y) t1 with ht2
    set t3 := setS inp ω y (.r t) t2 with ht3
    have wf1 : (Ex.sub (.r x) (.mul (.fl (.div (.r x) (.r y))) (.r y))).wf TB := by
      simp (maxDischargeDepth := 8) [hx', hy']
    have hex : Exec inp ω (euBody x y t) t0 t3 :=
      Exec.seq (exec_set t _ t0 wf1 ht') (Exec.seq (exec_set x _ t1
        (by simp (maxDischargeDepth := 8) [hy']) hx')
        (exec_set y _ t2 (by simp (maxDischargeDepth := 8) [ht']) hy'))
    have e0 : ∀ z < TB, t0.regs z = u.regs z := fun z hz => by
      rw [ht0, condS_regs _ _ _ _ hwfc z hz]
    have hX0 : t0.regs x = (X : ℚ) / D := by rw [e0 x hx', hXv]
    have hY0 : t0.regs y = (Y : ℚ) / D := by rw [e0 y hy', hYv]
    have hq : (X : ℚ) / D / ((Y : ℚ) / D) = (X : ℚ) / Y := by field_simp
    have hprod : ((X / Y : ℕ) : ℚ) * ((Y : ℚ) / D) = (((X / Y) * Y : ℕ) : ℚ) / D := by
      push_cast; ring
    have v1 : t1.regs t = ((X % Y : ℕ) : ℚ) / D := by
      rw [ht1, setS_regs_self inp ω t _ t0 wf1 ht', ev_sub, ev_mul, ev_fl, ev_div, ev_r, ev_r,
        hX0, hY0, hq, floor_natdiv, Int.cast_natCast, hprod]
      have h := Nat.div_add_mod X Y
      have : (X : ℚ) = ((X / Y * Y : ℕ) : ℚ) + ((X % Y : ℕ) : ℚ) := by
        push_cast; rw [mul_comm]; exact_mod_cast h.symm
      rw [this]; field_simp; ring
    have e1 : ∀ z < TB, z ≠ t → t1.regs z = t0.regs z := fun z hz hzt => by
      rw [ht1, setS_regs_ne inp ω t _ t0 wf1 ht' z hz hzt]
    have v2 : t2.regs x = (Y : ℚ) / D := by
      simp (maxDischargeDepth := 8) [ht2, hx', hy']
      rw [e1 y hy' hyt, hY0]
    have e2 : ∀ z < TB, z ≠ x → t2.regs z = t1.regs z := fun z hz hzx => by
      simp (maxDischargeDepth := 8) [ht2, hx', hy', hz, hzx]
    have v3y : t3.regs y = ((X % Y : ℕ) : ℚ) / D := by
      simp (maxDischargeDepth := 8) [ht3, hy', ht']
      rw [e2 t ht' (Ne.symm hxt), v1]
    have e3 : ∀ z < TB, z ≠ y → t3.regs z = t2.regs z := fun z hz hzy => by
      simp (maxDischargeDepth := 8) [ht3, ht', hy', hz, hzy]
    have v3x : t3.regs x = (Y : ℚ) / D := by rw [e3 x hx' hxy, v2]
    have misc : t3.mem = u.mem ∧ t3.inPos = u.inPos ∧ t3.out = u.out ∧ t3.coins = u.coins ∧
        t3.halted = u.halted := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (maxDischargeDepth := 8) [ht3, ht2, ht1, ht0, hx', hy', ht', wf1]
    -- costs
    have hmodM : X % Y ≤ M := le_trans (Nat.mod_le _ _) hXM
    have c0 : t0.cost ≤ u.cost + 1 * (2 * W + 6) + W + 1 := by
      have := condS_cost_le inp ω (.r y) u hwfc W (by simp [hYv, hND Y hYM])
        (by simp [hYv, hND Y hYM])
      simpa [Ex.nodes] using this
    have c1 : t1.cost ≤ t0.cost + 11 * (2 * W + 6) := by
      have hdq : X / Y * Y ≤ M := le_trans (Nat.div_mul_le_self X Y) hXM
      have hdv : X / Y ≤ M := le_trans (Nat.div_le_self X Y) hXM
      have := setS_cost_le inp ω t _ t0 wf1 ht' W (by
        simp only [SzLe_sub, SzLe_mul, SzLe_fl, SzLe_div, SzLe_r, ev_r, ev_div, ev_fl, ev_mul,
          hX0, hY0, hq, floor_natdiv, Int.cast_natCast, hprod]
        exact ⟨hND X hXM, ⟨⟨⟨hND X hXM, hND Y hYM, hND X hXM, hND Y hYM⟩, hNN X hXM Y hYM⟩,
          hND Y hYM, hNat _ hdv, hND Y hYM⟩, hND X hXM, hND _ hdq⟩)
      simpa [Ex.nodes] using this
    have c2 : t2.cost ≤ t1.cost + 1 * (2 * W + 6) := by
      have := setS_cost_le inp ω x (.r y) t1 (by simp (maxDischargeDepth := 8) [hy']) hx' W
        (by simp only [SzLe_r]; rw [e1 y hy' hyt, hY0]; exact hND Y hYM)
      simpa [Ex.nodes] using this
    have c3 : t3.cost ≤ t2.cost + 1 * (2 * W + 6) := by
      have := setS_cost_le inp ω y (.r t) t2 (by simp (maxDischargeDepth := 8) [ht']) hy' W
        (by simp only [SzLe_r]; rw [e2 t ht' (Ne.symm hxt), v1]; exact hND _ hmodM)
      simpa [Ex.nodes] using this
    clear_value t0 t1 t2 t3
    refine ⟨t3, hex, ⟨Y, X % Y, i + 1, ?_, ?_, ?_, hYM, hmodM, Or.inr ⟨by omega, Nat.mod_lt _ hY, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [jmp_regs _ _ hx, v3x]
    · rw [jmp_regs _ _ hy, v3y]
    · rw [gcd_step, hg]
    · rcases hcase with ⟨hi0, hle⟩ | ⟨hi, hYX, hsz⟩
      · subst hi0
        have : Y * (X % Y) ≤ A * D :=
          le_trans (by rw [mul_comm X Y]; exact Nat.mul_le_mul_left _ (Nat.mod_le _ _)) hle
        have := size_mono this; omega
      · have h2 := euclid_halve X Y hYX hY
        have hpos : 0 < X * Y := Nat.mul_pos (by omega) hY
        have := size_lt_of_two_mul_le _ _ h2 hpos
        omega
    · intro r hr hrx hry hrt
      rw [jmp_regs _ _ hr, e3 r (hTB r hr) hry, e2 r (hTB r hr) hrx, e1 r (hTB r hr) hrt,
        e0 r (hTB r hr)]
      exact hfr r hr hrx hry hrt
    · rw [jmp_mem, misc.1, hmem]
    · rw [jmp_inPos, misc.2.1, hpos]
    · rw [jmp_out, misc.2.2.1, hout]
    · rw [jmp_coins, misc.2.2.2.1, hcoins]
    · rw [jmp_halted, misc.2.2.2.2, hhalt]
    · rw [jmp_cost']
      have : (i + 1) * B = i * B + B := by ring
      omega
    · simp only [jmp_regs _ _ hy, v3y, hYv]
      rw [div_mul_cancel₀ _ hDq, div_mul_cancel₀ _ hDq, Int.floor_natCast, Int.floor_natCast]
      simp only [Int.toNat_natCast]
      exact Nat.mod_lt _ hY
  obtain ⟨u, u', hloop, ⟨X, Y, i, hXv, hYv, hg, hXM, hYM, hcase, hfr, hmem, hpos, hout, hcoins,
    hhalt, hcost⟩, hle, rfl⟩ :=
    while_exec I (fun u => (⌊u.regs y * D⌋).toNat) (.r y) hwfc _ hbody s hI0 hh
  have hY0 : Y = 0 := by
    simp only [ev_r, hYv] at hle
    have : (Y : ℚ) ≤ 0 := by
      have h := mul_le_mul_of_nonneg_right hle (show (0 : ℚ) ≤ D by positivity)
      rwa [div_mul_cancel₀ _ hDq, zero_mul] at h
    exact_mod_cast le_antisymm this (by positivity)
  subst hY0
  have hX1 : X = 1 := by simpa using hg
  subst hX1
  have hi : i ≤ 1 + S := by
    rcases hcase with ⟨hi0, _⟩ | ⟨_, _, hsz⟩
    · omega
    · omega
  have cu : (condS inp ω (.r y) u).cost ≤ u.cost + 1 * (2 * W + 6) + W + 1 := by
    have := condS_cost_le inp ω (.r y) u hwfc W (by simp [hYv]; have := hND 0 (by omega); simpa using this)
      (by simp [hYv]; have := hND 0 (by omega); simpa using this)
    simpa [Ex.nodes] using this
  refine ⟨_, hloop, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [condS_regs _ _ _ _ hwfc x hx', hXv]; simp
  · intro r hr hrx hry hrt
    rw [condS_regs _ _ _ _ hwfc r (hTB r hr)]; exact hfr r hr hrx hry hrt
  · rw [condS_mem _ _ _ _ hwfc, hmem]
  · rw [condS_inPos _ _ _ _ hwfc, hpos]
  · rw [condS_out _ _ _ _ hwfc, hout]
  · rw [condS_coins _ _ _ _ hwfc, hcoins]
  · rw [condS_halted _ _ _ _ hwfc, hhalt]
  · have h1 : i * B ≤ (1 + S) * B := Nat.mul_le_mul_right _ hi
    have h2 : (2 + Nat.size A + Nat.size D) * (60 * (Nat.size A + Nat.size D) + 300) =
        (1 + S) * B + B := by rw [hB, hS]; ring
    rw [h2]
    omega

/-! ## Writing a rational -/

/-- Output the sign bit of `r[u]` and put `|r[u]|` in `a`. -/
def wrSign (u a : ℕ) : St :=
  sIf (.sub (.c 0) (.r u)) (.seq (sOut (.c 0)) (sSet a (.r u)))
    (.seq (sOut (.c 1)) (sSet a (.sub (.c 0) (.r u))))

theorem wrSign_spec (inp : List Bool) (ω : ℕ → Bool) (u a : ℕ) (hu : u < 1000) (ha : a < 1000)
    (hua : u ≠ a) (q : ℚ) (s : State) (hq : s.regs u = q) (hh : s.halted = false) :
    ∃ s', Exec inp ω (wrSign u a) s s' ∧ s'.regs a = |q| ∧
      s'.out = s.out ++ [decide (q < 0)] ∧
      (∀ r < 1000, r ≠ a → s'.regs r = s.regs r) ∧ s'.mem = s.mem ∧
      s'.inPos = s.inPos ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 20 * ratSize q + 140 := by
  have hTB : ∀ z < 1000, z < TB := fun z hz => by unfold TB; omega
  have hu' := hTB u hu
  have ha' := hTB a ha
  set W := ratSize q + 4 with hW
  have we : (Ex.sub (.c 0) (.r u)).wf TB := by simp (maxDischargeDepth := 8) [hu']
  set c0 := condS inp ω (.sub (.c 0) (.r u)) s with hc0
  have e0 : ∀ z < TB, c0.regs z = s.regs z := fun z hz => by rw [hc0, condS_regs _ _ _ _ we z hz]
  have cc0 : c0.cost ≤ s.cost + 4 * (2 * W + 6) + W + 1 := by
    have := condS_cost_le inp ω _ s we W (by simp [hq, ratSize_zero', ratSize_neg]; omega)
      (by simp [hq, ratSize_neg]; omega)
    simpa [Ex.nodes] using this
  have mc0 : c0.mem = s.mem ∧ c0.inPos = s.inPos ∧ c0.out = s.out ∧ c0.coins = s.coins ∧
      c0.halted = s.halted := by
    rw [hc0]; exact ⟨condS_mem _ _ _ _ we, condS_inPos _ _ _ _ we, condS_out _ _ _ _ we,
      condS_coins _ _ _ _ we, condS_halted _ _ _ _ we⟩
  have hqu : c0.regs u = q := by rw [e0 u hu', hq]
  clear_value c0
  rcases le_or_gt ((Ex.sub (.c 0) (.r u)).ev s) 0 with hle | hgt
  · have hq0 : 0 ≤ q := by simp [hq] at hle; linarith
    set c1 := outS inp ω (.c 0) c0 with hc1
    set c2 := setS inp ω a (.r u) c1 with hc2
    have ex : Exec inp ω (wrSign u a) s c2 := by
      apply exec_if_le _ we _ _ s c2 hle
      rw [← hc0]
      exact Exec.seq (exec_out _ c0 (by simp)) (exec_set a _ c1 (by simp (maxDischargeDepth := 8) [hu']) ha')
    have cc1 : c1.cost ≤ c0.cost + 1 * (2 * W + 6) + 1 := by
      have := outS_cost_le inp ω (.c 0) c0 (by simp) W (by simp [ratSize_zero']; omega)
      simpa [Ex.nodes] using this
    have cc2 : c2.cost ≤ c1.cost + 1 * (2 * W + 6) := by
      have := setS_cost_le inp ω a (.r u) c1 (by simp (maxDischargeDepth := 8) [hu']) ha' W
        (by simp [hc1, hu', hqu]; omega)
      simpa [Ex.nodes] using this
    clear_value c1 c2
    refine ⟨c2, ex, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', hqu, abs_of_nonneg hq0]
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', mc0.2.2.1, not_lt.mpr hq0]
    · intro r hr hra
      simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', hTB r hr, hra, e0 r (hTB r hr)]
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', mc0.1]
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', mc0.2.1]
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', mc0.2.2.2.1]
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', mc0.2.2.2.2, hh]
    · omega
  · have hq0 : q < 0 := by simp [hq] at hgt; linarith
    set c1 := outS inp ω (.c 1) c0 with hc1
    set c2 := setS inp ω a (.sub (.c 0) (.r u)) c1 with hc2
    have ex : Exec inp ω (wrSign u a) s (jmp c2) := by
      apply exec_if_gt _ we _ _ s c2 hgt
      rw [← hc0]
      exact Exec.seq (exec_out _ c0 (by simp)) (exec_set a _ c1 we ha')
    have cc1 : c1.cost ≤ c0.cost + 1 * (2 * W + 6) + 1 := by
      have := outS_cost_le inp ω (.c 1) c0 (by simp) W (by simp [ratSize_one']; omega)
      simpa [Ex.nodes] using this
    have cc2 : c2.cost ≤ c1.cost + 4 * (2 * W + 6) := by
      have := setS_cost_le inp ω a _ c1 we ha' W
        (by simp [hc1, hu', hqu, ratSize_zero', ratSize_neg]; omega)
      simpa [Ex.nodes] using this
    clear_value c1 c2
    refine ⟨jmp c2, ex, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [jmp_regs _ _ ha]
      simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', hqu, abs_of_neg hq0]
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', mc0.2.2.1, hq0]
    · intro r hr hra
      rw [jmp_regs _ _ hr]
      simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', hTB r hr, hra, e0 r (hTB r hr)]
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', mc0.1]
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', mc0.2.1]
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', mc0.2.2.2.1]
    · simp (maxDischargeDepth := 8) [hc2, hc1, hu', ha', mc0.2.2.2.2, hh]
    · rw [jmp_cost']; omega

/-- Output `encRat q` for the rational `q` in register `u` (scratch `a x y t w`). -/
def wrRat (u a x y t w : ℕ) : St :=
  .seq (wrSign u a) (.seq (sSet x (.r a)) (.seq (sSet y (.c 1)) (.seq (sWhile (.r y) (euBody x y t))
    (.seq (sSet y (.div (.c 1) (.r x))) (.seq (sSet a (.mul (.r a) (.r y)))
      (.seq (wrNat a w) (wrNat y w)))))))

theorem ratSize_abs (q : ℚ) : ratSize |q| = ratSize q := by
  rcases abs_cases q with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]; rw [ratSize_neg]

theorem abs_eq_natAbs_div (q : ℚ) : |q| = (q.num.natAbs : ℚ) / q.den := by
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  rw [Nat.cast_natAbs, Int.cast_abs, eq_div_iff hd]
  have h := Rat.mul_den_eq_num q
  rw [← h, abs_mul, abs_of_pos (show (0 : ℚ) < q.den by exact_mod_cast q.den_pos)]

theorem wrRat_aux (a b : ℕ) :
    20 * (a + b + 1) + 140 + (2 * (a + b + 1) + 6) + 12 + (2 + a + b) * (60 * (a + b) + 300) +
      4 * (2 * (a + b + 1 + 4) + 6) + 4 * (2 * (a + b + 1 + 4) + 6) + 400 * (a + 1) ^ 2 +
      400 * (b + 1) ^ 2 ≤ 1000 * (a + b + 1 + 1) ^ 2 := by nlinarith

theorem wrRat_spec (inp : List Bool) (ω : ℕ → Bool) (u a x y t w : ℕ) (hu : u < 1000)
    (ha : a < 1000) (hx : x < 1000) (hy : y < 1000) (ht : t < 1000) (hw : w < 1000)
    (hua : u ≠ a) (hux : u ≠ x) (huy : u ≠ y) (hut : u ≠ t) (huw : u ≠ w) (hax : a ≠ x)
    (hay : a ≠ y) (hat : a ≠ t) (haw : a ≠ w) (hxy : x ≠ y) (hxt : x ≠ t) (hxw : x ≠ w)
    (hyt : y ≠ t) (hyw : y ≠ w) (htw : t ≠ w) (q : ℚ) (s : State) (hq : s.regs u = q)
    (hh : s.halted = false) :
    ∃ s', Exec inp ω (wrRat u a x y t w) s s' ∧ s'.out = s.out ++ encRat q ∧
      (∀ r < 1000, r ≠ a → r ≠ x → r ≠ y → r ≠ t → r ≠ w → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inPos = s.inPos ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 1000 * (ratSize q + 1) ^ 2 := by
  have hTB : ∀ z < 1000, z < TB := fun z hz => by unfold TB; omega
  have ha' := hTB a ha
  have hx' := hTB x hx
  have hy' := hTB y hy
  set A := q.num.natAbs with hA
  set D := q.den with hD
  have hDpos : 0 < D := q.den_pos
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have hS : ratSize q = Nat.size A + Nat.size D + 1 := rfl
  set W := ratSize q + 4 with hW
  -- 1. sign
  obtain ⟨s1, ex1, a1, o1, f1, m1, p1, k1, h1, c1⟩ := wrSign_spec inp ω u a hu ha hua q s hq hh
  -- 2. x := a
  set s2 := setS inp ω x (.r a) s1 with hs2
  have wf2 : (Ex.r a).wf TB := by simp (maxDischargeDepth := 8) [ha']
  have c2 : s2.cost ≤ s1.cost + 1 * (2 * ratSize q + 6) := by
    have := setS_cost_le inp ω x (.r a) s1 wf2 hx' (ratSize q) (by simp [a1, ratSize_abs])
    simpa [Ex.nodes] using this
  -- 3. y := 1
  set s3 := setS inp ω y (.c 1) s2 with hs3
  have c3 : s3.cost ≤ s2.cost + 12 := by
    rw [hs3, setS_cost _ _ _ _ _ (by simp) hy']; simp [Ex.cost, ratSize_one']
  have x3 : s3.regs x = (A : ℚ) / D := by
    simp (maxDischargeDepth := 8) [hs3, hs2, hx', hy', ha', hxy, a1]
    exact abs_eq_natAbs_div q
  have y3 : s3.regs y = (D : ℚ) / D := by
    simp (maxDischargeDepth := 8) [hs3, hy']; exact (div_self hDq).symm
  have hh3 : s3.halted = false := by simp (maxDischargeDepth := 8) [hs3, hs2, hx', hy', ha', h1]
  -- 4. Euclid
  have hcop : Nat.gcd A D = 1 := q.reduced
  obtain ⟨s4, ex4, x4, f4, m4, p4, o4, k4, h4, c4⟩ :=
    euclid_spec inp ω x y t hx hy ht hxy hxt hyt A D hDpos hcop s3 x3 y3 hh3
  -- 5. y := 1 / x
  set s5 := setS inp ω y (.div (.c 1) (.r x)) s4 with hs5
  have wf5 : (Ex.div (.c 1) (.r x)).wf TB := by simp (maxDischargeDepth := 8) [hx']
  have hinv : ratSize (1 / (D : ℚ)) ≤ W := by
    rw [one_div]; have := ratSize_inv_le (D : ℚ); rw [ratSize_natCast] at this; omega
  have c5 : s5.cost ≤ s4.cost + 4 * (2 * W + 6) := by
    have hinv' : ratSize ((D : ℚ)⁻¹) ≤ W := by rw [← one_div]; exact hinv
    have := setS_cost_le inp ω y _ s4 wf5 hy' W (by simp [x4, ratSize_one', hinv, hinv']; omega)
    simpa [Ex.nodes] using this
  have y5 : s5.regs y = (D : ℚ) := by
    simp (maxDischargeDepth := 8) [hs5, hy', hx', x4]
  -- 6. a := a * y
  have a4 : s4.regs a = |q| := by
    rw [f4 a ha hax hay hat]
    simp (maxDischargeDepth := 8) [hs3, hs2, hx', hy', ha', hax, hay, a1]
  set s6 := setS inp ω a (.mul (.r a) (.r y)) s5 with hs6
  have wf6 : (Ex.mul (.r a) (.r y)).wf TB := by simp (maxDischargeDepth := 8) [ha', hy']
  have a5 : s5.regs a = |q| := by
    simp (maxDischargeDepth := 8) [hs5, hy', hx', ha', hay, a4]
  have c6 : s6.cost ≤ s5.cost + 4 * (2 * W + 6) := by
    have hDs : ratSize (D : ℚ) ≤ W := by rw [ratSize_natCast]; omega
    have := setS_cost_le inp ω a _ s5 wf6 ha' W (by simp [a5, y5, ratSize_abs, hDs]; omega)
    simpa [Ex.nodes] using this
  have a6 : s6.regs a = (A : ℚ) := by
    simp (maxDischargeDepth := 8) [hs6, ha', hy', a5, y5]
    rw [abs_eq_natAbs_div q]; field_simp; rw [hA, hD]; ring
  have y6 : s6.regs y = (D : ℚ) := by
    simp (maxDischargeDepth := 8) [hs6, ha', hy', hay.symm, y5]
  have hh6 : s6.halted = false := by
    simp (maxDischargeDepth := 8) [hs6, hs5, ha', hy', hx', h4]
  -- 7. write num
  obtain ⟨s7, ex7, o7, f7, m7, p7, k7, h7, c7⟩ :=
    wrNat_spec inp ω a w ha hw haw A s6 a6 hh6
  -- 8. write den
  have y7 : s7.regs y = (D : ℚ) := by rw [f7 y hy (Ne.symm hay) hyw, y6]
  obtain ⟨s8, ex8, o8, f8, m8, p8, k8, h8, c8⟩ :=
    wrNat_spec inp ω y w hy hw hyw D s7 y7 h7
  have ex : Exec inp ω (wrRat u a x y t w) s s8 :=
    Exec.seq ex1 (Exec.seq (exec_set x _ s1 wf2 hx') (Exec.seq (exec_set y _ s2 (by simp) hy')
      (Exec.seq ex4 (Exec.seq (exec_set y _ s4 wf5 hy') (Exec.seq (exec_set a _ s5 wf6 ha')
        (Exec.seq ex7 ex8))))))
  have hm6 : s6.mem = s4.mem ∧ s6.inPos = s4.inPos ∧ s6.out = s4.out ∧ s6.coins = s4.coins := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (maxDischargeDepth := 8) [hs6, hs5, ha', hy', hx']
  have hm3 : s3.mem = s1.mem ∧ s3.inPos = s1.inPos ∧ s3.out = s1.out ∧ s3.coins = s1.coins := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (maxDischargeDepth := 8) [hs3, hs2, ha', hy', hx']
  refine ⟨s8, ex, ?_, ?_, ?_, ?_, ?_, h8, ?_⟩
  · rw [o8, o7, hm6.2.2.1, o4, hm3.2.2.1, o1]
    simp only [encRat, encInt, List.append_assoc, List.cons_append, List.nil_append]
    have : decide (q < 0) = decide (q.num < 0) := by simp [Rat.num_neg]
    rw [this]
  · intro r hr hra hrx hry hrt hrw
    rw [f8 r hr hry hrw, f7 r hr hra hrw]
    simp (maxDischargeDepth := 8) [hs6, hs5, ha', hy', hx', hTB r hr, hra, hry]
    rw [f4 r hr hrx hry hrt]
    simp (maxDischargeDepth := 8) [hs3, hs2, ha', hy', hx', hTB r hr, hrx, hry]
    exact f1 r hr hra
  · rw [m8, m7, hm6.1, m4, hm3.1, m1]
  · rw [p8, p7, hm6.2.1, p4, hm3.2.1, p1]
  · rw [k8, k7, hm6.2.2.2, k4, hm3.2.2.2, k1]
  · have hsA : Nat.size A ≤ Nat.size A := le_rfl
    clear_value s2 s3 s5 s6
    rw [hS] at c1 c2 hW ⊢
    rw [hW] at c5 c6 hinv
    have := wrRat_aux (Nat.size A) (Nat.size D)
    linarith

/-! ## Decoding -/

theorem encNat_prefix (a b : ℕ) (l l' : List Bool) (h : encNat a ++ l = encNat b ++ l') :
    a = b ∧ l = l' := by
  induction a using Nat.strong_induction_on generalizing b l l' with
  | _ a ih =>
    rcases Nat.eq_zero_or_pos a with ha | ha <;> rcases Nat.eq_zero_or_pos b with hb | hb
    · subst ha; subst hb; simpa [encNat_zero] using h
    · subst ha; rw [encNat_zero, encNat_pos hb] at h; simp at h
    · subst hb; rw [encNat_zero, encNat_pos ha] at h; simp at h
    · rw [encNat_pos ha, encNat_pos hb] at h
      simp only [List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hbit, hrest⟩ := h
      obtain ⟨h1, h2⟩ := ih (a / 2) (by omega) (b / 2) l l' hrest
      refine ⟨?_, h2⟩
      have : a % 2 = b % 2 := by
        rcases Nat.mod_two_eq_zero_or_one a with h3 | h3 <;>
        rcases Nat.mod_two_eq_zero_or_one b with h4 | h4 <;> simp_all
      omega

theorem encInt_prefix (a b : ℤ) (l l' : List Bool) (h : encInt a ++ l = encInt b ++ l') :
    a = b ∧ l = l' := by
  unfold encInt at h
  simp only [List.cons_append, List.cons.injEq] at h
  obtain ⟨hs, hr⟩ := h
  obtain ⟨h1, h2⟩ := encNat_prefix _ _ _ _ hr
  refine ⟨?_, h2⟩
  rcases Int.natAbs_eq_natAbs_iff.mp h1 with h3 | h3
  · exact h3
  · have : (a < 0 ↔ b < 0) := by simpa using hs
    omega

theorem encRat_prefix (a b : ℚ) (l l' : List Bool) (h : encRat a ++ l = encRat b ++ l') :
    a = b ∧ l = l' := by
  unfold encRat at h
  simp only [List.append_assoc] at h
  obtain ⟨h1, h2⟩ := encInt_prefix _ _ _ _ h
  obtain ⟨h3, h4⟩ := encNat_prefix _ _ _ _ h2
  exact ⟨Rat.ext h1 h3, h4⟩

theorem encRats_inj (l l' : List ℚ) (hl : l.length = l'.length) (h : encRats l = encRats l') :
    l = l' := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons q l ih => cases l' with
    | nil => simp at hl
    | cons q' l' =>
      simp only [encRats, List.flatMap_cons] at h
      obtain ⟨h1, h2⟩ := encRat_prefix _ _ _ _ h
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      rw [h1, ih l' hl h2]

theorem decodeAlloc_enc (n : ℕ) (x : Fin n → ℚ) :
    decodeAlloc n (encRats (List.ofFn x)) = some x := by
  unfold decodeAlloc
  have hex : ∃ y : Fin n → ℚ, encRats (List.ofFn y) = encRats (List.ofFn x) := ⟨x, rfl⟩
  rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  have := encRats_inj _ _ (by simp) hs
  congr 1
  exact List.ofFn_injective this

end RamKit

end

-- ===== Solutions.Work.RamWhile =====
section
open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-- Counted while rule: an indexed invariant `I k`, at most `n0` iterations, each iteration
(condition, body, jump) costs at most `Bd`, and so does the final condition test. -/
theorem while_cnt {inp : List Bool} {ω : ℕ → Bool} (I : ℕ → State → Prop) (e : Ex)
    (he : e.wf TB) (body : St) (Bd n0 : ℕ)
    (hstep : ∀ k s, I k s → s.halted = false → 0 < e.ev s → k < n0 ∧
      ∃ s', Exec inp ω body (condS inp ω e s) s' ∧ I (k + 1) (jmp s') ∧
        (jmp s').cost ≤ s.cost + Bd)
    (hfin : ∀ k s, I k s → (condS inp ω e s).cost ≤ s.cost + Bd)
    (s : State) (hs : I 0 s) (hh : s.halted = false) :
    ∃ k s0, k ≤ n0 ∧ Exec inp ω (sWhile e body) s (condS inp ω e s0) ∧ I k s0 ∧
      e.ev s0 ≤ 0 ∧ (condS inp ω e s0).cost ≤ s.cost + (k + 1) * Bd := by
  suffices H : ∀ f k t, n0 - k = f → k ≤ n0 → I k t → t.halted = false →
      ∃ k' s0, k ≤ k' ∧ k' ≤ n0 ∧ Exec inp ω (sWhile e body) t (condS inp ω e s0) ∧ I k' s0 ∧
        e.ev s0 ≤ 0 ∧ (condS inp ω e s0).cost ≤ t.cost + (k' - k + 1) * Bd by
    obtain ⟨k', s0, -, h1, h2, h3, h4, h5⟩ := H _ 0 s rfl (Nat.zero_le _) hs hh
    exact ⟨k', s0, h1, h2, h3, h4, by simpa using h5⟩
  intro f
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    intro k t hf hk hI hh
    obtain ⟨pa, va, sa, _⟩ := condS_spec inp ω e t he
    rcases le_or_gt (e.ev t) 0 with hle | hgt
    · exact ⟨k, t, le_rfl, hk, .wh_done pa (by rw [va]; exact hle), hI, hle,
        by have := hfin k t hI; simp only [Nat.sub_self, zero_add, one_mul]; exact this⟩
    · obtain ⟨hkn, t', ex, hI', hc'⟩ := hstep k t hI hh hgt
      have hh' : (jmp t').halted = false := by
        simp only [jmp]; rw [ex.halted, sa.halted]; exact hh
      obtain ⟨k', s0, hk1, hk2, ex2, hI2, hle2, hc2⟩ :=
        ih (n0 - (k + 1)) (by omega) (k + 1) (jmp t') rfl (by omega) hI' hh'
      refine ⟨k', s0, by omega, hk2, .wh_step pa (by rw [va]; exact hgt) ex ex2, hI2, hle2, ?_⟩
      have : (k' - k + 1) * Bd = (k' - (k + 1) + 1) * Bd + Bd := by
        rw [show k' - k + 1 = (k' - (k + 1) + 1) + 1 by omega, add_mul, one_mul]
      omega

end RamKit

end

-- ===== Solutions.Work.RamPow =====
section
open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

theorem zpow_two_le_iff (a b : ℤ) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b ↔ a ≤ b :=
  zpow_le_zpow_iff_right₀ (by norm_num)

theorem zpow_two_lt_iff (a b : ℤ) : (2 : ℚ) ^ a < (2 : ℚ) ^ b ↔ a < b :=
  zpow_lt_zpow_iff_right₀ (by norm_num)

theorem log_le_self (q : ℚ) (hq : 0 < q) : (2 : ℚ) ^ Int.log 2 q ≤ q :=
  Int.zpow_log_le_self (by norm_num) hq

theorem lt_log_succ (q : ℚ) (hq : 0 < q) : q < (2 : ℚ) ^ (Int.log 2 q + 1) :=
  Int.lt_zpow_succ_log_self (by norm_num) q

theorem log_eq_of (q : ℚ) (hq : 0 < q) (y : ℤ) (h1 : (2 : ℚ) ^ y ≤ q)
    (h2 : q < (2 : ℚ) ^ (y + 1)) : Int.log 2 q = y := by
  have a1 : y ≤ Int.log 2 q := by
    by_contra h; push_neg at h
    have := lt_log_succ q hq
    have : (2 : ℚ) ^ (Int.log 2 q + 1) ≤ (2 : ℚ) ^ y := (zpow_two_le_iff _ _).mpr (by omega)
    linarith
  have a2 : Int.log 2 q ≤ y := by
    by_contra h; push_neg at h
    have := log_le_self q hq
    have : (2 : ℚ) ^ (y + 1) ≤ (2 : ℚ) ^ Int.log 2 q := (zpow_two_le_iff _ _).mpr (by omega)
    linarith
  omega

/-- `|log₂ q| ≤ ratSize q`. -/
theorem log_natAbs_le (q : ℚ) (hq : 0 < q) : (Int.log 2 q).natAbs + 1 ≤ ratSize q := by
  set L := Int.log 2 q with hL
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  have hden := q.den_pos
  unfold ratSize
  rcases le_or_gt 0 L with h0 | h0
  · -- 2^L ≤ q ≤ num < 2^(size num)
    have h1 := log_le_self q hq
    have hqn : q ≤ (q.num.natAbs : ℚ) := by
      have : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
      have e : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hnum)]
      rw [e, this]
      have : (1 : ℚ) ≤ q.den := by exact_mod_cast hden
      nlinarith
    have h3 : ((q.num.natAbs : ℕ) : ℚ) < (2 : ℚ) ^ (Nat.size q.num.natAbs : ℤ) := by
      rw [zpow_natCast]; exact_mod_cast Nat.lt_size_self _
    have := (zpow_two_lt_iff _ _).mp (lt_of_le_of_lt (h1.trans hqn) h3)
    omega
  · -- 2^(-size den) < 1/den ≤ q < 2^(L+1)
    have h1 := lt_log_succ q hq
    have hq1 : (1 : ℚ) / q.den ≤ q := by
      rw [div_le_iff₀ (by exact_mod_cast hden)]
      have : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
      rw [← this]; exact_mod_cast hnum
    have h3 : (2 : ℚ) ^ (-(Nat.size q.den : ℤ)) < 1 / q.den := by
      rw [zpow_neg, zpow_natCast, one_div]
      apply inv_strictAnti₀ (by exact_mod_cast hden)
      exact_mod_cast Nat.lt_size_self _
    have := (zpow_two_lt_iff _ _).mp (lt_of_lt_of_le h3 hq1 |>.trans h1)
    omega

/-- `r := 2^⌊log₂ x⌋` (`x > 0` in register `x`). -/
def rpow (x r : ℕ) : St :=
  .seq (sSet r (.c 1)) (.seq (sWhile (.sub (.r r) (.r x)) (sSet r (.div (.r r) (.c 2))))
    (sWhile (.fl (.div (.r x) (.mul (.c 2) (.r r)))) (sSet r (.mul (.c 2) (.r r)))))

end RamKit

namespace RamKit

/-- Frame of `rpow`: everything except register `r` is unchanged and the machine runs. -/
def FrR (r : ℕ) (s t : State) : Prop :=
  (∀ k < 1000, k ≠ r → t.regs k = s.regs k) ∧ t.mem = s.mem ∧ t.inPos = s.inPos ∧
    t.out = s.out ∧ t.coins = s.coins ∧ t.halted = false

theorem FrR_set (r : ℕ) (hr : r < 1000) (e : Ex) (he : e.wf TB) (inp : List Bool)
    (ω : ℕ → Bool) (s t : State) (h : FrR r s t) : FrR r s (setS inp ω r e t) := by
  obtain ⟨_, _, fr, m, p, o, c, hl, _⟩ := setS_spec inp ω r e t he (by unfold TB; omega)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨fun k hk hkr => (fr k (by unfold TB; omega) hkr).trans (h1 k hk hkr),
    m.trans h2, p.trans h3, o.trans h4, c.trans h5, hl.trans h6⟩

theorem FrR_cond (r : ℕ) (e : Ex) (he : e.wf TB) (inp : List Bool) (ω : ℕ → Bool)
    (s t : State) (h : FrR r s t) : FrR r s (condS inp ω e t) := by
  obtain ⟨_, _, sa, _⟩ := condS_spec inp ω e t he
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨fun k hk hkr => (sa.regs k (by unfold TB; omega)).trans (h1 k hk hkr),
    sa.mem.trans h2, sa.inPos.trans h3, sa.out.trans h4, sa.coins.trans h5, sa.halted.trans h6⟩

theorem FrR_jmp (r : ℕ) (s t : State) (h : FrR r s t) : FrR r s (jmp t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨fun k hk hkr => (jmp_regs t k hk).trans (h1 k hk hkr), h2, h3, h4, h5, h6⟩

theorem size_two' : Nat.size 2 = 2 := by
  have := Nat.size_pow (n := 1); simpa using this

theorem ratSize_two : ratSize (2 : ℚ) = 4 := by
  have := ratSize_nat 2; rw [size_two'] at this; exact_mod_cast this

theorem ratSize_zpow_le (z : ℤ) (B : ℕ) (h : z.natAbs ≤ B) : ratSize ((2 : ℚ) ^ z) ≤ B + 3 := by
  rw [ratSize_two_zpow]; omega

theorem aux_rpow (rs k1 k2 Bd : ℕ) (h1 : k1 ≤ rs) (h2 : k2 ≤ 2 * rs)
    (hBd : Bd = 25 * (4 * rs + 20) + 79) :
    4 + (k1 + 1) * Bd + (k2 + 1) * Bd ≤ 2000 * (rs + 1) ^ 2 := by
  subst hBd
  have := Nat.mul_le_mul_right (25 * (4 * rs + 20) + 79) (show k1 + 1 ≤ rs + 1 by omega)
  have := Nat.mul_le_mul_right (25 * (4 * rs + 20) + 79) (show k2 + 1 ≤ 2 * rs + 1 by omega)
  nlinarith

theorem rpow_spec (inp : List Bool) (ω : ℕ → Bool) (x r : ℕ) (hx : x < 1000) (hr : r < 1000)
    (hxr : x ≠ r) (q : ℚ) (hq : 0 < q) (s : State) (hsx : s.regs x = q)
    (hh : s.halted = false) :
    ∃ s', Exec inp ω (rpow x r) s s' ∧ s'.regs r = (2 : ℚ) ^ Int.log 2 q ∧ FrR r s s' ∧
      s'.cost ≤ s.cost + 2000 * (ratSize q + 1) ^ 2 := by
  have hTB : ∀ y < 1000, y < TB := fun y hy => by unfold TB; omega
  set L := Int.log 2 q with hL
  set rs := ratSize q with hrs
  have hLb := log_natAbs_le q hq
  rw [← hL, ← hrs] at hLb
  set W := 4 * rs + 20 with hW
  set Bd := 25 * W + 79 with hBd
  have hFr0 : FrR r s s := ⟨fun _ _ _ => rfl, rfl, rfl, rfl, rfl, hh⟩
  -- R := 1
  have hc1 : (Ex.c 1).wf TB := by simp
  set s1 := setS inp ω r (.c 1) s with hs1
  have ex1 : Exec inp ω (sSet r (.c 1)) s s1 := exec_set r _ s hc1 (hTB r hr)
  obtain ⟨_, v1, _, _, _, _, _, _, cost1⟩ := setS_spec inp ω r (.c 1) s hc1 (hTB r hr)
  have hF1 : FrR r s s1 := FrR_set r hr _ hc1 inp ω s s hFr0
  -- loop 1
  let e1 : Ex := .sub (.r r) (.r x)
  have he1 : e1.wf TB := by simp (maxDischargeDepth := 8) [e1, hTB, hr, hx]
  let b1 : Ex := .div (.r r) (.c 2)
  have hb1 : b1.wf TB := by simp (maxDischargeDepth := 8) [b1, hTB, hr]
  let I1 : ℕ → State → Prop := fun k t => FrR r s t ∧ t.regs r = (2 : ℚ) ^ (-(k : ℤ)) ∧
    (k : ℤ) ≤ max 0 (-L)
  have hxval : ∀ t, FrR r s t → t.regs x = q := fun t h => (h.1 x hx hxr).trans hsx
  have hk_rs : ∀ k : ℕ, (k : ℤ) ≤ max 0 (-L) → k ≤ rs := by
    intro k hk; have : (k : ℤ) ≤ L.natAbs := by omega
    omega
  have hstep1 : ∀ k t, I1 k t → t.halted = false → 0 < e1.ev t → k < (max 0 (-L)).toNat ∧
      ∃ t', Exec inp ω (sSet r b1) (condS inp ω e1 t) t' ∧ I1 (k + 1) (jmp t') ∧
        (jmp t').cost ≤ t.cost + Bd := by
    intro k t ⟨hF, hR, hk⟩ _ hpos
    have hqx := hxval t hF
    simp only [e1, ev_sub, ev_r, hR, hqx, sub_pos] at hpos
    have hlt : -(k : ℤ) > L := by
      by_contra hc; push_neg at hc
      have := (zpow_two_le_iff _ _).mpr hc
      have := log_le_self q hq
      linarith
    refine ⟨by omega, ?_⟩
    set t0 := condS inp ω e1 t with ht0
    obtain ⟨_, _, sa, c0⟩ := condS_spec inp ω e1 t he1
    have r0 : t0.regs r = (2 : ℚ) ^ (-(k : ℤ)) := (sa.regs r (hTB r hr)).trans hR
    set t' := setS inp ω r b1 t0 with ht'
    obtain ⟨_, v', _, _, _, _, _, _, c'⟩ := setS_spec inp ω r b1 t0 hb1 (hTB r hr)
    refine ⟨t', exec_set r _ t0 hb1 (hTB r hr), ⟨FrR_jmp r s t' (FrR_set r hr _ hb1 inp ω s t0
      (FrR_cond r _ he1 inp ω s t hF)), ?_, by omega⟩, ?_⟩
    · rw [jmp_regs _ _ hr, v']
      simp only [b1, ev_div, ev_r, ev_c, r0]
      rw [show (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) - 1 by push_cast; ring, zpow_sub₀ (by norm_num),
        zpow_one]
    · have hkr := hk_rs k hk
      have sR : ratSize ((2 : ℚ) ^ (-(k : ℤ))) ≤ rs + 3 := ratSize_zpow_le _ _ (by omega)
      have sR2 : ratSize ((2 : ℚ) ^ (-(k : ℤ)) / 2) ≤ rs + 4 := by
        rw [div_eq_mul_inv, ← zpow_sub_one₀ (by norm_num)]; exact (ratSize_zpow_le _ (rs + 1) (by omega)).trans (by omega)
      have sD : ratSize ((2 : ℚ) ^ (-(k : ℤ)) - q) ≤ W := by
        have := ratSize_sub_le ((2 : ℚ) ^ (-(k : ℤ))) q; omega
      have hz1 : e1.SzLe t W := by
        simp only [e1, SzLe_sub, SzLe_r, ev_r, hR, hqx]; refine ⟨by omega, by omega, by omega, by omega⟩
      have hz2 : b1.SzLe t0 W := by
        simp only [b1, SzLe_div, SzLe_r, SzLe_c, ev_r, ev_c, r0, ratSize_two]
        refine ⟨by omega, by omega, by omega, by omega⟩
      have hc0 := Ex.condCost_le e1 t W hz1 (by simp only [e1, ev_sub, ev_r, hR, hqx]; exact sD)
      have hcb := Ex.cost_le b1 t0 W hz2
      have n1 : e1.nodes = 4 := rfl
      have n2 : b1.nodes = 4 := rfl
      rw [n1] at hc0; rw [n2] at hcb
      rw [jmp_cost', c', c0]
      omega
  have hfin1 : ∀ k t, I1 k t → (condS inp ω e1 t).cost ≤ t.cost + Bd := by
    intro k t ⟨hF, hR, hk⟩
    have hqx := hxval t hF
    obtain ⟨_, _, _, c0⟩ := condS_spec inp ω e1 t he1
    have hkr := hk_rs k hk
    have sR : ratSize ((2 : ℚ) ^ (-(k : ℤ))) ≤ rs + 3 := ratSize_zpow_le _ _ (by omega)
    have sD : ratSize ((2 : ℚ) ^ (-(k : ℤ)) - q) ≤ W := by
      have := ratSize_sub_le ((2 : ℚ) ^ (-(k : ℤ))) q; omega
    have hz1 : e1.SzLe t W := by
      simp only [e1, SzLe_sub, SzLe_r, ev_r, hR, hqx]; refine ⟨by omega, by omega, by omega, by omega⟩
    have hc0 := Ex.condCost_le e1 t W hz1 (by simp only [e1, ev_sub, ev_r, hR, hqx]; exact sD)
    have n1 : e1.nodes = 4 := rfl
    rw [n1] at hc0; rw [c0]; omega
  have hI10 : I1 0 s1 := ⟨hF1, by rw [v1]; simp, by simp⟩
  obtain ⟨k1, u, hk1, exL1, ⟨hFu, hRu, hku⟩, hle1, hcu⟩ :=
    while_cnt I1 e1 he1 (sSet r b1) Bd _ hstep1 hfin1 s1 hI10 (by rw [hF1.2.2.2.2.2])
  -- after loop 1: R = 2^(-k1) ≤ q
  set u1 := condS inp ω e1 u with hu1
  obtain ⟨_, _, sau, _⟩ := condS_spec inp ω e1 u he1
  have hFu1 : FrR r s u1 := FrR_cond r _ he1 inp ω s u hFu
  have hRu1 : u1.regs r = (2 : ℚ) ^ (-(k1 : ℤ)) := (sau.regs r (hTB r hr)).trans hRu
  have hRle : (2 : ℚ) ^ (-(k1 : ℤ)) ≤ q := by
    simp only [e1, ev_sub, ev_r, hRu, hxval u hFu, sub_nonpos] at hle1; exact hle1
  have hy0L : -(k1 : ℤ) ≤ L := by
    by_contra hc; push_neg at hc
    have := lt_log_succ q hq
    have : (2 : ℚ) ^ (L + 1) ≤ (2 : ℚ) ^ (-(k1 : ℤ)) := (zpow_two_le_iff _ _).mpr (by omega)
    linarith
  -- loop 2
  let e2 : Ex := .fl (.div (.r x) (.mul (.c 2) (.r r)))
  have he2 : e2.wf TB := by simp (maxDischargeDepth := 8) [e2, hTB, hr, hx]
  let b2 : Ex := .mul (.c 2) (.r r)
  have hb2 : b2.wf TB := by simp (maxDischargeDepth := 8) [b2, hTB, hr]
  set y0 : ℤ := -(k1 : ℤ) with hy0
  let I2 : ℕ → State → Prop := fun k t => FrR r s t ∧ t.regs r = (2 : ℚ) ^ (y0 + k) ∧
    y0 + k ≤ L
  have hk1rs := hk_rs k1 hku
  have hyb : ∀ k : ℕ, y0 + k ≤ L → (y0 + k).natAbs ≤ rs ∧ (y0 + k + 1).natAbs ≤ rs + 1 := by
    intro k hk; constructor <;> omega
  have sz2 : ∀ k : ℕ, y0 + k ≤ L → ratSize ((2 : ℚ) ^ (y0 + k)) ≤ rs + 3 ∧
      ratSize (2 * (2 : ℚ) ^ (y0 + k)) ≤ rs + 4 ∧
      ratSize (q / (2 * (2 : ℚ) ^ (y0 + k))) ≤ 2 * rs + 4 ∧
      ratSize ((⌊q / (2 * (2 : ℚ) ^ (y0 + k))⌋ : ℚ)) ≤ 2 * rs + 5 := by
    intro k hk
    obtain ⟨a1, a2⟩ := hyb k hk
    have h2 : 2 * (2 : ℚ) ^ (y0 + k) = (2 : ℚ) ^ (y0 + k + 1) := by
      rw [zpow_add_one₀ (by norm_num)]; ring
    have b1' := ratSize_zpow_le (y0 + k) rs a1
    have b2' : ratSize (2 * (2 : ℚ) ^ (y0 + k)) ≤ rs + 4 := by
      rw [h2]; exact (ratSize_zpow_le _ (rs + 1) a2).trans (by omega)
    have b3 : ratSize (q / (2 * (2 : ℚ) ^ (y0 + k))) ≤ 2 * rs + 4 := by
      have := ratSize_div_le q (2 * (2 : ℚ) ^ (y0 + k)); omega
    exact ⟨b1', b2', b3, (ratSize_floor_le _).trans (by omega)⟩
  have hstep2 : ∀ k t, I2 k t → t.halted = false → 0 < e2.ev t → k < (L - y0).toNat ∧
      ∃ t', Exec inp ω (sSet r b2) (condS inp ω e2 t) t' ∧ I2 (k + 1) (jmp t') ∧
        (jmp t').cost ≤ t.cost + Bd := by
    intro k t ⟨hF, hR, hk⟩ _ hpos
    have hqx := hxval t hF
    simp only [e2, ev_fl, ev_div, ev_mul, ev_c, ev_r, hR, hqx] at hpos
    have hge : (2 : ℚ) ^ (y0 + k + 1) ≤ q := by
      have h1 : (1 : ℤ) ≤ ⌊q / (2 * (2 : ℚ) ^ (y0 + k))⌋ := by exact_mod_cast hpos
      have h2 := Int.floor_le (q / (2 * (2 : ℚ) ^ (y0 + k)))
      have h3 : (1 : ℚ) ≤ q / (2 * (2 : ℚ) ^ (y0 + k)) := by
        have : ((1 : ℤ) : ℚ) ≤ (⌊q / (2 * (2 : ℚ) ^ (y0 + k))⌋ : ℚ) := by exact_mod_cast h1
        push_cast at this; linarith
      rw [le_div_iff₀ (by positivity), one_mul] at h3
      rw [zpow_add_one₀ (by norm_num)]; linarith
    have hlt : y0 + k + 1 ≤ L := by
      by_contra hc; push_neg at hc
      have := lt_log_succ q hq
      have : (2 : ℚ) ^ (L + 1) ≤ (2 : ℚ) ^ (y0 + k + 1) := (zpow_two_le_iff _ _).mpr (by omega)
      linarith
    refine ⟨by omega, ?_⟩
    set t0 := condS inp ω e2 t with ht0
    obtain ⟨_, _, sa, c0⟩ := condS_spec inp ω e2 t he2
    have r0 : t0.regs r = (2 : ℚ) ^ (y0 + k) := (sa.regs r (hTB r hr)).trans hR
    set t' := setS inp ω r b2 t0 with ht'
    obtain ⟨_, v', _, _, _, _, _, _, c'⟩ := setS_spec inp ω r b2 t0 hb2 (hTB r hr)
    refine ⟨t', exec_set r _ t0 hb2 (hTB r hr), ⟨FrR_jmp r s t' (FrR_set r hr _ hb2 inp ω s t0
      (FrR_cond r _ he2 inp ω s t hF)), ?_, by push_cast; omega⟩, ?_⟩
    · rw [jmp_regs _ _ hr, v']
      simp only [b2, ev_mul, ev_r, ev_c, r0]
      rw [show y0 + ((k + 1 : ℕ) : ℤ) = y0 + k + 1 by push_cast; ring, zpow_add_one₀ (by norm_num)]
      ring
    · obtain ⟨z1, z2, z3, z4⟩ := sz2 k hk
      have hz1 : e2.SzLe t W := by
        simp only [e2, SzLe_fl, SzLe_div, SzLe_mul, SzLe_r, SzLe_c, ev_div, ev_mul, ev_c, ev_r,
          hR, hqx, ratSize_two]
        refine ⟨⟨by omega, ⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩, by omega⟩
      have hz2 : b2.SzLe t0 W := by
        simp only [b2, SzLe_mul, SzLe_r, SzLe_c, ev_r, ev_c, r0, ratSize_two]
        refine ⟨by omega, by omega, by omega, by omega⟩
      have hc0 := Ex.condCost_le e2 t W hz1 (by
        simp only [e2, ev_fl, ev_div, ev_mul, ev_c, ev_r, hR, hqx]; omega)
      have hcb := Ex.cost_le b2 t0 W hz2
      have n1 : e2.nodes = 8 := rfl
      have n2 : b2.nodes = 4 := rfl
      rw [n1] at hc0; rw [n2] at hcb
      rw [jmp_cost', c', c0]
      omega
  have hfin2 : ∀ k t, I2 k t → (condS inp ω e2 t).cost ≤ t.cost + Bd := by
    intro k t ⟨hF, hR, hk⟩
    have hqx := hxval t hF
    obtain ⟨_, _, _, c0⟩ := condS_spec inp ω e2 t he2
    obtain ⟨z1, z2, z3, z4⟩ := sz2 k hk
    have hz1 : e2.SzLe t W := by
      simp only [e2, SzLe_fl, SzLe_div, SzLe_mul, SzLe_r, SzLe_c, ev_div, ev_mul, ev_c, ev_r,
        hR, hqx, ratSize_two]
      refine ⟨⟨by omega, ⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩, by omega⟩
    have hc0 := Ex.condCost_le e2 t W hz1 (by
      simp only [e2, ev_fl, ev_div, ev_mul, ev_c, ev_r, hR, hqx]; omega)
    have n1 : e2.nodes = 8 := rfl
    rw [n1] at hc0; rw [c0]; omega
  have hI20 : I2 0 u1 := ⟨hFu1, by rw [hRu1]; simp [hy0], by simp; omega⟩
  obtain ⟨k2, w, hk2, exL2, ⟨hFw, hRw, hkw⟩, hle2, hcw⟩ :=
    while_cnt I2 e2 he2 (sSet r b2) Bd _ hstep2 hfin2 u1 hI20 (by rw [hFu1.2.2.2.2.2])
  set w1 := condS inp ω e2 w with hw1
  obtain ⟨_, _, saw, _⟩ := condS_spec inp ω e2 w he2
  have hRw1 : w1.regs r = (2 : ℚ) ^ (y0 + k2) := (saw.regs r (hTB r hr)).trans hRw
  have hfinal : y0 + k2 = L := by
    have hqx := hxval w hFw
    simp only [e2, ev_fl, ev_div, ev_mul, ev_c, ev_r, hRw, hqx] at hle2
    have h1 : ⌊q / (2 * (2 : ℚ) ^ (y0 + k2))⌋ ≤ 0 := by exact_mod_cast hle2
    have h2 : q / (2 * (2 : ℚ) ^ (y0 + k2)) < 1 := by
      have := Int.lt_floor_add_one (q / (2 * (2 : ℚ) ^ (y0 + k2)))
      have h3 : (⌊q / (2 * (2 : ℚ) ^ (y0 + k2))⌋ : ℚ) ≤ 0 := by exact_mod_cast h1
      linarith
    rw [div_lt_one (by positivity)] at h2
    have h4 : q < (2 : ℚ) ^ (y0 + k2 + 1) := by rw [zpow_add_one₀ (by norm_num)]; linarith
    have h5 : (2 : ℚ) ^ (y0 + k2) ≤ q := by
      have := log_le_self q hq
      exact le_trans ((zpow_two_le_iff _ _).mpr hkw) this
    exact (log_eq_of q hq _ h5 h4).symm
  refine ⟨w1, .seq ex1 (.seq exL1 exL2), ?_, FrR_cond r _ he2 inp ω s w hFw, ?_⟩
  · rw [hRw1, hfinal]
  · have hk2' : k2 ≤ 2 * rs := by omega
    have := aux_rpow rs k1 k2 Bd hk1rs hk2' (by omega)
    have e1c : s1.cost = s.cost + 4 := by
      rw [cost1]; simp [Ex.cost, ratSize]
    omega

end RamKit

end

-- ===== Solutions.Work.RamParse =====
section
open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

theorem length_le_encRats (L : List ℚ) : L.length ≤ (encRats L).length := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [encRats, List.flatMap_cons, List.length_append, List.length_cons] at *
    have := encRat_length_ge a
    have : 1 ≤ ratSize a := by unfold ratSize; omega
    omega

/-- Read `r[nr]` naturals into `M[stride * i + off]`; loop counter `ir`. -/
def rdNats (ir nr stride off : ℕ) : St :=
  sFor ir nr (.seq RN (sStore (addrE stride off ir) (.r 0)))

/-- Generic cubic bound for the array loops. -/
theorem loop_cost_le (N Lb T off : ℕ) (hN : N ≤ T) (hL : Lb ≤ T) (hoff : off ≤ 7) :
    (N + 1) * (300 * (Lb + Nat.size (8 * N + off) + 3) ^ 2 + 4 * Nat.size N + 26) +
      3 * Nat.size N + 11 ≤ 40000 * (T + 1) ^ 3 := by
  have h1 := size_le_self (8 * N + off)
  have h2 := size_le_self N
  set X := Lb + Nat.size (8 * N + off) + 3 with hX
  have hX' : X ≤ 10 * (T + 1) := by omega
  have hX2 : X ^ 2 ≤ 100 * (T + 1) ^ 2 := by
    calc X ^ 2 ≤ (10 * (T + 1)) ^ 2 := Nat.pow_le_pow_left hX' 2
      _ = 100 * (T + 1) ^ 2 := by ring
  have hin : 300 * X ^ 2 + 4 * Nat.size N + 26 ≤ 30030 * (T + 1) ^ 2 := by nlinarith
  have hm : (N + 1) * (300 * X ^ 2 + 4 * Nat.size N + 26) ≤ (T + 1) * (30030 * (T + 1) ^ 2) :=
    Nat.mul_le_mul (by omega) hin
  nlinarith

/-- Parser of the arrival input. -/
def readArr : St :=
  .seq RN (.seq (sSet 10 (.r 0)) (.seq (rdRats 7 10 8 0) (.seq RN (.seq (sSet 11 (.r 0))
    (.seq (sSet 12 (.add (.r 0) (.c 1))) (.seq (rdRats 8 12 8 1) (rdNats 9 11 8 2)))))))

theorem drop_after {inp : List Bool} {p : ℕ} {a r : List Bool} (h : inp.drop p = a ++ r) :
    inp.drop (p + a.length) = r := by
  rw [← List.drop_drop, h, List.drop_left]

theorem cost_set_r (k : ℕ) (t : State) : (Ex.r k).cost t = 6 + ratSize (t.regs k) := rfl

theorem size_le_encNat (k : ℕ) : Nat.size k ≤ (encNat k).length := by
  rw [encNat_length]; omega

theorem aux_rn (a T : ℕ) (h : a ≤ T) : 60 * (a + 1) ^ 2 + (6 + (a + 2)) ≤ 100 * (T + 1) ^ 3 := by
  have : (a + 1) ^ 2 ≤ (T + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have : (T + 1) ^ 2 ≤ (T + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

/-- Parser of the payment input. -/
def readPay : St :=
  .seq RN (.seq (sSet 10 (.r 0)) (.seq (rdRats 7 10 8 0) (.seq RN (.seq (sSet 11 (.r 0))
    (rdRats 8 11 8 1)))))

theorem readPay_spec (inp : List Bool) (ω : ℕ → Bool) (m n : ℕ) (b : Fin m → ℚ)
    (p : Fin n → ℚ) (rest : List Bool) (s : State)
    (hin : inp.drop s.inPos = OnlineSelfishLB.paymentCode m n b p ++ rest)
    (hh : s.halted = false) :
    ∃ s', Exec inp ω readPay s s' ∧ s'.regs 10 = m ∧ s'.regs 11 = n ∧
      (∀ i : Fin m, s'.mem ((8 * i.val : ℕ) : ℤ) = b i) ∧
      (∀ l : Fin n, s'.mem ((8 * l.val + 1 : ℕ) : ℤ) = p l) ∧
      s'.inPos = s.inPos + (OnlineSelfishLB.paymentCode m n b p).length ∧
      (∀ r < 1000, 13 ≤ r → s'.regs r = s.regs r) ∧ s'.out = s.out ∧ s'.coins = s.coins ∧
      s'.halted = false ∧
      s'.cost ≤ s.cost + 200000 * ((OnlineSelfishLB.paymentCode m n b p).length + 1) ^ 3 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set Lb := List.ofFn b with hLb
  set Lp := List.ofFn p with hLp
  have hcode : OnlineSelfishLB.paymentCode m n b p =
      encNat m ++ (encRats Lb ++ (encNat n ++ encRats Lp)) := by
    simp only [OnlineSelfishLB.paymentCode, List.append_assoc]
    rfl
  set T := (OnlineSelfishLB.paymentCode m n b p).length with hT
  have hTlen : T = (encNat m).length + (encRats Lb).length + (encNat n).length +
      (encRats Lp).length := by
    rw [hT, hcode]; simp only [List.length_append]; ring
  have hin0 : inp.drop s.inPos = encNat m ++ (encRats Lb ++ (encNat n ++ (encRats Lp ++ rest))) := by
    rw [hin, hcode]; simp only [List.append_assoc]
  obtain ⟨s1, e1, v1, p1, f1, m1, o1, c1, h1, cost1⟩ := RN_spec inp ω m _ s hin0 hh
  have hin1 := drop_after hin0; rw [← p1] at hin1
  have w0 : (Ex.r 0).wf TB := hTB 0 (by norm_num)
  obtain ⟨_, v2, fr2, m2, p2, o2, c2, hl2, cost2⟩ := setS_spec inp ω 10 (.r 0) s1 w0
    (hTB 10 (by norm_num))
  set s2 := setS inp ω 10 (.r 0) s1 with hs2
  have e2 : Exec inp ω (sSet 10 (.r 0)) s1 s2 := exec_set 10 _ s1 w0 (hTB 10 (by norm_num))
  have hin2 : inp.drop s2.inPos = encRats Lb ++ (encNat n ++ (encRats Lp ++ rest)) := by
    rw [p2]; exact hin1
  have r2 : s2.regs 10 = (Lb.length : ℚ) := by
    rw [v2]; simp [v1, hLb]
  obtain ⟨s3, e3, mb3, mf3, p3, f3, n3, o3, c3, h3, cost3⟩ := rdRats_spec inp ω 7 10 8 0
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) Lb _ s2 hin2
    (by rw [hl2, h1, hh]) r2
  have hin3 := drop_after hin2; rw [← p3] at hin3
  obtain ⟨s4, e4, v4, p4, f4, m4, o4, c4, h4, cost4⟩ := RN_spec inp ω n _ s3 hin3 h3
  have hin4 := drop_after hin3; rw [← p4] at hin4
  obtain ⟨_, v5, fr5, m5, p5, o5, c5, hl5, cost5⟩ := setS_spec inp ω 11 (.r 0) s4 w0
    (hTB 11 (by norm_num))
  set s5 := setS inp ω 11 (.r 0) s4 with hs5
  have e5 : Exec inp ω (sSet 11 (.r 0)) s4 s5 := exec_set 11 _ s4 w0 (hTB 11 (by norm_num))
  have hin5 : inp.drop s5.inPos = encRats Lp ++ rest := by rw [p5]; exact hin4
  have r5 : s5.regs 11 = (Lp.length : ℚ) := by rw [v5]; simp [v4, hLp]
  obtain ⟨s6, e6, mb6, mf6, p6, f6, n6, o6, c6, h6, cost6⟩ := rdRats_spec inp ω 8 11 8 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Lp _ s5
    hin5 (by rw [hl5, h4, h3]) r5
  refine ⟨s6, .seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 e6)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, h6, ?_⟩
  · rw [f6 10 (by norm_num) (by norm_num) (by norm_num), fr5 10 (hTB 10 (by norm_num))
      (by norm_num), f4 10 (by norm_num) (by norm_num), n3]
    simp [hLb]
  · rw [n6]; simp [hLp]
  · intro i
    have hi : i.val < Lb.length := by simp [hLb]
    have hb3 := mb3 i.val hi
    simp only [hLb, List.getElem_ofFn, Nat.add_zero] at hb3
    rw [mf6 _ (fun l _ => by push_cast; omega), m5, m4]
    simpa using hb3
  · intro l
    have hl : l.val < Lp.length := by simp [hLp]
    have hp6 := mb6 l.val hl
    simp only [hLp, List.getElem_ofFn] at hp6
    simpa using hp6
  · rw [p6, p5, p4, p3, p2, p1, hTlen]; ring
  · intro r hr h13
    rw [f6 r hr (by omega) (by omega), fr5 r (hTB r hr) (by omega), f4 r hr (by omega),
      f3 r hr (by omega) (by omega), fr2 r (hTB r hr) (by omega), f1 r hr (by omega)]
  · rw [o6, o5, o4, o3, o2, o1]
  · rw [c6, c5, c4, c3, c2, c1]
  · have hLbT : (encRats Lb).length ≤ T := by omega
    have hLpT : (encRats Lp).length ≤ T := by omega
    have hNb := length_le_encRats Lb
    have hNp := length_le_encRats Lp
    have hb3 := loop_cost_le Lb.length (encRats Lb).length T 0 (by omega) hLbT (by norm_num)
    have hb6 := loop_cost_le Lp.length (encRats Lp).length T 1 (by omega) hLpT (by norm_num)
    have sm := size_le_encNat m
    have sn := size_le_encNat n
    have a1 := aux_rn (Nat.size m) T (by omega)
    have a2 := aux_rn (Nat.size n) T (by omega)
    have c2' : s2.cost = s1.cost + (6 + (Nat.size m + 2)) := by
      rw [cost2, cost_set_r, v1, ratSize_nat]
    have c5' : s5.cost = s4.cost + (6 + (Nat.size n + 2)) := by
      rw [cost5, cost_set_r, v4, ratSize_nat]
    have hT1 : 1 ≤ (T + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at cost3 hb3
    omega

end RamKit

end

-- ===== Solutions.Work.CertA =====
section
open OnlineSelfishLB Finset

namespace CMProof

/-! ## Exponents of rounded speeds -/

theorem two_zpow_pos' (z : ℤ) : (0 : ℝ) < (2 : ℝ) ^ z := zpow_pos (by norm_num) z

theorem roundSpeed_pos (s : ℝ) : 0 < roundSpeed s := two_zpow_pos' _

/-- `2^x ≤ s ↔ x ≤ log₂ s`. -/
theorem zpow_le_iff {s : ℝ} (hs : 0 < s) (x : ℤ) : (2 : ℝ) ^ x ≤ s ↔ x ≤ Int.log 2 s := by
  have := Int.zpow_le_iff_le_log (b := 2) (by norm_num) (x := x) hs
  simpa using this

/-- `s ≤ 2^x ↔ clog₂ s ≤ x`. -/
theorem le_zpow_iff {s : ℝ} (hs : 0 < s) (x : ℤ) : s ≤ (2 : ℝ) ^ x ↔ Int.clog 2 s ≤ x := by
  have := Int.le_zpow_iff_clog_le (b := 2) (by norm_num) (x := x) hs
  simpa using this

theorem zpow_le_zpow_iff' (x y : ℤ) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y ↔ x ≤ y :=
  zpow_le_zpow_iff_right₀ (by norm_num)

variable {m : ℕ}

/-- Exponent of the rounded speed of machine `i`. -/
noncomputable def ex (b : Fin m → ℝ) (i : Fin m) : ℤ := Int.log 2 (b i)

/-- Exponent of the rounded top speed. -/
noncomputable def topEx (b : Fin m → ℝ) : ℤ := Int.log 2 (⨆ i, b i)

theorem roundSpeed_b (b : Fin m → ℝ) (i : Fin m) : roundSpeed (b i) = (2 : ℝ) ^ ex b i := rfl

theorem topSpeed_eq (b : Fin m → ℝ) : topSpeed b = (2 : ℝ) ^ topEx b := rfl

theorem exists_top (hm : 0 < m) (b : Fin m → ℝ) : ∃ i0, b i0 = ⨆ i, b i := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact exists_eq_ciSup_of_finite

theorem le_sup_b (b : Fin m → ℝ) (i : Fin m) : b i ≤ ⨆ i, b i :=
  le_ciSup (Finite.bddAbove_range b) i

theorem ex_le_top (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (i : Fin m) : ex b i ≤ topEx b :=
  Int.log_mono_right (hb i) (le_sup_b b i)

theorem exists_ex_top (hm : 0 < m) (b : Fin m → ℝ) : ∃ i0, ex b i0 = topEx b := by
  obtain ⟨i0, h⟩ := exists_top hm b
  exact ⟨i0, by simp [ex, topEx, h]⟩

theorem groupSpeed_eq (b : Fin m → ℝ) (k : ℕ) :
    groupSpeed b k = (2 : ℝ) ^ (topEx b - ((k - 1 : ℕ) : ℤ)) := by
  rw [groupSpeed, topSpeed_eq, zpow_sub₀ (by norm_num)]
  simp

theorem groupSpeed_pos (b : Fin m → ℝ) (k : ℕ) : 0 < groupSpeed b k := by
  rw [groupSpeed_eq]; exact two_zpow_pos' _

theorem mem_feasibleSet (b : Fin m → ℝ) (k : ℕ) (i : Fin m) :
    i ∈ feasibleSet b k ↔ topEx b - ((k - 1 : ℕ) : ℤ) ≤ ex b i := by
  unfold feasibleSet
  simp only [mem_filter, mem_univ, true_and]
  rw [groupSpeed_eq, roundSpeed_b, zpow_le_zpow_iff']

/-! ## The certificate test: monotonicity in `T`, domination, shift -/

/-! ## The least passing exponent -/

/-! ## Levels and feasible sets as exponent thresholds -/

theorem numGroups_pos (m : ℕ) : 1 ≤ numGroups m := by unfold numGroups; omega

theorem jobLevel_spec (b : Fin m → ℝ) (z : ℤ) (p : ℝ) (hp : 0 < p) :
    ((jobLevel b ((2 : ℝ) ^ z) p : ℕ) : ℤ) =
      max 1 (min (numGroups m : ℤ) (topEx b + 1 + z - Int.clog 2 p)) := by
  have hP : ∀ k : ℕ, p ≤ groupSpeed b k * (2 : ℝ) ^ z ↔
      Int.clog 2 p ≤ topEx b - ((k - 1 : ℕ) : ℤ) + z := by
    intro k
    rw [groupSpeed_eq, ← zpow_add₀ (by norm_num), le_zpow_iff hp]
  set t := topEx b + 1 + z - Int.clog 2 p with ht
  set K := numGroups m with hK
  have hK1 : 1 ≤ K := numGroups_pos m
  unfold jobLevel
  set G := Nat.findGreatest (fun k => p ≤ groupSpeed b k * (2 : ℝ) ^ z) K with hG
  have hGval : (G : ℤ) = if 1 ≤ t then min (K : ℤ) t else 0 := by
    by_cases h1 : 1 ≤ t
    · rw [if_pos h1]
      have : G = (min (K : ℤ) t).toNat := by
        rw [hG, Nat.findGreatest_eq_iff]
        refine ⟨by omega, ?_, ?_⟩
        · intro _
          rw [hP]; omega
        · intro n hn hnK
          rw [hP]; omega
      rw [this]; omega
    · rw [if_neg h1]
      have : G = 0 := by
        rw [hG, Nat.findGreatest_eq_iff]
        refine ⟨by omega, by simp, ?_⟩
        intro n hn hnK
        rw [hP]; omega
      rw [this]; simp
  have : ((max 1 G : ℕ) : ℤ) = max 1 (G : ℤ) := by push_cast; rfl
  rw [this, hGval]
  split_ifs with h1 <;> omega

/-- Feasible set of a job of size `p` under the guess `2^z`: the machines whose exponent is at
least `max(E + 1 − K, min(E, clog₂ p − z))`. -/
theorem mem_fs_level (b : Fin m → ℝ) (z : ℤ) (p : ℝ) (hp : 0 < p) (i : Fin m) :
    i ∈ feasibleSet b (jobLevel b ((2 : ℝ) ^ z) p) ↔
      max (topEx b + 1 - numGroups m) (min (topEx b) (Int.clog 2 p - z)) ≤ ex b i := by
  rw [mem_feasibleSet]
  have h := jobLevel_spec b z p hp
  have hK1 := numGroups_pos m
  have hL1 : 1 ≤ jobLevel b ((2 : ℝ) ^ z) p := by
    unfold jobLevel; exact le_max_left _ _
  have : (((jobLevel b ((2 : ℝ) ^ z) p) - 1 : ℕ) : ℤ) = (jobLevel b ((2 : ℝ) ^ z) p : ℤ) - 1 := by
    omega
  rw [this, h]
  constructor <;> intro hh <;> omega

theorem jobLevel_zero (b : Fin m → ℝ) (p : ℝ) (hp : 0 < p) : jobLevel b 0 p = 1 := by
  unfold jobLevel
  have : Nat.findGreatest (fun k => p ≤ groupSpeed b k * 0) (numGroups m) = 0 := by
    rw [Nat.findGreatest_eq_zero_iff]
    intro n _ _
    simp [hp]
  rw [this]; rfl

theorem mem_fs_one (b : Fin m → ℝ) (i : Fin m) :
    i ∈ feasibleSet b 1 ↔ topEx b ≤ ex b i := by
  rw [mem_feasibleSet]; simp

/-! ## Thresholds and shares -/

theorem log_zpow_mul (a : ℤ) {x : ℝ} (hx : 0 < x) :
    Int.log 2 ((2 : ℝ) ^ a * x) = Int.log 2 x + a := by
  have hx' : 0 < (2 : ℝ) ^ a * x := mul_pos (two_zpow_pos' a) hx
  have key : ∀ k : ℤ, k ≤ Int.log 2 ((2 : ℝ) ^ a * x) ↔ k - a ≤ Int.log 2 x := by
    intro k
    rw [← zpow_le_iff hx', ← zpow_le_iff hx, zpow_sub₀ (by norm_num),
      div_le_iff₀ (two_zpow_pos' a), mul_comm]
  apply le_antisymm
  · have := (key _).mp le_rfl; omega
  · have := (key (Int.log 2 x + a)).mpr (by omega); exact this

/-- The exponent threshold of job `j`. -/
noncomputable def thr (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : ℤ :=
  if j = 0 then topEx b
  else max (topEx b + 1 - numGroups m) (min (topEx b) (Int.clog 2 (p j) - certZ b p j))

/-- The feasible machines above an exponent threshold. -/
noncomputable def fsT (b : Fin m → ℝ) (θ : ℤ) : Finset (Fin m) := univ.filter (fun i => θ ≤ ex b i)

/-! ## Dependence on the earlier sizes only -/

/-! ## Machine-side monotonicity of one job's share -/

theorem topEx_mono (hm : 0 < m) (b b' : Fin m → ℝ) (hb' : ∀ i, 0 < b' i)
    (hex : ∀ i, ex b i ≤ ex b' i) : topEx b ≤ topEx b' := by
  obtain ⟨i0, h0⟩ := exists_ex_top hm b
  rw [← h0]; exact le_trans (hex i0) (ex_le_top b' hb' i0)

/-! ## Job-side monotonicity: averages over shrinking feasible sets -/

/-! ## The online algorithm: validity, law, expected loads, monotonicity -/

theorem extendSeq_pos {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (l : ℕ) (hl : l < n) :
    0 < extendSeq p l := by
  unfold extendSeq; rw [dif_pos hl]; exact hp _

theorem extendSeq_prefixOf {n : ℕ} (p : Fin n → ℝ) (j : Fin n) (l : ℕ) (hl : l ≤ j.val) :
    extendSeq (prefixOf p j) l = extendSeq p l := by
  unfold extendSeq prefixOf
  rw [dif_pos (by omega), dif_pos (by omega)]

theorem sum_prod_fact {n : ℕ} (f : Fin n → Fin m → ℝ) :
    ∑ ω : Fin n → Fin m, ∏ j, f j (ω j) = ∏ j, ∑ i, f j i := by
  rw [Finset.prod_univ_sum]; simp [Fintype.piFinset_univ]

theorem sum_prod_marg {n : ℕ} (x : Fin m → Fin n → ℝ) (hx : ∀ j, ∑ i, x i j = 1)
    (j : Fin n) (i : Fin m) :
    ∑ ω : Fin n → Fin m, (∏ k, x (ω k) k) * (if ω j = i then 1 else 0) = x i j := by
  have e : ∀ ω : Fin n → Fin m, (∏ k, x (ω k) k) * (if ω j = i then 1 else 0) =
      ∏ k, (x (ω k) k * (if k = j then (if ω k = i then 1 else 0) else 1)) := by
    intro ω
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ j]
    simp
  simp_rw [e]
  rw [sum_prod_fact (fun k l => x l k * (if k = j then (if l = i then 1 else 0) else 1))]
  have e2 : ∀ k, ∑ l, x l k * (if k = j then (if l = i then 1 else 0) else 1) =
      if k = j then x i j else 1 := by
    intro k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk, hx k]
  simp_rw [e2]
  rw [Finset.prod_ite_eq' univ j]
  simp

/-! ## OPT facts -/

/-! ## Speed-size feasibility -/

end CMProof

end

-- ===== Solutions.Work.CertCalc =====
section
open OnlineSelfishLB Finset

namespace CMProof

variable {m : ℕ}

/-! ## Levels as thresholds on the reported size -/

/-! ## Machine payments: the Archer–Tardos integral as a finite sum -/

theorem clog_eq_of (a : ℤ) (u : ℝ) (hu : 0 < u) (h1 : (2 : ℝ) ^ (a - 1) < u)
    (h2 : u ≤ (2 : ℝ) ^ a) : Int.clog 2 u = a := by
  have e1 := (le_zpow_iff hu a).mp h2
  have e2 : ¬ Int.clog 2 u ≤ a - 1 := fun h => (not_le.mpr h1) ((le_zpow_iff hu _).mpr h)
  omega

theorem lt_zpow_of_lt_clog (c : ℝ) (hc : 0 < c) (k : ℤ) (h : k < Int.clog 2 c) :
    (2 : ℝ) ^ k < c := by
  by_contra h'
  push_neg at h'
  have := (le_zpow_iff hc k).mp h'
  omega

end CMProof

end

-- ===== Solutions.Work.CertRef =====
section
/-!
# A rational reference implementation of `certMech`'s allocation

Everything is indexed by `ℕ` (as the RAM's memory is): rounded speeds `sb : ℕ → ℚ` for machines
`0, …, m−1` and sizes `P : ℕ → ℚ`.
-/

open OnlineSelfishLB Finset

namespace CMProof

/-- Prefix maximum (with `0`): `pmax f k = max(0, f 0, …, f (k−1))`. -/
def pmax (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => max (pmax f k) (f k)

theorem le_pmax (f : ℕ → ℚ) (k i : ℕ) (hi : i < k) : f i ≤ pmax f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [pmax]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact le_trans (ih h) (le_max_left _ _)
    · subst h; exact le_max_right _ _

theorem pmax_mem (f : ℕ → ℚ) (k : ℕ) : pmax f k = 0 ∨ ∃ i < k, pmax f k = f i := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    simp only [pmax]
    rcases le_total (pmax f k) (f k) with h | h
    · right; exact ⟨k, by omega, max_eq_right h⟩
    · rw [max_eq_left h]
      rcases ih with h0 | ⟨i, hi, he⟩
      · left; exact h0
      · right; exact ⟨i, by omega, he⟩

/-- `r_k = top / 2^(k−1)`. -/
def qr (top : ℚ) (k : ℕ) : ℚ := top / 2 ^ (k - 1)

/-- `∑_{i<m, thr ≤ sb i} sb i`. -/
def qS (m : ℕ) (sb : ℕ → ℚ) (thr : ℚ) : ℚ := ∑ i ∈ range m, if thr ≤ sb i then sb i else 0

/-- `∑_{l<j, thr < P l} P l`. -/
def qBig (P : ℕ → ℚ) (j : ℕ) (thr : ℚ) : ℚ := ∑ l ∈ range j, if thr < P l then P l else 0

/-- The certificate test in rational form. -/
def qOK (m : ℕ) (sb P : ℕ → ℚ) (j : ℕ) (T : ℚ) : Prop :=
  (∀ l < j, P l ≤ qr (pmax sb m) 1 * T) ∧
    ∀ k, 1 ≤ k → k + 1 ≤ numGroups m →
      qBig P j (qr (pmax sb m) (k + 1) * T) ≤ T * qS m sb (qr (pmax sb m) k)

/-! ## Bridge to the real definitions -/

variable {m : ℕ}

theorem roundSpeed_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : roundSpeed x ≤ roundSpeed y := by
  unfold roundSpeed
  exact zpow_le_zpow_right₀ (by norm_num) (Int.log_mono_right hx h)

/-- Hypothesis: `sb` lists the rounded speeds of `β`. -/
def RoundOf (m : ℕ) (β : Fin m → ℝ) (sb : ℕ → ℚ) : Prop :=
  (∀ i, 0 < β i) ∧ ∀ i : Fin m, ((sb i.val : ℚ) : ℝ) = roundSpeed (β i)

theorem topSpeed_ref (hm : 0 < m) (β : Fin m → ℝ) (sb : ℕ → ℚ) (h : RoundOf m β sb) :
    ((pmax sb m : ℚ) : ℝ) = topSpeed β := by
  obtain ⟨i0, h0⟩ := exists_top hm β
  have hmono : ∀ i : Fin m, roundSpeed (β i) ≤ roundSpeed (β i0) := fun i =>
    roundSpeed_mono (h.1 i) (h0 ▸ le_sup_b β i)
  unfold topSpeed
  rw [← h0, ← h.2 i0]
  apply le_antisymm
  · rcases pmax_mem sb m with hz | ⟨i, hi, he⟩
    · rw [hz, h.2 i0]; push_cast; exact (roundSpeed_pos _).le
    · rw [he]
      have := hmono ⟨i, hi⟩
      rw [← h.2 ⟨i, hi⟩, ← h.2 i0] at this
      exact this
  · exact_mod_cast le_pmax sb m i0.val i0.isLt

theorem groupSpeed_ref (hm : 0 < m) (β : Fin m → ℝ) (sb : ℕ → ℚ) (h : RoundOf m β sb)
    (k : ℕ) : ((qr (pmax sb m) k : ℚ) : ℝ) = groupSpeed β k := by
  unfold qr groupSpeed
  push_cast
  rw [topSpeed_ref hm β sb h]

/-- The least passing exponent (rational form). -/
noncomputable def qZ (m : ℕ) (sb P : ℕ → ℚ) (j : ℕ) : ℤ :=
  sInf {z : ℤ | qOK m sb P j ((2 : ℚ) ^ z)}

/-- The certified guess (rational form). -/
noncomputable def qLam (m : ℕ) (sb P : ℕ → ℚ) (j : ℕ) : ℚ :=
  if j = 0 then 0 else (2 : ℚ) ^ qZ m sb P j

/-- The level loop: `qLevAux k` is the level found after testing levels `1, …, k`. -/
def qLevAux (top lam p : ℚ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => if p ≤ qr top (k + 1) * lam then k + 1 else qLevAux top lam p k

theorem qLevAux_eq (top lam p : ℚ) (k : ℕ) :
    qLevAux top lam p k = max 1 (Nat.findGreatest (fun k => p ≤ qr top k * lam) k) := by
  induction k with
  | zero => simp [qLevAux]
  | succ k ih =>
    simp only [qLevAux]
    split_ifs with h
    · rw [Nat.findGreatest_eq h]; omega
    · rw [Nat.findGreatest_of_not h, ih]

theorem jobLevel_ref (hm : 0 < m) (β : Fin m → ℝ) (sb : ℕ → ℚ) (h : RoundOf m β sb)
    (lam p : ℚ) :
    jobLevel β (lam : ℝ) (p : ℝ) = qLevAux (pmax sb m) lam p (numGroups m) := by
  rw [qLevAux_eq]
  unfold jobLevel
  congr 2
  ext k
  rw [← groupSpeed_ref hm β sb h k]
  constructor <;> intro hh <;> exact_mod_cast hh

/-- The share of machine `i` (rational form). -/
noncomputable def qFrac (m : ℕ) (sb P : ℕ → ℚ) (j i : ℕ) : ℚ :=
  let lev := qLevAux (pmax sb m) (qLam m sb P j) (P j) (numGroups m)
  if qr (pmax sb m) lev ≤ sb i then sb i / qS m sb (qr (pmax sb m) lev) else 0

/-! ## The search for `qZ` -/

/-- The second half of the certificate test (the program's loop test). -/
def qOK2 (m : ℕ) (sb P : ℕ → ℚ) (j : ℕ) (T : ℚ) : Prop :=
  ∀ k, 1 ≤ k → k + 1 ≤ numGroups m →
    qBig P j (qr (pmax sb m) (k + 1) * T) ≤ T * qS m sb (qr (pmax sb m) k)

theorem pmax_nonneg (f : ℕ → ℚ) (k : ℕ) : 0 ≤ pmax f k := by
  induction k with
  | zero => simp [pmax]
  | succ k ih => simp only [pmax]; exact le_trans ih (le_max_left _ _)

theorem pmax_le_iff (f : ℕ → ℚ) (k : ℕ) (X : ℚ) (hX : 0 ≤ X) :
    pmax f k ≤ X ↔ ∀ l < k, f l ≤ X := by
  constructor
  · intro h l hl; exact le_trans (le_pmax f k l hl) h
  · intro h
    rcases pmax_mem f k with h0 | ⟨i, hi, he⟩
    · rw [h0]; exact hX
    · rw [he]; exact h i hi

theorem pmax_pos (f : ℕ → ℚ) (k : ℕ) (hk : 0 < k) (h0 : 0 < f 0) : 0 < pmax f k :=
  lt_of_lt_of_le h0 (le_pmax f k 0 hk)

/-- The start exponent `z₀ = ⌈log₂ (max_{l<j} P_l / top)⌉`. -/
noncomputable def qz0 (m : ℕ) (sb P : ℕ → ℚ) (j : ℕ) : ℤ := Int.clog 2 (pmax P j / pmax sb m)

theorem qr_one (top : ℚ) : qr top 1 = top := by simp [qr]

theorem cond1_iff (m : ℕ) (sb P : ℕ → ℚ) (j : ℕ) (hj : 0 < j) (hP0 : 0 < P 0)
    (htop : 0 < pmax sb m) (z : ℤ) :
    (∀ l < j, P l ≤ qr (pmax sb m) 1 * (2 : ℚ) ^ z) ↔ qz0 m sb P j ≤ z := by
  rw [qr_one, ← pmax_le_iff P j _ (by positivity), qz0, ← div_le_iff₀' htop]
  have := Int.le_zpow_iff_clog_le (R := ℚ) (b := 2) (by norm_num)
    (div_pos (pmax_pos P j hj hP0) htop) (x := z)
  push_cast at this
  exact this

/-! ## Rational speeds -/

theorem int_log_cast (q : ℚ) (hq : 0 < q) : Int.log 2 ((q : ℚ) : ℝ) = Int.log 2 q := by
  set L := Int.log 2 q
  have h1 : (2 : ℚ) ^ L ≤ q := Int.zpow_log_le_self (by norm_num) hq
  have h2 : q < (2 : ℚ) ^ (L + 1) := Int.lt_zpow_succ_log_self (by norm_num) q
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have r1 : (2 : ℝ) ^ L ≤ (q : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h1; rwa [Rat.cast_zpow, Rat.cast_ofNat] at this
  have r2 : (q : ℝ) < (2 : ℝ) ^ (L + 1) := by
    have := (Rat.cast_lt (K := ℝ)).mpr h2; rwa [Rat.cast_zpow, Rat.cast_ofNat] at this
  have a1 := (zpow_le_iff hq' L).mp r1
  have a2 : ¬ (L + 1 ≤ Int.log 2 (q : ℝ)) := fun h =>
    (not_le.mpr r2) ((zpow_le_iff hq' _).mpr h)
  omega

/-- The ℕ-indexed extension of a speed vector (`1` outside `0, …, m−1`). -/
def extN {m : ℕ} (b : Fin m → ℚ) : ℕ → ℚ := fun i => if h : i < m then b ⟨i, h⟩ else 1

/-- Rounded speeds `2^⌊log₂ b_i⌋`. -/
noncomputable def rsbN {m : ℕ} (b : Fin m → ℚ) : ℕ → ℚ := fun i => (2 : ℚ) ^ Int.log 2 (extN b i)

/-! ## The fee in rational form -/

/-- ℕ-indexed sizes (`0` beyond the end), as `extendSeq`. -/
def seqN {n : ℕ} (pre : Fin n → ℚ) : ℕ → ℚ := fun k => if h : k < n then pre ⟨k, h⟩ else 0

theorem extendSeq_cast {n : ℕ} (pre : Fin n → ℚ) :
    extendSeq (fun k => (pre k : ℝ)) = fun l => ((seqN pre l : ℚ) : ℝ) := by
  ext l; unfold extendSeq seqN; split_ifs <;> simp

end CMProof

end

-- ===== Solutions.Work.RamScan =====
section
/-!
# Loops scanning memory arrays (stride 8)
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM CMProof

namespace RamKit

/-! ## Size of a sum -/

theorem size_add_le2 (a b : ℕ) : Nat.size (a + b) ≤ Nat.size a + Nat.size b := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp
  have := size_add_le' a b
  have h1 : 1 ≤ Nat.size a := Nat.size_pos.mpr ha
  have h2 : 1 ≤ Nat.size b := Nat.size_pos.mpr hb
  omega

theorem size_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    Nat.size (∑ i ∈ s, a i) ≤ ∑ i ∈ s, Nat.size (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (size_add_le2 _ _).trans (by omega)

theorem size_prod_le {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    Nat.size (∏ i ∈ s, a i) ≤ ∑ i ∈ s, Nat.size (a i) + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.size_one]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact (size_mul_le' _ _).trans (by omega)

theorem ratSize_sum_le {ι : Type*} (s : Finset ι) (q : ι → ℚ) :
    ratSize (∑ i ∈ s, q i) ≤ 2 * ∑ i ∈ s, ratSize (q i) + 3 := by
  set D := ∏ i ∈ s, (q i).den with hD
  have hDpos : 0 < D := Finset.prod_pos (fun i _ => (q i).den_pos)
  have hdvd : ∀ i ∈ s, (q i).den ∣ D := fun i hi => Finset.dvd_prod_of_mem _ hi
  set z : ℤ := ∑ i ∈ s, (q i).num * ((D / (q i).den : ℕ) : ℤ) with hz
  have hxz : (∑ i ∈ s, q i) * (D : ℚ) = (z : ℚ) := by
    rw [Finset.sum_mul, hz]; simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    apply Finset.sum_congr rfl; intro i hi
    have e : (D : ℚ) = ((q i).den : ℚ) * ((D / (q i).den : ℕ) : ℚ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (hdvd i hi)]
    rw [e, ← mul_assoc, Rat.mul_den_eq_num]
  have hb := ratSize_le_of_mul _ D z hDpos hxz
  have hzle : z.natAbs ≤ (∑ i ∈ s, (q i).num.natAbs) * D := by
    rw [hz]
    refine (Int.natAbs_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum; intro i hi
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
  have h1 := (size_mono hzle).trans (size_mul_le' _ _)
  have h2 := size_sum_le s (fun i => (q i).num.natAbs)
  have h3 : Nat.size D ≤ ∑ i ∈ s, Nat.size (q i).den + 1 := size_prod_le s _
  have h4 : ∑ i ∈ s, Nat.size (q i).num.natAbs + 2 * ∑ i ∈ s, Nat.size (q i).den ≤
      2 * ∑ i ∈ s, ratSize (q i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro i _
    unfold ratSize; omega
  omega

/-! ## A generic accumulate loop -/

/-- `acc := init; for ir < r[nr]: if c ≤ 0 then acc := e1 else acc := e2`. -/
def ifLoop (ir nr acc : ℕ) (init : ℚ) (c e1 e2 : Ex) : St :=
  .seq (sSet acc (.c init)) (sFor ir nr (sIf c (sSet acc e1) (sSet acc e2)))

/-- The loop state at iteration `i`. -/
def Good (ir acc : ℕ) (A : ℕ → ℚ) (s0 t : State) (i : ℕ) : Prop :=
  t.regs ir = i ∧ t.regs acc = A i ∧ t.mem = s0.mem ∧
    ∀ r < 1000, r ≠ ir → r ≠ acc → t.regs r = s0.regs r

theorem ifLoop_spec (inp : List Bool) (ω : ℕ → Bool) (ir nr acc : ℕ) (hir : ir < 1000)
    (hnr : nr < 1000) (hacc : acc < 1000) (h1 : ir ≠ nr) (h2 : acc ≠ ir) (h3 : acc ≠ nr)
    (init : ℚ) (c e1 e2 : Ex) (hc : c.wf TB) (he1 : e1.wf TB) (he2 : e2.wf TB)
    (N : ℕ) (A : ℕ → ℚ) (hA0 : A 0 = init) (W : ℕ) (hW : ratSize init ≤ W) (s0 : State)
    (hN : s0.regs nr = N) (hh : s0.halted = false)
    (hstep : ∀ t i, i < N → Good ir acc A s0 t i →
      c.SzLe t W ∧ ratSize (c.ev t) ≤ W ∧ e1.SzLe t W ∧ e2.SzLe t W ∧
      (c.ev t ≤ 0 → e1.ev t = A (i + 1)) ∧ (0 < c.ev t → e2.ev t = A (i + 1))) :
    ∃ s', Exec inp ω (ifLoop ir nr acc init c e1 e2) s0 s' ∧ s'.regs acc = A N ∧
      (∀ r < 1000, r ≠ ir → r ≠ acc → s'.regs r = s0.regs r) ∧ s'.mem = s0.mem ∧
      s'.inPos = s0.inPos ∧ s'.out = s0.out ∧ s'.coins = s0.coins ∧ s'.halted = false ∧
      s'.cost ≤ s0.cost + (W + 1) + N * (((c.nodes + e1.nodes + e2.nodes) * (2 * W + 6) + W + 7) +
        4 * Nat.size N + 26) + 3 * Nat.size N + 11 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set Bd := (c.nodes + e1.nodes + e2.nodes) * (2 * W + 6) + W + 7 with hBd
  have hci : (Ex.c init).wf TB := by simp
  set s1 := setS inp ω acc (.c init) s0 with hs1
  have ex1 : Exec inp ω (sSet acc (.c init)) s0 s1 := exec_set acc _ s0 hci (hTB acc hacc)
  obtain ⟨_, v1, f1, m1, p1, o1, c1, hl1, cost1⟩ := setS_spec inp ω acc (.c init) s0 hci (hTB acc hacc)
  let J : ℕ → State → Prop := fun k t => t.regs acc = A k ∧ t.mem = s0.mem ∧
    (∀ r < 1000, r ≠ ir → r ≠ acc → t.regs r = s0.regs r) ∧ t.inPos = s0.inPos ∧
    t.out = s0.out ∧ t.coins = s0.coins
  have hst : ∀ k, Stable ir (J k) := by
    intro k t t' ⟨j1, j2, j3, j4, j5, j6⟩ hr hm hp ho hcn
    exact ⟨(hr acc hacc h2).trans j1, hm.trans j2,
      fun r hr1 hri hra => (hr r hr1 hri).trans (j3 r hr1 hri hra), hp.trans j4, ho.trans j5,
      hcn.trans j6⟩
  have hbody : ∀ k < N, ∀ t, J k t → t.halted = false → t.regs ir = k → t.regs nr = N →
      ∃ t', Exec inp ω (sIf c (sSet acc e1) (sSet acc e2)) t t' ∧ J (k + 1) t' ∧
        t'.regs ir = k ∧ t'.regs nr = N ∧ t'.cost ≤ t.cost + Bd := by
    intro k hk t ⟨j1, j2, j3, j4, j5, j6⟩ _ hik hnk
    have hG : Good ir acc A s0 t k := ⟨hik, j1, j2, j3⟩
    obtain ⟨z1, z2, _, _, _, _⟩ := hstep t k hk hG
    set t0 := condS inp ω c t with ht0
    obtain ⟨_, _, sa, _⟩ := condS_spec inp ω c t hc
    have hG0 : Good ir acc A s0 t0 k := ⟨(sa.regs ir (hTB ir hir)).trans hik,
      (sa.regs acc (hTB acc hacc)).trans j1, sa.mem.trans j2,
      fun r hr hri hra => (sa.regs r (hTB r hr)).trans (j3 r hr hri hra)⟩
    obtain ⟨_, _, y1, y2, y3, y4⟩ := hstep t0 k hk hG0
    have hcev : c.ev t0 = c.ev t := Ex.ev_same hc sa
    have hc0 : t0.cost ≤ t.cost + c.nodes * (2 * W + 6) + W + 1 :=
      condS_cost_le inp ω c t hc W z1 z2
    have hfr : ∀ (e : Ex), e.wf TB → ∀ t' : State, t' = setS inp ω acc e t0 →
        e.ev t0 = A (k + 1) → J (k + 1) t' ∧ t'.regs ir = k ∧ t'.regs nr = N := by
      intro e he t' ht' hv
      obtain ⟨_, w1, w2, w3, w4, w5, w6, _, _⟩ := setS_spec inp ω acc e t0 he (hTB acc hacc)
      subst ht'
      refine ⟨⟨by rw [w1, hv], by rw [w3, hG0.2.2.1], fun r hr hri hra => by
        rw [w2 r (hTB r hr) hra]; exact hG0.2.2.2 r hr hri hra, by rw [w4, sa.inPos, j4],
        by rw [w5, sa.out, j5], by rw [w6, sa.coins, j6]⟩, ?_, ?_⟩
      · rw [w2 ir (hTB ir hir) (Ne.symm h2)]; exact hG0.1
      · rw [w2 nr (hTB nr hnr) (Ne.symm h3), sa.regs nr (hTB nr hnr)]; exact hnk
    rcases le_or_gt (c.ev t) 0 with hle | hgt
    · have ex := exec_if_le (inp := inp) (ω := ω) c hc (sSet acc e1) (sSet acc e2) t _ hle
        (exec_set acc e1 t0 he1 (hTB acc hacc))
      obtain ⟨a1, a2, a3⟩ := hfr e1 he1 _ rfl (y3 (hcev ▸ hle))
      refine ⟨_, ex, a1, a2, a3, ?_⟩
      have := setS_cost_le inp ω acc e1 t0 he1 (hTB acc hacc) W y1
      have : e1.nodes * (2 * W + 6) ≤ (c.nodes + e1.nodes + e2.nodes) * (2 * W + 6) - c.nodes * (2 * W + 6) := by
        rw [← Nat.sub_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have : c.nodes * (2 * W + 6) ≤ (c.nodes + e1.nodes + e2.nodes) * (2 * W + 6) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have ex := exec_if_gt (inp := inp) (ω := ω) c hc (sSet acc e1) (sSet acc e2) t _ hgt
        (exec_set acc e2 t0 he2 (hTB acc hacc))
      obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7, a8⟩ := hfr e2 he2 _ rfl (y4 (hcev ▸ hgt))
      refine ⟨_, ex, ⟨by rw [jmp_regs _ _ hacc]; exact a1, by rw [jmp_mem]; exact a2,
        fun r hr hri hra => by rw [jmp_regs _ _ hr]; exact a3 r hr hri hra, a4, a5, a6⟩,
        by rw [jmp_regs _ _ hir]; exact a7, by rw [jmp_regs _ _ hnr]; exact a8, ?_⟩
      have := setS_cost_le inp ω acc e2 t0 he2 (hTB acc hacc) W y2
      have : e2.nodes * (2 * W + 6) ≤ (c.nodes + e1.nodes + e2.nodes) * (2 * W + 6) - c.nodes * (2 * W + 6) := by
        rw [← Nat.sub_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have : c.nodes * (2 * W + 6) ≤ (c.nodes + e1.nodes + e2.nodes) * (2 * W + 6) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [jmp_cost']
      omega
  have hJ0 : J 0 s1 := ⟨by rw [v1, hA0]; rfl, m1, fun r hr hri hra => f1 r (hTB r hr) hra, p1, o1, c1⟩
  have hN1 : s1.regs nr = N := by rw [f1 nr (hTB nr hnr) (Ne.symm h3), hN]
  obtain ⟨s', ex, ⟨j1, j2, j3, j4, j5, j6⟩, hiN, _, hcost⟩ :=
    for_spec ir nr hir hnr h1 N _ J Bd hst hbody s1 hJ0 (by rw [hl1, hh]) hN1
  refine ⟨s', .seq ex1 ex, j1, j3, j2, j4, j5, j6, by rw [ex.halted, hl1, hh], ?_⟩
  have : s1.cost ≤ s0.cost + (W + 1) := by rw [cost1]; simp only [Ex.cost]; omega
  omega

/-! ## Helpers for the instances -/

theorem ratSize_two_le (q : ℚ) : 2 ≤ ratSize q := by
  have := ratSize_den_le q; have := Nat.size_pos.mpr q.den_pos; omega

theorem ratSize_nat_small (n : ℕ) : ratSize (n : ℚ) ≤ n + 2 := by
  rw [ratSize_nat]; have := size_le_self n; omega

theorem ratSize_ite_le (p : Prop) [Decidable p] (x : ℚ) :
    ratSize (if p then x else 0) ≤ ratSize x := by
  split_ifs
  · exact le_rfl
  · rw [ratSize_zero']; exact ratSize_two_le x

theorem psum_size (f : ℕ → ℚ) (k B : ℕ) (hf : ∀ i < k, ratSize (f i) ≤ B) :
    ratSize (∑ i ∈ Finset.range k, f i) ≤ 2 * (k * B) + 3 := by
  have h := ratSize_sum_le (Finset.range k) f
  have : ∑ i ∈ Finset.range k, ratSize (f i) ≤ ∑ _i ∈ Finset.range k, B :=
    Finset.sum_le_sum (fun i hi => hf i (Finset.mem_range.mp hi))
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  omega

theorem ld_addr (t : State) (stride off ir i : ℕ) (v : ℚ) (W : ℕ) (hi : t.regs ir = i)
    (hs1 : 1 ≤ stride) (hW : stride * i + off + stride + 2 ≤ W)
    (hv : t.mem ((stride * i + off : ℕ) : ℤ) = v) (hvW : ratSize v ≤ W) :
    (Ex.ld (addrE stride off ir)).ev t = v ∧ (Ex.ld (addrE stride off ir)).SzLe t W := by
  have hav := addrE_ev stride off ir t i hi
  have hev : (Ex.ld (addrE stride off ir)).ev t = v := by rw [ev_ld, hav, floor_natCast_q, hv]
  refine ⟨hev, ?_⟩
  rw [SzLe_ld]
  have h1 := ratSize_nat_small stride
  have h2 := ratSize_nat_small i
  have h3 := ratSize_nat_small off
  have h4 := ratSize_nat_small (stride * i)
  have h5 := ratSize_nat_small (stride * i + off)
  have : i ≤ stride * i := Nat.le_mul_of_pos_left i hs1
  refine ⟨?_, by rw [hav]; omega, by rw [← ev_ld, hev]; exact hvW⟩
  simp only [addrE, SzLe_add, SzLe_mul, SzLe_c, SzLe_r, ev_mul, ev_c, ev_r, hi]
  rw [← Nat.cast_mul]
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega⟩

theorem loop_cost (c0 B N n W : ℕ) (hN : N ≤ B) (hn : n ≤ 40) (hW : W = 8 * (B + 1) ^ 2) :
    c0 + (W + 1) + N * ((n * (2 * W + 6) + W + 7) + 4 * Nat.size N + 26) + 3 * Nat.size N + 11
      ≤ c0 + 1000 * (B + 1) ^ 3 := by
  have hs := size_le_self N
  set X := B + 1 with hX
  have hX1 : 1 ≤ X := by omega
  have hXX : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) _
  have hY : X ^ 3 = X * X ^ 2 := by ring
  have e1 : n * (2 * W + 6) ≤ 40 * (2 * W + 6) := Nat.mul_le_mul_right _ hn
  have e2 : (n * (2 * W + 6) + W + 7) + 4 * Nat.size N + 26 ≤ 945 * X ^ 2 := by omega
  have e3 : N * ((n * (2 * W + 6) + W + 7) + 4 * Nat.size N + 26) ≤ 945 * (X * X ^ 2) :=
    (Nat.mul_le_mul (show N ≤ X by omega) e2).trans (le_of_eq (by ring))
  have e4 : X ^ 2 ≤ X * X ^ 2 := Nat.le_mul_of_pos_left _ hX1
  rw [hY]; omega

/-! ## `sLoop`: `r[res] := qS m sb r[thr]` -/

def sC (thr : ℕ) : Ex := .sub (.r thr) (.ld (addrE 8 3 20))
def sE (res : ℕ) : Ex := .add (.r res) (.ld (addrE 8 3 20))

def sLoop (thr res : ℕ) : St := ifLoop 20 10 res 0 (sC thr) (sE res) (.r res)

/-! ## `uLoop`: `r[res] := ∑_{i<m, thr ≤ sb i} sb i / b i` -/

def uE (res : ℕ) : Ex := .add (.r res) (.div (.ld (addrE 8 3 20)) (.ld (addrE 8 0 20)))

def uLoop (thr res : ℕ) : St := ifLoop 20 10 res 0 (sC thr) (uE res) (.r res)

/-! ## `bigLoop`: `r[res] := qBig P j r[thr]` -/

def bC (thr : ℕ) : Ex := .sub (.ld (addrE 8 1 20)) (.r thr)
def bE (res : ℕ) : Ex := .add (.r res) (.ld (addrE 8 1 20))

def bigLoop (thr res : ℕ) : St := ifLoop 20 11 res 0 (bC thr) (.r res) (bE res)

theorem bigLoop_spec (inp : List Bool) (ω : ℕ → Bool) (thr res : ℕ) (hthr : thr < 1000)
    (hres : res < 1000) (h1 : thr ≠ 20) (h2 : res ≠ 20) (h3 : res ≠ 11) (h4 : thr ≠ res)
    (j B : ℕ) (P : ℕ → ℚ) (s : State) (hj : s.regs 11 = j) (hjB : j ≤ B)
    (hP : ∀ l < j, s.mem ((8 * l + 1 : ℕ) : ℤ) = P l) (hPB : ∀ l < j, ratSize (P l) ≤ B)
    (hthB : ratSize (s.regs thr) ≤ B) (hh : s.halted = false) :
    ∃ s', Exec inp ω (bigLoop thr res) s s' ∧ s'.regs res = qBig P j (s.regs thr) ∧
      (∀ r < 1000, r ≠ 20 → r ≠ res → s'.regs r = s.regs r) ∧ s'.mem = s.mem ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 1000 * (B + 1) ^ 3 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set th := s.regs thr with hth
  have hX : (B + 1) ≤ (B + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  let A : ℕ → ℚ := fun k => ∑ l ∈ Finset.range k, if th < P l then P l else 0
  have sA : ∀ k ≤ j, ratSize (A k) ≤ 2 * (B + 1) ^ 2 + 3 := by
    intro k hk
    have := psum_size (fun l => if th < P l then P l else 0) k B
      (fun l hl => (ratSize_ite_le _ _).trans (hPB l (by omega)))
    have : k * B ≤ (B + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    simp only [A]; omega
  have hcwf : (bC thr).wf TB := by simp (maxDischargeDepth := 8) [bC, addrE, Ex.wf, hTB, hthr]
  have hewf : (bE res).wf TB := by simp (maxDischargeDepth := 8) [bE, addrE, Ex.wf, hTB, hres]
  have hrwf : (Ex.r res).wf TB := by simp [Ex.wf, hTB, hres]
  have key := ifLoop_spec inp ω 20 11 res (by norm_num) (by norm_num) hres (by norm_num) h2 h3 0
      (bC thr) (.r res) (bE res) hcwf hrwf hewf j A (by simp [A]) (8 * (B + 1) ^ 2)
      (by rw [ratSize_zero']; omega) s hj hh ?_
  · obtain ⟨s', ex, hv, hf, hm', hp, ho, hc, hl, hcost⟩ := key
    refine ⟨s', ex, hv, hf, hm', hp, ho, hc, hl, hcost.trans (loop_cost _ B j _ _ hjB
      (by simp [bC, bE, Ex.nodes, addrE]) rfl)⟩
  · intro t i hi ⟨g1, g2, g3, g4⟩
    have ht : t.regs thr = th := g4 thr hthr h1 h4
    have hmem : t.mem ((8 * i + 1 : ℕ) : ℤ) = P i := by rw [g3]; exact hP i hi
    have hPi := hPB i hi
    obtain ⟨lev, lsz⟩ := ld_addr t 8 1 20 i (P i) (8 * (B + 1) ^ 2) g1 (by norm_num)
      (by omega) hmem (by omega)
    have hAi := sA i (by omega)
    have hAi1 := sA (i + 1) (by omega)
    have hsub := ratSize_sub_le (P i) th
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [bC, SzLe_sub]
      exact ⟨lsz, by rw [SzLe_r, ht]; omega, by rw [lev]; omega, by rw [ev_r, ht]; omega⟩
    · rw [bC, ev_sub, ev_r, ht, lev]; omega
    · rw [SzLe_r, g2]; omega
    · rw [bE, SzLe_add]
      exact ⟨by rw [SzLe_r, g2]; omega, lsz, by rw [ev_r, g2]; omega, by rw [lev]; omega⟩
    · intro hc
      rw [bC, ev_sub, ev_r, ht, lev] at hc
      rw [ev_r, g2]
      simp only [A, Finset.sum_range_succ]
      rw [if_neg (not_lt.mpr (by linarith)), add_zero]
    · intro hc
      rw [bC, ev_sub, ev_r, ht, lev] at hc
      rw [bE, ev_add, ev_r, g2, lev]
      simp only [A, Finset.sum_range_succ]
      rw [if_pos (by linarith)]

/-! ## `mxLoop`: `r[res] := pmax f N` (`f i` at memory `8i+off`, `N` in `r[nr]`) -/

def mC (off res : ℕ) : Ex := .sub (.ld (addrE 8 off 20)) (.r res)

def mxLoop (off nr res : ℕ) : St :=
  ifLoop 20 nr res 0 (mC off res) (.r res) (.ld (addrE 8 off 20))

theorem pmax_size (f : ℕ → ℚ) (N B : ℕ) (hf : ∀ i < N, ratSize (f i) ≤ B) :
    ∀ k ≤ N, ratSize (pmax f k) ≤ B + 2 := by
  intro k hk
  rcases pmax_mem f k with h | ⟨i, hi, he⟩
  · rw [h, ratSize_zero']; omega
  · rw [he]; have := hf i (by omega); omega

theorem mxLoop_spec (inp : List Bool) (ω : ℕ → Bool) (off nr res : ℕ) (hoff : off ≤ 7)
    (hnr : nr < 1000) (hres : res < 1000) (h1 : nr ≠ 20) (h2 : res ≠ 20) (h3 : res ≠ nr)
    (N B : ℕ) (f : ℕ → ℚ) (s : State) (hN : s.regs nr = N) (hNB : N ≤ B)
    (hf : ∀ i < N, s.mem ((8 * i + off : ℕ) : ℤ) = f i) (hfB : ∀ i < N, ratSize (f i) ≤ B)
    (hh : s.halted = false) :
    ∃ s', Exec inp ω (mxLoop off nr res) s s' ∧ s'.regs res = pmax f N ∧
      (∀ r < 1000, r ≠ 20 → r ≠ res → s'.regs r = s.regs r) ∧ s'.mem = s.mem ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 1000 * (B + 1) ^ 3 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  have hX : (B + 1) ≤ (B + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have sA := pmax_size f N B hfB
  have hX2 : 2 * (B + 1) ≤ (B + 1) ^ 2 + 1 := by nlinarith
  have hcwf : (mC off res).wf TB := by simp (maxDischargeDepth := 8) [mC, addrE, Ex.wf, hTB, hres]
  have hewf : (Ex.ld (addrE 8 off 20)).wf TB := by
    simp (maxDischargeDepth := 8) [addrE, Ex.wf, hTB]
  have hrwf : (Ex.r res).wf TB := by simp [Ex.wf, hTB, hres]
  have key := ifLoop_spec inp ω 20 nr res (by norm_num) hnr hres (Ne.symm h1) h2 h3 0
      (mC off res) (.r res) (.ld (addrE 8 off 20)) hcwf hrwf hewf N (pmax f) rfl
      (8 * (B + 1) ^ 2) (by rw [ratSize_zero']; omega) s hN hh ?_
  · obtain ⟨s', ex, hv, hf', hm', hp, ho, hc, hl, hcost⟩ := key
    refine ⟨s', ex, hv, hf', hm', hp, ho, hc, hl, hcost.trans (loop_cost _ B N _ _ hNB
      (by simp [mC, Ex.nodes, addrE]) rfl)⟩
  · intro t i hi ⟨g1, g2, g3, _⟩
    have hmem : t.mem ((8 * i + off : ℕ) : ℤ) = f i := by rw [g3]; exact hf i hi
    have hfi := hfB i hi
    obtain ⟨lev, lsz⟩ := ld_addr t 8 off 20 i (f i) (8 * (B + 1) ^ 2) g1 (by norm_num)
      (by omega) hmem (by omega)
    have hAi := sA i (by omega)
    have hsub := ratSize_sub_le (f i) (pmax f i)
    refine ⟨?_, ?_, ?_, lsz, ?_, ?_⟩
    · rw [mC, SzLe_sub]
      exact ⟨lsz, by rw [SzLe_r, g2]; omega, by rw [lev]; omega, by rw [ev_r, g2]; omega⟩
    · rw [mC, ev_sub, ev_r, g2, lev]; omega
    · rw [SzLe_r, g2]; omega
    · intro hc
      rw [mC, ev_sub, ev_r, g2, lev] at hc
      rw [ev_r, g2, pmax, max_eq_left (by linarith)]
    · intro hc
      rw [mC, ev_sub, ev_r, g2, lev] at hc
      rw [lev, pmax, max_eq_right (by linarith)]

/-- `topLoop`: `r13 := pmax sb m`. -/
def topLoop : St := mxLoop 3 10 13

/-- `pmaxLoop res`: `r[res] := pmax P j`. -/
def pmaxLoop (res : ℕ) : St := mxLoop 1 11 res

/-! ## `kLoop`: `r14 := numGroups m = Nat.log 2 m + 1` (uses `r21`) -/

def kC : Ex := .sub (.add (.r 10) (.c 1)) (.r 21)
def kB : St := .seq (sSet 21 (.mul (.c 2) (.r 21))) (sSet 14 (.add (.r 14) (.c 1)))

def kLoop : St := .seq (sSet 14 (.c 0)) (.seq (sSet 21 (.c 1)) (sWhile kC kB))

theorem kLoop_cost_aux (B k : ℕ) (hk : k ≤ B) (c0 : ℕ) :
    c0 + 3 + 4 + (k + 1) * (15 * (2 * (4 * B + 20) + 6) + (4 * B + 20) + 20) ≤
      c0 + 1000 * (B + 1) ^ 2 := by
  have : (k + 1) * (15 * (2 * (4 * B + 20) + 6) + (4 * B + 20) + 20) ≤
      (B + 1) * (730 * (B + 1)) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (B + 1) * (730 * (B + 1)) = 730 * (B + 1) ^ 2 := by ring
  have h3 : 1 ≤ (B + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

theorem kLoop_spec (inp : List Bool) (ω : ℕ → Bool) (m B : ℕ) (s : State)
    (hm : s.regs 10 = m) (hm1 : 1 ≤ m) (hmB : m ≤ B) (hh : s.halted = false) :
    ∃ s', Exec inp ω kLoop s s' ∧ s'.regs 14 = ((OnlineSelfishLB.numGroups m : ℕ) : ℚ) ∧
      (∀ r < 1000, r ≠ 14 → r ≠ 21 → s'.regs r = s.regs r) ∧ s'.mem = s.mem ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 1000 * (B + 1) ^ 2 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set L := Nat.log 2 m with hL
  have hLm : 2 ^ L ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hLlt : L < 2 ^ L := Nat.lt_two_pow_self
  set W := 4 * B + 20 with hW
  set Bd := 15 * (2 * W + 6) + W + 20 with hBd
  have hc0 : (Ex.c 0).wf TB := by simp [Ex.wf]
  have hc1 : (Ex.c 1).wf TB := by simp [Ex.wf]
  have hkC : kC.wf TB := by simp (maxDischargeDepth := 8) [kC, Ex.wf, hTB]
  have hm1e : (Ex.mul (.c 2) (.r 21)).wf TB := by simp (maxDischargeDepth := 8) [Ex.wf, hTB]
  have ha1e : (Ex.add (.r 14) (.c 1)).wf TB := by simp (maxDischargeDepth := 8) [Ex.wf, hTB]
  -- initial sets
  set s1 := setS inp ω 14 (.c 0) s with hs1
  obtain ⟨_, v1, f1, m1, p1, o1, c1, hl1, cost1⟩ := setS_spec inp ω 14 (.c 0) s hc0 (hTB 14 (by norm_num))
  set s2 := setS inp ω 21 (.c 1) s1 with hs2
  obtain ⟨_, v2, f2, m2, p2, o2, c2, hl2, cost2⟩ := setS_spec inp ω 21 (.c 1) s1 hc1 (hTB 21 (by norm_num))
  let I : ℕ → State → Prop := fun k t => t.regs 21 = (2 : ℚ) ^ k ∧ t.regs 14 = (k : ℚ) ∧
    k ≤ L + 1 ∧ t.mem = s.mem ∧ (∀ r < 1000, r ≠ 14 → r ≠ 21 → t.regs r = s.regs r) ∧
    t.inPos = s.inPos ∧ t.out = s.out ∧ t.coins = s.coins ∧ t.halted = false
  have hkm : ∀ k ≤ L + 1, k ≤ m := fun k hk => by omega
  -- size facts
  have szC : ∀ k t, I k t → kC.SzLe t W ∧ ratSize (kC.ev t) ≤ W := by
    intro k t ⟨i1, i2, i3, _, i5, _⟩
    have h10 : t.regs 10 = m := (i5 10 (by norm_num) (by norm_num) (by norm_num)).trans hm
    have sm : ratSize (m : ℚ) ≤ B + 2 := (ratSize_nat_small m).trans (by omega)
    have sm1 : ratSize ((m : ℚ) + 1) ≤ B + 3 := by
      have := ratSize_nat_small (m + 1); push_cast at this; omega
    have sp : ratSize ((2 : ℚ) ^ k) ≤ B + 3 := by rw [ratSize_two_pow]; have := hkm k i3; omega
    have := ratSize_sub_le ((m : ℚ) + 1) ((2 : ℚ) ^ k)
    simp only [kC, SzLe_sub, SzLe_add, SzLe_r, SzLe_c, ev_sub, ev_add, ev_r, ev_c, h10, i1,
      ratSize_one']
    refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega⟩, by omega⟩
  have hfin : ∀ k t, I k t → (condS inp ω kC t).cost ≤ t.cost + Bd := by
    intro k t hI
    obtain ⟨z1, z2⟩ := szC k t hI
    obtain ⟨_, _, _, cc⟩ := condS_spec inp ω kC t hkC
    have := Ex.condCost_le kC t W z1 z2
    have hn : kC.nodes = 7 := rfl
    rw [hn] at this; rw [cc]
    have : 7 * (2 * W + 6) ≤ 15 * (2 * W + 6) := Nat.mul_le_mul_right _ (by norm_num)
    omega
  have hstep : ∀ k t, I k t → t.halted = false → 0 < kC.ev t → k < L + 1 ∧
      ∃ t', Exec inp ω kB (condS inp ω kC t) t' ∧ I (k + 1) (jmp t') ∧
        (jmp t').cost ≤ t.cost + Bd := by
    intro k t hI _ hpos
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := hI
    obtain ⟨z1, z2⟩ := szC k t ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩
    have h10 : t.regs 10 = m := (i5 10 (by norm_num) (by norm_num) (by norm_num)).trans hm
    have hlt : 2 ^ k < m + 1 := by
      have : (2 : ℚ) ^ k < (m : ℚ) + 1 := by
        simp only [kC, ev_sub, ev_add, ev_r, ev_c, h10, i1] at hpos; linarith
      exact_mod_cast this
    have hkL : k ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
    refine ⟨by omega, ?_⟩
    set t0 := condS inp ω kC t with ht0
    obtain ⟨_, _, sa, cc⟩ := condS_spec inp ω kC t hkC
    set t1 := setS inp ω 21 (.mul (.c 2) (.r 21)) t0 with ht1
    obtain ⟨_, w1, g1, n1, q1, o1', d1, l1, k1⟩ :=
      setS_spec inp ω 21 (.mul (.c 2) (.r 21)) t0 hm1e (hTB 21 (by norm_num))
    set t2 := setS inp ω 14 (.add (.r 14) (.c 1)) t1 with ht2
    obtain ⟨_, w2, g2, n2, q2, o2', d2, l2, k2⟩ :=
      setS_spec inp ω 14 (.add (.r 14) (.c 1)) t1 ha1e (hTB 14 (by norm_num))
    have r21 : t0.regs 21 = (2 : ℚ) ^ k := (sa.regs 21 (hTB 21 (by norm_num))).trans i1
    have r14 : t1.regs 14 = (k : ℚ) := by
      rw [g1 14 (hTB 14 (by norm_num)) (by norm_num), sa.regs 14 (hTB 14 (by norm_num)), i2]
    refine ⟨t2, .seq (exec_set 21 _ t0 hm1e (hTB 21 (by norm_num)))
      (exec_set 14 _ t1 ha1e (hTB 14 (by norm_num))), ⟨?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [jmp_regs _ _ (by norm_num), g2 21 (hTB 21 (by norm_num)) (by norm_num), w1]
      simp only [ev_mul, ev_c, ev_r, r21]; ring
    · rw [jmp_regs _ _ (by norm_num), w2]; simp only [ev_add, ev_c, ev_r, r14]; push_cast; ring
    · rw [jmp_mem, n2, n1, sa.mem, i4]
    · intro r hr h14 h21
      rw [jmp_regs _ _ hr, g2 r (hTB r hr) h14, g1 r (hTB r hr) h21, sa.regs r (hTB r hr)]
      exact i5 r hr h14 h21
    · rw [jmp_inPos, q2, q1, sa.inPos, i6]
    · rw [jmp_out, o2', o1', sa.out, i7]
    · rw [jmp_coins, d2, d1, sa.coins, i8]
    · rw [jmp_halted, l2, l1, sa.halted, i9]
    · -- cost
      have hcc := Ex.condCost_le kC t W z1 z2
      have hn : kC.nodes = 7 := rfl
      rw [hn] at hcc
      have sk : ratSize ((2 : ℚ) ^ k) ≤ W := by rw [ratSize_two_pow]; omega
      have sk2 : ratSize ((k : ℚ)) ≤ W := (ratSize_nat_small k).trans (by omega)
      have hz1 : (Ex.mul (.c 2) (.r 21)).SzLe t0 W := by
        simp only [SzLe_mul, SzLe_c, SzLe_r, ev_c, ev_r, r21, ratSize_two']
        exact ⟨by omega, by omega, by omega, by omega⟩
      have hz2 : (Ex.add (.r 14) (.c 1)).SzLe t1 W := by
        simp only [SzLe_add, SzLe_c, SzLe_r, ev_c, ev_r, r14, ratSize_one']
        exact ⟨by omega, by omega, by omega, by omega⟩
      have e1 := Ex.cost_le _ t0 W hz1
      have e2 := Ex.cost_le _ t1 W hz2
      have hn1 : (Ex.mul (.c 2) (.r 21)).nodes = 4 := rfl
      have hn2 : (Ex.add (.r 14) (.c 1)).nodes = 4 := rfl
      rw [hn1] at e1; rw [hn2] at e2
      rw [jmp_cost', k2, k1, cc]
      omega
  have hI0 : I 0 s2 := by
    refine ⟨by rw [v2]; simp, by rw [f2 14 (hTB 14 (by norm_num)) (by norm_num), v1]; simp,
      by omega, by rw [m2, m1], fun r hr h14 h21 => ?_, by rw [p2, p1], by rw [o2, o1],
      by rw [c2, c1], by rw [hl2, hl1, hh]⟩
    rw [f2 r (hTB r hr) h21, f1 r (hTB r hr) h14]
  obtain ⟨k, u, hk, exW, hIu, hle, hcu⟩ :=
    while_cnt I kC hkC kB Bd (L + 1) hstep hfin s2 hI0 hI0.2.2.2.2.2.2.2.2
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := hIu
  obtain ⟨_, _, sa, _⟩ := condS_spec inp ω kC u hkC
  have h10 : u.regs 10 = m := (u5 10 (by norm_num) (by norm_num) (by norm_num)).trans hm
  have hkeq : k = L + 1 := by
    have : (m : ℚ) + 1 ≤ (2 : ℚ) ^ k := by
      simp only [kC, ev_sub, ev_add, ev_r, ev_c, h10, u1] at hle; linarith
    have h2 : m + 1 ≤ 2 ^ k := by exact_mod_cast this
    have : L < k := Nat.log_lt_of_lt_pow (by omega) (by omega)
    omega
  refine ⟨_, .seq (exec_set 14 _ s hc0 (hTB 14 (by norm_num)))
    (.seq (exec_set 21 _ s1 hc1 (hTB 21 (by norm_num))) exW), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sa.regs 14 (hTB 14 (by norm_num)), u2, hkeq]; rfl
  · intro r hr h14 h21; rw [sa.regs r (hTB r hr)]; exact u5 r hr h14 h21
  · rw [sa.mem, u4]
  · rw [sa.inPos, u6]
  · rw [sa.out, u7]
  · rw [sa.coins, u8]
  · rw [sa.halted, u9]
  · have hk' : k ≤ B := by omega
    have := kLoop_cost_aux B k hk' s.cost
    rw [← hW, ← hBd] at this
    have e1 : s1.cost = s.cost + 3 := by rw [cost1]; simp [Ex.cost, ratSize_zero']
    have e2 : s2.cost = s1.cost + 4 := by rw [cost2]; simp [Ex.cost, ratSize_one']
    omega

/-! ## `roundAll`: `M[8i+3] := 2^⌊log₂ M[8i]⌋` for `i < m` (uses `r20, r22, r23`) -/

theorem addr_sz (t : State) (stride off ir i : ℕ) (W : ℕ) (hi : t.regs ir = i)
    (hs1 : 1 ≤ stride) (hW : stride * i + off + stride + 2 ≤ W) :
    (addrE stride off ir).SzLe t W ∧ ratSize ((addrE stride off ir).ev t) ≤ W := by
  have hav := addrE_ev stride off ir t i hi
  have h1 := ratSize_nat_small stride
  have h2 := ratSize_nat_small i
  have h3 := ratSize_nat_small off
  have h4 := ratSize_nat_small (stride * i)
  have h5 := ratSize_nat_small (stride * i + off)
  have : i ≤ stride * i := Nat.le_mul_of_pos_left i hs1
  refine ⟨?_, by rw [hav]; omega⟩
  simp only [addrE, SzLe_add, SzLe_mul, SzLe_c, SzLe_r, ev_mul, ev_c, ev_r, hi]
  rw [← Nat.cast_mul]
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega⟩

def rB : St :=
  .seq (sSet 22 (.ld (addrE 8 0 20))) (.seq (rpow 22 23) (sStore (addrE 8 3 20) (.r 23)))

def roundAll : St := sFor 20 10 rB

end RamKit

end

-- ===== Solutions.Work.RamJob =====
section
/-!
# `jobCore`: the certified guess `Λ_j`, the level of job `j`, its threshold and group speed

Inputs: `r10 = m`, `r11 = j`, `r13 = top`, `r14 = K`; `P l` at `8l+1`, `sb i` at `8i+3`.
Outputs: `r15 = Λ`, `r16 = lev`, `r17 = qr top lev`, `r18 = qS m sb (qr top lev)`.
Clobbers `15..18`, `20`, `41..52`.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM CMProof

namespace RamKit

/-! ## Frames -/

/-- Registers satisfying `P` are kept; the rest of the non-register state too. -/
def Fk (P : ℕ → Prop) (s t : State) : Prop :=
  (∀ x < 1000, P x → t.regs x = s.regs x) ∧ t.mem = s.mem ∧ t.inPos = s.inPos ∧
    t.out = s.out ∧ t.coins = s.coins ∧ t.halted = s.halted

theorem Fk.refl (P : ℕ → Prop) (s : State) : Fk P s s := ⟨fun _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Fk.trans {P : ℕ → Prop} {a b c : State} (h1 : Fk P a b) (h2 : Fk P b c) : Fk P a c :=
  ⟨fun x hx hp => (h2.1 x hx hp).trans (h1.1 x hx hp), h2.2.1.trans h1.2.1,
    h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
    h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

theorem Fk.mono {P Q : ℕ → Prop} (hPQ : ∀ x, Q x → P x) {a b : State} (h : Fk P a b) : Fk Q a b :=
  ⟨fun x hx hq => h.1 x hx (hPQ x hq), h.2⟩

theorem Fk_set (P : ℕ → Prop) (inp : List Bool) (ω : ℕ → Bool) (d : ℕ) (hd : d < 1000)
    (hPd : ¬ P d) (e : Ex) (he : e.wf TB) (s : State) : Fk P s (setS inp ω d e s) := by
  obtain ⟨_, _, fr, m, p, o, c, hl, _⟩ := setS_spec inp ω d e s he (by unfold TB; omega)
  exact ⟨fun x hx hp => fr x (by unfold TB; omega) (fun h => hPd (h ▸ hp)), m, p, o, c, hl⟩

theorem Fk_cond (P : ℕ → Prop) (inp : List Bool) (ω : ℕ → Bool) (e : Ex) (he : e.wf TB)
    (s : State) : Fk P s (condS inp ω e s) := by
  obtain ⟨_, _, sa, _⟩ := condS_spec inp ω e s he
  exact ⟨fun x hx _ => sa.regs x (by unfold TB; omega), sa.mem, sa.inPos, sa.out, sa.coins,
    sa.halted⟩

theorem Fk_jmp (P : ℕ → Prop) (s : State) : Fk P s (jmp s) :=
  ⟨fun x hx _ => jmp_regs s x hx, rfl, rfl, rfl, rfl, rfl⟩

/-- Build `Fk` from a scan-loop frame clobbering `20` and `res`. -/
theorem Fk_of_scan (P : ℕ → Prop) (res : ℕ) (h20 : ¬ P 20) (hres : ¬ P res) (s t : State)
    (h1 : ∀ r < 1000, r ≠ 20 → r ≠ res → t.regs r = s.regs r) (h2 : t.mem = s.mem)
    (h3 : t.inPos = s.inPos) (h4 : t.out = s.out) (h5 : t.coins = s.coins)
    (h6 : t.halted = false) (hs : s.halted = false) : Fk P s t :=
  ⟨fun x hx hp => h1 x hx (fun h => h20 (h ▸ hp)) (fun h => hres (h ▸ hp)), h2, h3, h4, h5,
    h6.trans hs.symm⟩

/-! ## Setting a flag on a condition -/

theorem flagIf_spec (inp : List Bool) (ω : ℕ → Bool) (e : Ex) (he : e.wf TB) (d : ℕ)
    (hd : d < 1000) (t : State) (W : ℕ) (hW : e.SzLe t W) (hv : ratSize (e.ev t) ≤ W)
    (h1 : 3 ≤ W) :
    ∃ t', Exec inp ω (sIf e (.code []) (sSet d (.c 1))) t t' ∧
      t'.regs d = (if e.ev t ≤ 0 then t.regs d else 1) ∧ Fk (fun x => x ≠ d) t t' ∧
      t'.cost ≤ t.cost + (e.nodes + 1) * (2 * W + 6) + W + 7 := by
  have hdT : d < TB := by unfold TB; omega
  have w1 : (Ex.c 1).wf TB := trivial
  set u := condS inp ω e t with hu
  have cu : u.cost ≤ t.cost + e.nodes * (2 * W + 6) + W + 1 := condS_cost_le inp ω e t he W hW hv
  have fu : Fk (fun x => x ≠ d) t u := Fk_cond _ inp ω e he t
  by_cases hle : e.ev t ≤ 0
  · refine ⟨u, ?_, ?_, fu, ?_⟩
    · have := exec_if_le (inp := inp) (ω := ω) e he (.code []) (sSet d (.c 1)) t (runP inp ω [] u)
        hle (.code [] u (by simp))
      simpa [runP] using this
    · rw [if_pos hle, hu]; exact condS_regs _ _ _ _ he d hdT
    · have : (e.nodes + 1) * (2 * W + 6) = e.nodes * (2 * W + 6) + (2 * W + 6) := by ring
      omega
  · have hgt : 0 < e.ev t := lt_of_not_ge hle
    set z := setS inp ω d (.c 1) u with hz
    refine ⟨jmp z, exec_if_gt e he _ _ t z hgt (exec_set d _ u w1 hdT), ?_, ?_, ?_⟩
    · rw [if_neg hle, jmp_regs _ _ hd, hz, setS_regs_self _ _ _ _ _ w1 hdT, ev_c]
    · exact (fu.trans (Fk_set _ inp ω d hd (by simp) _ w1 u)).trans (Fk_jmp _ z)
    · have cz : z.cost ≤ u.cost + 1 * (2 * W + 6) :=
        setS_cost_le inp ω d _ u w1 hdT W (by simp [ratSize_one']; omega)
      rw [jmp_cost']
      have : (e.nodes + 1) * (2 * W + 6) = e.nodes * (2 * W + 6) + (2 * W + 6) := by ring
      omega

/-! ## One step of the certificate test -/

/-- Test step `k` (`r46 = qr top k`): flag `r44` if `qBig P j (r46/2 · T) > T · qS m sb r46`. -/
def okBody : St :=
  .seq (sSet 47 (.mul (.div (.r 46) (.c 2)) (.r 15))) (.seq (bigLoop 47 48) (.seq (sLoop 46 49)
    (.seq (sIf (.sub (.r 48) (.mul (.r 15) (.r 49))) (.code []) (sSet 44 (.c 1)))
      (.seq (sSet 46 (.div (.r 46) (.c 2))) (sSet 45 (.add (.r 45) (.c 1)))))))

theorem qBig_size (P : ℕ → ℚ) (j G : ℕ) (hPG : ∀ l < j, ratSize (P l) ≤ G) (th : ℚ) :
    ratSize (qBig P j th) ≤ 2 * (j * G) + 3 :=
  psum_size _ j G fun l hl => (ratSize_ite_le _ _).trans (hPG l hl)

/-! ## The certificate test `qOK2` -/

def okTest : St :=
  .seq (sSet 44 (.c 0)) (.seq (sSet 45 (.c 1)) (.seq (sSet 46 (.r 13))
    (sWhile (.sub (.r 14) (.r 45)) okBody)))

theorem qr_succ (top : ℚ) (k : ℕ) (hk : 1 ≤ k) : qr top (k + 1) = qr top k / 2 := by
  unfold qr
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [Nat.add_sub_cancel_left, show 1 + n + 1 - 1 = n + 1 by omega, pow_succ]
  rw [div_div]

theorem qr_size (top : ℚ) (B k : ℕ) (hk : k ≤ B + 1) (ht : ratSize top ≤ B) :
    ratSize (qr top k) ≤ 2 * B + 3 := by
  unfold qr
  have h1 := ratSize_div_le top ((2 : ℚ) ^ (k - 1))
  have h2 : ratSize ((2 : ℚ) ^ (k - 1)) = (k - 1) + 3 := by
    have := ratSize_two_zpow ((k - 1 : ℕ) : ℤ)
    rw [zpow_natCast] at this; rw [this]; simp
  omega

/-! ## The search for `Λ_j = 2^Z` -/

def search : St :=
  .seq (pmaxLoop 41) (.seq (sSet 42 (.div (.r 13) (.r 41))) (.seq (rpow 42 43)
    (.seq (sSet 15 (.div (.c 1) (.r 43))) (.seq okTest
      (sWhile (.r 44) (.seq (sSet 15 (.mul (.c 2) (.r 15))) okTest))))))

def searchKeep (x : ℕ) : Prop := x ≠ 15 ∧ x ≠ 20 ∧ (x < 41 ∨ 49 < x)

theorem Fk_of_FrR (P : ℕ → Prop) (r : ℕ) (hr : ¬ P r) (s t : State) (h : FrR r s t)
    (hs : s.halted = false) : Fk P s t :=
  ⟨fun x hx hp => h.1 x hx (fun e => hr (e ▸ hp)), h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.trans hs.symm⟩

/-! ## The level of job `j` -/

def levBody : St :=
  .seq (sIf (.sub (.r 50) (.mul (.r 52) (.r 15))) (.seq (sSet 16 (.r 51)) (sSet 17 (.r 52))) (.code []))
    (.seq (sSet 52 (.div (.r 52) (.c 2))) (sSet 51 (.add (.r 51) (.c 1))))

def levLoop : St :=
  .seq (sSet 16 (.c 1)) (.seq (sSet 17 (.r 13)) (.seq (sSet 51 (.c 1)) (.seq (sSet 52 (.r 13))
    (sWhile (.sub (.add (.r 14) (.c 1)) (.r 51)) levBody))))

def levKeep (x : ℕ) : Prop := x ≠ 16 ∧ x ≠ 17 ∧ x ≠ 51 ∧ x ≠ 52

theorem levLoop_spec (inp : List Bool) (ω : ℕ → Bool) (K B : ℕ) (top lam pj : ℚ) (s : State)
    (htopr : s.regs 13 = top) (hKr : s.regs 14 = K) (h15 : s.regs 15 = lam)
    (h50 : s.regs 50 = pj) (hKB : K ≤ B) (htopB : ratSize top ≤ B)
    (hlamB : ratSize lam ≤ 4 * B + 5) (hpjB : ratSize pj ≤ B) (hh : s.halted = false) :
    ∃ t', Exec inp ω levLoop s t' ∧ t'.regs 16 = (qLevAux top lam pj K : ℚ) ∧
      t'.regs 17 = qr top (qLevAux top lam pj K) ∧ Fk levKeep s t' ∧
      t'.cost ≤ s.cost + (B + 2) * (3000 * (B + 2)) := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  obtain ⟨W, hW⟩ : ∃ W, W = 20 * B + 40 := ⟨_, rfl⟩
  have w1 : (Ex.c 1).wf TB := trivial
  have w13 : (Ex.r 13).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have we : (Ex.sub (.add (.r 14) (.c 1)) (.r 51)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have wc : (Ex.sub (.r 50) (.mul (.r 52) (.r 15))).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have w51 : (Ex.r 51).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have w52 : (Ex.r 52).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have wd : (Ex.div (.r 52) (.c 2)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have wa : (Ex.add (.r 51) (.c 1)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  set u1 := setS inp ω 16 (.c 1) s with hu1
  set u2 := setS inp ω 17 (.r 13) u1 with hu2
  set u3 := setS inp ω 51 (.c 1) u2 with hu3
  set u4 := setS inp ω 52 (.r 13) u3 with hu4
  have fu : Fk levKeep s u4 :=
    (((Fk_set _ inp ω 16 (by norm_num) (by simp [levKeep]) _ w1 s).trans
      (Fk_set _ inp ω 17 (by norm_num) (by simp [levKeep]) _ w13 u1)).trans
      (Fk_set _ inp ω 51 (by norm_num) (by simp [levKeep]) _ w1 u2)).trans
      (Fk_set _ inp ω 52 (by norm_num) (by simp [levKeep]) _ w13 u3)
  have e13 : u1.regs 13 = top := by simp (maxDischargeDepth := 8) [hu1, hTB, htopr]
  have e13' : u3.regs 13 = top := by simp (maxDischargeDepth := 8) [hu3, hu2, hu1, hTB, htopr]
  have cu : u4.cost ≤ s.cost + 4 * (2 * W + 6) := by
    have c1 : u1.cost ≤ s.cost + 1 * (2 * W + 6) :=
      setS_cost_le inp ω 16 _ s w1 (hTB 16 (by norm_num)) W (by simp [ratSize_one']; omega)
    have c2 : u2.cost ≤ u1.cost + 1 * (2 * W + 6) :=
      setS_cost_le inp ω 17 _ u1 w13 (hTB 17 (by norm_num)) W (by simp only [SzLe_r, e13]; omega)
    have c3 : u3.cost ≤ u2.cost + 1 * (2 * W + 6) :=
      setS_cost_le inp ω 51 _ u2 w1 (hTB 51 (by norm_num)) W (by simp [ratSize_one']; omega)
    have c4 : u4.cost ≤ u3.cost + 1 * (2 * W + 6) :=
      setS_cost_le inp ω 52 _ u3 w13 (hTB 52 (by norm_num)) W (by simp only [SzLe_r, e13']; omega)
    omega
  have v16 : u4.regs 16 = 1 := by simp (maxDischargeDepth := 8) [hu4, hu3, hu2, hu1, hTB]
  have v17 : u4.regs 17 = top := by simp (maxDischargeDepth := 8) [hu4, hu3, hu2, hu1, hTB, htopr]
  have v51 : u4.regs 51 = 1 := by simp (maxDischargeDepth := 8) [hu4, hu3, hu2, hu1, hTB]
  have v52 : u4.regs 52 = top := by simp (maxDischargeDepth := 8) [hu4, hu3, hu2, hu1, hTB, htopr]
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = 2500 * (B + 2) := ⟨_, rfl⟩
  let I : ℕ → State → Prop := fun i t => i ≤ K ∧ t.regs 51 = ((i + 1 : ℕ) : ℚ) ∧
    t.regs 52 = qr top (i + 1) ∧ t.regs 16 = (qLevAux top lam pj i : ℚ) ∧
    t.regs 17 = qr top (qLevAux top lam pj i) ∧ Fk levKeep s t
  have hI0 : I 0 u4 := by
    refine ⟨by omega, ?_, ?_, ?_, ?_, fu⟩
    · show u4.regs 51 = ((0 + 1 : ℕ) : ℚ); rw [v51]; simp
    · show u4.regs 52 = qr top (0 + 1); rw [v52, qr_one]
    · show u4.regs 16 = (qLevAux top lam pj 0 : ℚ); rw [v16]; simp [qLevAux]
    · show u4.regs 17 = qr top (qLevAux top lam pj 0); rw [v17]; simp [qLevAux, qr_one]
  have hkeep : ∀ t, Fk levKeep s t → t.regs 14 = K ∧ t.regs 15 = lam ∧ t.regs 50 = pj := by
    intro t hf
    exact ⟨by rw [hf.1 14 (by norm_num) (by simp [levKeep]), hKr],
      by rw [hf.1 15 (by norm_num) (by simp [levKeep]), h15],
      by rw [hf.1 50 (by norm_num) (by simp [levKeep]), h50]⟩
  have hcond : ∀ i t, I i t → (condS inp ω (.sub (.add (.r 14) (.c 1)) (.r 51)) t).cost ≤
      t.cost + 8 * (2 * W + 6) + W + 1 := by
    intro i t ⟨hi, h51, _, _, _, hf⟩
    obtain ⟨e14, _, _⟩ := hkeep t hf
    have sK := ratSize_nat_small K
    have sI := ratSize_nat_small (i + 1)
    have sK1 : ratSize ((K : ℚ) + 1) ≤ B + 3 := by
      have : ((K : ℚ) + 1) = ((K + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [this]; have := ratSize_nat_small (K + 1); omega
    have sD := ratSize_sub_le ((K : ℚ) + 1) ((i + 1 : ℕ) : ℚ)
    have := condS_cost_le inp ω _ t we W
      (by simp only [SzLe_sub, SzLe_add, SzLe_r, SzLe_c, ev_add, ev_r, ev_c]
          rw [e14, h51, ratSize_one']
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega)
      (by simp only [ev_sub, ev_add, ev_r, ev_c]; rw [e14, h51]; omega)
    simp only [Ex.nodes] at this
    omega
  have hstep : ∀ i t, I i t → t.halted = false →
      0 < (Ex.sub (.add (.r 14) (.c 1)) (.r 51)).ev t → i < K ∧
      ∃ t', Exec inp ω levBody (condS inp ω (.sub (.add (.r 14) (.c 1)) (.r 51)) t) t' ∧
        I (i + 1) (jmp t') ∧ (jmp t').cost ≤ t.cost + Bd := by
    intro i t ⟨hi, h51, h52, h16, h17, hf⟩ hth hgt
    obtain ⟨e14, e15, e50⟩ := hkeep t hf
    have hiK : i < K := by
      simp only [ev_sub, ev_add, ev_r, ev_c, e14, h51] at hgt
      push_cast at hgt
      have : (i : ℚ) < K := by linarith
      exact_mod_cast this
    refine ⟨hiK, ?_⟩
    set t0 := condS inp ω (.sub (.add (.r 14) (.c 1)) (.r 51)) t with ht0
    have f0 : Fk levKeep t t0 := Fk_cond _ inp ω _ we t
    have r0 : ∀ x < 1000, t0.regs x = t.regs x := fun x hx => condS_regs _ _ _ _ we x (hTB x hx)
    have hc0 := hcond i t ⟨hi, h51, h52, h16, h17, hf⟩
    rw [← ht0] at hc0
    have sR := qr_size top B (i + 1) (by omega) htopB
    have sR2 := qr_size top B (i + 2) (by omega) htopB
    have sRl := ratSize_mul_le (qr top (i + 1)) lam
    have sD := ratSize_sub_le pj (qr top (i + 1) * lam)
    have sI := ratSize_nat_small (i + 1)
    -- the conditional update
    obtain ⟨t1, ex1, v16', v17', f1, c1⟩ : ∃ t1, Exec inp ω
        (sIf (.sub (.r 50) (.mul (.r 52) (.r 15))) (.seq (sSet 16 (.r 51)) (sSet 17 (.r 52)))
          (.code [])) t0 t1 ∧
        t1.regs 16 = (qLevAux top lam pj (i + 1) : ℚ) ∧
        t1.regs 17 = qr top (qLevAux top lam pj (i + 1)) ∧
        Fk (fun x => x ≠ 16 ∧ x ≠ 17) t0 t1 ∧ t1.cost ≤ t0.cost + 9 * (2 * W + 6) + W + 7 := by
      have hcv : (Ex.sub (.r 50) (.mul (.r 52) (.r 15))).ev t0 = pj - qr top (i + 1) * lam := by
        simp only [ev_sub, ev_mul, ev_r]; rw [r0 50 (by norm_num), r0 52 (by norm_num),
          r0 15 (by norm_num), e50, h52, e15]
      set c0 := condS inp ω (.sub (.r 50) (.mul (.r 52) (.r 15))) t0 with hc0d
      have fc : Fk (fun x => x ≠ 16 ∧ x ≠ 17) t0 c0 := Fk_cond _ inp ω _ wc t0
      have rc : ∀ x < 1000, c0.regs x = t0.regs x := fun x hx => condS_regs _ _ _ _ wc x (hTB x hx)
      have cc : c0.cost ≤ t0.cost + 7 * (2 * W + 6) + W + 1 := by
        have := condS_cost_le inp ω _ t0 wc W
          (by simp only [SzLe_sub, SzLe_mul, SzLe_r, ev_mul, ev_r]
              rw [r0 50 (by norm_num), r0 52 (by norm_num), r0 15 (by norm_num), e50, h52, e15]
              refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> omega)
          (by rw [hcv]; omega)
        simpa [Ex.nodes] using this
      by_cases hle : pj ≤ qr top (i + 1) * lam
      · have hq : qLevAux top lam pj (i + 1) = i + 1 := by simp [qLevAux, hle]
        set c1 := setS inp ω 16 (.r 51) c0 with hc1
        set c2 := setS inp ω 17 (.r 52) c1 with hc2
        refine ⟨c2, exec_if_le _ wc _ _ t0 c2 (by rw [hcv]; linarith)
          (.seq (exec_set 16 _ c0 w51 (hTB 16 (by norm_num))) (exec_set 17 _ c1 w52 (hTB 17 (by norm_num)))),
          ?_, ?_, ?_, ?_⟩
        · rw [hq, hc2, setS_regs_ne _ _ _ _ _ w52 (hTB 17 (by norm_num)) 16 (hTB 16 (by norm_num))
            (by norm_num), hc1, setS_regs_self _ _ _ _ _ w51 (hTB 16 (by norm_num)), ev_r,
            rc 51 (by norm_num), r0 51 (by norm_num), h51]
        · rw [hq, hc2, setS_regs_self _ _ _ _ _ w52 (hTB 17 (by norm_num)), ev_r, hc1,
            setS_regs_ne _ _ _ _ _ w51 (hTB 16 (by norm_num)) 52 (hTB 52 (by norm_num)) (by norm_num),
            rc 52 (by norm_num), r0 52 (by norm_num), h52]
        · exact (fc.trans (Fk_set _ inp ω 16 (by norm_num) (by simp) _ w51 c0)).trans
            (Fk_set _ inp ω 17 (by norm_num) (by simp) _ w52 c1)
        · have k1 : c1.cost ≤ c0.cost + 1 * (2 * W + 6) :=
            setS_cost_le inp ω 16 _ c0 w51 (hTB 16 (by norm_num)) W
              (by simp only [SzLe_r]; rw [rc 51 (by norm_num), r0 51 (by norm_num), h51]; omega)
          have k2 : c2.cost ≤ c1.cost + 1 * (2 * W + 6) :=
            setS_cost_le inp ω 17 _ c1 w52 (hTB 17 (by norm_num)) W
              (by simp only [SzLe_r]
                  rw [hc1, setS_regs_ne _ _ _ _ _ w51 (hTB 16 (by norm_num)) 52 (hTB 52 (by norm_num))
                    (by norm_num), rc 52 (by norm_num), r0 52 (by norm_num), h52]; omega)
          omega
      · have hq : qLevAux top lam pj (i + 1) = qLevAux top lam pj i := by simp [qLevAux, hle]
        have hgt0 : 0 < (Ex.sub (.r 50) (.mul (.r 52) (.r 15))).ev t0 := by
          rw [hcv]; linarith [lt_of_not_ge hle]
        refine ⟨jmp (runP inp ω [] c0), exec_if_gt _ wc _ _ t0 _ hgt0 (.code [] c0 (by simp)),
          ?_, ?_, ?_, ?_⟩
        · rw [hq, jmp_regs _ _ (by norm_num)]; simp only [runP]
          rw [rc 16 (by norm_num), r0 16 (by norm_num), h16]
        · rw [hq, jmp_regs _ _ (by norm_num)]; simp only [runP]
          rw [rc 17 (by norm_num), r0 17 (by norm_num), h17]
        · exact fc.trans (Fk_jmp _ _)
        · rw [jmp_cost']; simp only [runP]; omega
    -- R := R/2, k := k+1
    have e52 : t1.regs 52 = qr top (i + 1) := by
      rw [f1.1 52 (by norm_num) (by simp), r0 52 (by norm_num), h52]
    have e51 : t1.regs 51 = ((i + 1 : ℕ) : ℚ) := by
      rw [f1.1 51 (by norm_num) (by simp), r0 51 (by norm_num), h51]
    set t2 := setS inp ω 52 (.div (.r 52) (.c 2)) t1 with ht2
    set t3 := setS inp ω 51 (.add (.r 51) (.c 1)) t2 with ht3
    have e51' : t2.regs 51 = ((i + 1 : ℕ) : ℚ) := by
      rw [ht2, setS_regs_ne _ _ _ _ _ wd (hTB 52 (by norm_num)) 51 (hTB 51 (by norm_num))
        (by norm_num), e51]
    have c2 : t2.cost ≤ t1.cost + 4 * (2 * W + 6) := by
      have := setS_cost_le inp ω 52 _ t1 wd (hTB 52 (by norm_num)) W
        (by simp only [SzLe_div, SzLe_r, SzLe_c, ev_r, ev_c]; rw [e52, ratSize_two]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
      simpa [Ex.nodes] using this
    have c3 : t3.cost ≤ t2.cost + 4 * (2 * W + 6) := by
      have := setS_cost_le inp ω 51 _ t2 wa (hTB 51 (by norm_num)) W
        (by simp only [SzLe_add, SzLe_r, SzLe_c, ev_r, ev_c]; rw [e51', ratSize_one']
            refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
      simpa [Ex.nodes] using this
    refine ⟨t3, .seq ex1 (.seq (exec_set 52 _ t1 wd (hTB 52 (by norm_num)))
      (exec_set 51 _ t2 wa (hTB 51 (by norm_num)))), ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [jmp_regs _ _ (by norm_num), ht3, setS_regs_self _ _ _ _ _ wa (hTB 51 (by norm_num))]
      simp only [ev_add, ev_r, ev_c]; rw [e51']; push_cast; ring
    · rw [jmp_regs _ _ (by norm_num), ht3, setS_regs_ne _ _ _ _ _ wa (hTB 51 (by norm_num)) 52
        (hTB 52 (by norm_num)) (by norm_num), ht2, setS_regs_self _ _ _ _ _ wd (hTB 52 (by norm_num))]
      simp only [ev_div, ev_r, ev_c]; rw [e52, qr_succ top (i + 1) (by omega)]
    · rw [jmp_regs _ _ (by norm_num), ht3, setS_regs_ne _ _ _ _ _ wa (hTB 51 (by norm_num)) 16
        (hTB 16 (by norm_num)) (by norm_num), ht2, setS_regs_ne _ _ _ _ _ wd (hTB 52 (by norm_num)) 16
        (hTB 16 (by norm_num)) (by norm_num), v16']
    · rw [jmp_regs _ _ (by norm_num), ht3, setS_regs_ne _ _ _ _ _ wa (hTB 51 (by norm_num)) 17
        (hTB 17 (by norm_num)) (by norm_num), ht2, setS_regs_ne _ _ _ _ _ wd (hTB 52 (by norm_num)) 17
        (hTB 17 (by norm_num)) (by norm_num), v17']
    · exact (((hf.trans f0).trans (Fk.mono (fun x hx => ⟨hx.1, hx.2.1⟩) f1)).trans
        ((Fk_set _ inp ω 52 (by norm_num) (by simp [levKeep]) _ wd t1).trans
          (Fk_set _ inp ω 51 (by norm_num) (by simp [levKeep]) _ wa t2))).trans (Fk_jmp _ t3)
    · rw [jmp_cost', hBd]; omega
  obtain ⟨i, s0, hin, hex, ⟨hi, h51, h52, h16, h17, hf⟩, hle, hcost⟩ :=
    while_cnt I _ we levBody Bd K hstep (fun i t hI => (hcond i t hI).trans (by rw [hBd]; omega))
      u4 hI0 (by rw [fu.2.2.2.2.2, hh])
  have hiK : i = K := by
    obtain ⟨e14, _, _⟩ := hkeep s0 hf
    simp only [ev_sub, ev_add, ev_r, ev_c, e14, h51] at hle
    push_cast at hle
    have : (K : ℚ) ≤ i := by linarith
    have : K ≤ i := by exact_mod_cast this
    omega
  subst hiK
  refine ⟨_, .seq (exec_set 16 _ s w1 (hTB 16 (by norm_num))) (.seq (exec_set 17 _ u1 w13
    (hTB 17 (by norm_num))) (.seq (exec_set 51 _ u2 w1 (hTB 51 (by norm_num)))
    (.seq (exec_set 52 _ u3 w13 (hTB 52 (by norm_num))) hex))), ?_, ?_, ?_, ?_⟩
  · rw [condS_regs _ _ _ _ we 16 (hTB 16 (by norm_num)), h16]
  · rw [condS_regs _ _ _ _ we 17 (hTB 17 (by norm_num)), h17]
  · exact hf.trans (Fk_cond _ inp ω _ we s0)
  · have hcc : (i + 1) * Bd ≤ (B + 1) * Bd := Nat.mul_le_mul_right _ (by omega)
    have e : (B + 2) * (3000 * (B + 2)) = (B + 1) * (2500 * (B + 2)) + 2500 * (B + 2) +
        (B + 2) * (500 * (B + 2)) := by ring
    have e2 : 4 * (2 * W + 6) ≤ (B + 2) * (500 * (B + 2)) := by
      rw [hW]; nlinarith
    rw [hBd] at hcc hcost
    omega

/-! ## `jobCore` -/

/-- `Λ_j`: `0` for the first job, `2^Z` otherwise. -/
noncomputable def lamOf (j : ℕ) (Z : ℤ) : ℚ := if j = 0 then 0 else (2 : ℚ) ^ Z

def jobCore : St :=
  .seq (sSet 50 (.ld (addrE 8 1 11))) (.seq (sIf (.r 11) (sSet 15 (.c 0)) search)
    (.seq levLoop (sLoop 17 18)))

def jcKeep (x : ℕ) : Prop :=
  x ≠ 15 ∧ x ≠ 16 ∧ x ≠ 17 ∧ x ≠ 18 ∧ x ≠ 20 ∧ (x < 41 ∨ 52 < x)

theorem qLevAux_le (top lam p : ℚ) (k : ℕ) : qLevAux top lam p k ≤ max 1 k := by
  induction k with
  | zero => simp [qLevAux]
  | succ k ih => simp only [qLevAux]; split_ifs <;> omega

theorem qLevAux_pos (top lam p : ℚ) (k : ℕ) : 1 ≤ qLevAux top lam p k := by
  induction k with
  | zero => simp [qLevAux]
  | succ k ih => simp only [qLevAux]; split_ifs <;> omega

theorem qz0_abs (m j B : ℕ) (sb P : ℕ → ℚ) (hpm0 : 0 < pmax P j) (hpmB : ratSize (pmax P j) ≤ B + 2)
    (htop0 : 0 < pmax sb m) (htopB : ratSize (pmax sb m) ≤ B) :
    (qz0 m sb P j).natAbs ≤ 2 * B + 1 := by
  have hq0 : 0 < pmax sb m / pmax P j := div_pos htop0 hpm0
  have hLB := log_natAbs_le _ hq0
  have hqB := ratSize_div_le (pmax sb m) (pmax P j)
  have : qz0 m sb P j = -Int.log 2 (pmax sb m / pmax P j) := by
    unfold qz0
    rw [show pmax P j / pmax sb m = (pmax sb m / pmax P j)⁻¹ by rw [inv_div], Int.clog_inv]
  rw [this, Int.natAbs_neg]; omega

end RamKit

end

-- ===== Solutions.Work.RamSel =====
section
/-!
# Conditional update, and the machine-selection loop of the sampler

`selLoop`: with `thr = r17`, the sample `V = r34`, rounded speeds `sb i` at cells `8i+3`
(`i < m = r10`): weights `w i = [thr ≤ sb i] sb i / thr`, prefix sums `C k = ∑_{i<k} w i`;
the selected machine is `r62 = #{i < m | C (i+1) ≤ V}`. Scratch registers `60, 61, 62`.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

/-- `if e ≤ 0 then r[d] := f`. -/
theorem ifSet_spec (inp : List Bool) (ω : ℕ → Bool) (e f : Ex) (d : ℕ) (he : e.wf TB)
    (hf : f.wf TB) (hd0 : d < 1000) (t : State) (hh : t.halted = false) (W : ℕ)
    (heW : e.SzLe t W) (hevW : ratSize (e.ev t) ≤ W) (hfW : f.SzLe t W) :
    ∃ t', Exec inp ω (sIf e (sSet d f) (.code [])) t t' ∧
      t'.regs d = (if e.ev t ≤ 0 then f.ev t else t.regs d) ∧
      (∀ x < 1000, x ≠ d → t'.regs x = t.regs x) ∧ t'.mem = t.mem ∧ t'.inPos = t.inPos ∧
      t'.out = t.out ∧ t'.coins = t.coins ∧ t'.halted = false ∧
      t'.cost ≤ t.cost + (e.nodes + f.nodes) * (2 * W + 6) + W + 7 := by
  have hd : d < TB := by unfold TB; omega
  obtain ⟨pa, va, sa, ca⟩ := condS_spec inp ω e t he
  set u := condS inp ω e t with hu
  have cu := condS_cost_le inp ω e t he W heW hevW
  rw [← hu] at cu
  have hfu : f.ev u = f.ev t := Ex.ev_same hf sa
  have hcu : f.cost u = f.cost t := Ex.cost_same hf sa
  have hfc := Ex.cost_le f t W hfW
  by_cases hle : e.ev t ≤ 0
  · refine ⟨setS inp ω d f u, exec_if_le e he _ _ t _ hle (exec_set d f u hf hd), ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [if_pos hle, setS_regs_self _ _ _ _ _ hf hd, hfu]
    · intro x hx hxd
      have hx' : x < TB := by unfold TB; omega
      rw [setS_regs_ne _ _ _ _ _ hf hd x hx' hxd]; exact sa.regs x hx'
    · rw [setS_mem _ _ _ _ _ hf hd]; exact sa.mem
    · rw [setS_inPos _ _ _ _ _ hf hd]; exact sa.inPos
    · rw [setS_out _ _ _ _ _ hf hd]; exact sa.out
    · rw [setS_coins _ _ _ _ _ hf hd]; exact sa.coins
    · rw [setS_halted _ _ _ _ _ hf hd, sa.halted, hh]
    · rw [setS_cost _ _ _ _ _ hf hd, hcu]
      have : (e.nodes + f.nodes) * (2 * W + 6) = e.nodes * (2 * W + 6) + f.nodes * (2 * W + 6) := by
        ring
      omega
  · have hgt : 0 < e.ev t := lt_of_not_ge hle
    have hx : Exec inp ω (sIf e (sSet d f) (.code [])) t (jmp (runP inp ω [] u)) :=
      exec_if_gt e he _ _ t _ hgt (.code [] u (by simp))
    simp only [runP] at hx
    refine ⟨jmp u, hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_neg hle]
      simp only [jmp, Finsupp.update_apply]
      have : d ≠ JR := by unfold JR; omega
      rw [if_neg this]; exact sa.regs d hd
    · intro x hx' _
      simp only [jmp, Finsupp.update_apply]
      have : x ≠ JR := by unfold JR; omega
      rw [if_neg this]; exact sa.regs x (by unfold TB; omega)
    · exact sa.mem
    · exact sa.inPos
    · exact sa.out
    · exact sa.coins
    · rw [jmp_halted, sa.halted, hh]
    · rw [jmp_cost']
      have : e.nodes * (2 * W + 6) ≤ (e.nodes + f.nodes) * (2 * W + 6) :=
        Nat.mul_le_mul_right _ (by omega)
      omega

def selE1 : Ex := .sub (.r 17) (.ld (addrE 8 3 60))
def selF1 : Ex := .add (.r 61) (.div (.ld (addrE 8 3 60)) (.r 17))
def selE2 : Ex := .sub (.r 61) (.r 34)
def selF2 : Ex := .add (.r 62) (.c 1)

def selBody : St := .seq (sIf selE1 (sSet 61 selF1) (.code [])) (sIf selE2 (sSet 62 selF2) (.code []))

def selLoop : St := .seq (sSet 61 (.c 0)) (.seq (sSet 62 (.c 0)) (sFor 60 10 selBody))

end RamKit

end

-- ===== Solutions.Work.CertPay =====
section
/-!
# The machine payments in rational form
-/

open OnlineSelfishLB Finset

namespace CMProof

variable {m : ℕ}

/-- Expected load of machine `i` under rounded speeds `sb`: `∑_{j<n} P_j x_ij`. -/
noncomputable def qL (m : ℕ) (sb P : ℕ → ℚ) (n i : ℕ) : ℚ :=
  ∑ j ∈ range n, P j * qFrac m sb P j i

/-- Replace the rounded speed of machine `i` by `x`. -/
def sbUpd (sb : ℕ → ℚ) (i : ℕ) (x : ℚ) : ℕ → ℚ := fun k => if k = i then x else sb k

theorem int_clog_cast (q : ℚ) (hq : 0 < q) : Int.clog 2 ((q : ℚ) : ℝ) = Int.clog 2 q := by
  have e1 : Int.clog 2 ((q : ℚ) : ℝ) = -Int.log 2 (((q : ℚ) : ℝ)⁻¹) := by rw [Int.log_inv, neg_neg]
  have e2 : Int.clog 2 q = -Int.log 2 q⁻¹ := by rw [Int.log_inv, neg_neg]
  rw [e1, e2, ← Rat.cast_inv, int_log_cast _ (inv_pos.mpr hq)]

end CMProof

namespace CMProof

variable {m : ℕ}

end CMProof

end

-- ===== Solutions.Work.RamQL =====
section
/-!
# `qLLoop`: the expected load `qL m sb P n i` of machine `i` (register 110)

Inputs: `r10 = m`, `r100 = n`, `r101 = i`, `r14 = K = numGroups m`; sizes `P l` at `8l+1`,
rounded speeds `sb k` at `8k+3`. Recomputes `top = pmax sb m` into `r13`, then for each job
`j < n` runs `jobCore` (with `r11 = j`) and adds `P j · [thr ≤ sb i] sb i / S` to `r110`.
Clobbers `11, 13, 15..18, 20, 41..52, 110, 111`.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM CMProof OnlineSelfishLB

namespace RamKit

def qfE : Ex := .sub (.r 17) (.ld (addrE 8 3 101))
def qfF : Ex := .add (.r 110) (.mul (.ld (addrE 8 1 111)) (.div (.ld (addrE 8 3 101)) (.r 18)))

def qlBody : St := .seq (sSet 11 (.r 111)) (.seq jobCore (sIf qfE (sSet 110 qfF) (.code [])))

def qLLoop : St := .seq (sSet 110 (.c 0)) (.seq topLoop (sFor 111 100 qlBody))

/-- Registers kept by `qLLoop`. -/
def qlKeep (x : ℕ) : Prop := x ≠ 11 ∧ x ≠ 13 ∧ jcKeep x ∧ (x < 110 ∨ 115 < x)

end RamKit

end

-- ===== Solutions.Work.CertB =====
section
open OnlineSelfishLB Finset

namespace CMProof

variable {m : ℕ}

/-! ## The fractional makespan of `certX` -/

end CMProof

end

-- ===== Solutions.Work.CertC =====
section
open OnlineSelfishLB Finset

namespace CMProof

variable {m : ℕ}

/-! ## Machine side: Archer–Tardos payments -/

/-! ## Job side: Myerson fees via Lemma 18 -/

/-! ## The competitive bounds -/

end CMProof

end

-- ===== Solutions.Work.LqA =====
section
/-!
# The `ℓq` mechanism `lqMech`: shares, the certificate test, monotonicity
-/

open OnlineSelfishLB Finset CMProof

namespace LqProof

variable {m : ℕ}

/-! ## Weights -/

/-- The weight `s̄_i^γ`. -/
noncomputable def wt (γ : ℝ) (b : Fin m → ℝ) (i : Fin m) : ℝ := ((2 : ℝ) ^ ex b i) ^ γ

theorem wt_pos (γ : ℝ) (b : Fin m → ℝ) (i : Fin m) : 0 < wt γ b i :=
  Real.rpow_pos_of_pos (two_zpow_pos' _) γ

theorem zr_mono {γ : ℝ} (hγ : 0 ≤ γ) {x y : ℤ} (h : x ≤ y) :
    ((2 : ℝ) ^ x) ^ γ ≤ ((2 : ℝ) ^ y) ^ γ :=
  Real.rpow_le_rpow (two_zpow_pos' _).le ((zpow_le_zpow_iff' _ _).mpr h) hγ

theorem zr_add (γ : ℝ) (x a : ℤ) :
    ((2 : ℝ) ^ (x + a)) ^ γ = ((2 : ℝ) ^ a) ^ γ * ((2 : ℝ) ^ x) ^ γ := by
  rw [zpow_add₀ (by norm_num), Real.mul_rpow (two_zpow_pos' _).le (two_zpow_pos' _).le]; ring

theorem lqCap_eq (γ : ℝ) (b : Fin m → ℝ) (k : ℕ) :
    lqCap γ b k = ∑ i ∈ feasibleSet b k, wt γ b i := rfl

theorem lqCap_nonneg (γ : ℝ) (b : Fin m → ℝ) (k : ℕ) : 0 ≤ lqCap γ b k :=
  Finset.sum_nonneg (fun i _ => (wt_pos γ b i).le)

/-! ## The certificate test -/

theorem lqOK_mono_T {γ : ℝ} (hγ : 0 < γ) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ)
    (hp : ∀ l < j, 0 ≤ p l) {T T' : ℝ} (hT : 0 ≤ T) (hTT : T ≤ T') (h : lqOK γ b p j T) :
    lqOK γ b p j T' := by
  obtain ⟨h0, hk⟩ := h
  refine ⟨fun l hl => le_trans (h0 l hl)
      (mul_le_mul_of_nonneg_left hTT (groupSpeed_pos b 1).le), ?_⟩
  intro k hk1 hkK
  have hsub : (range j).filter (fun l => groupSpeed b (k + 1) * T' < p l) ⊆
      (range j).filter (fun l => groupSpeed b (k + 1) * T < p l) := by
    intro l hl
    simp only [mem_filter, mem_range] at hl ⊢
    refine ⟨hl.1, lt_of_le_of_lt ?_ hl.2⟩
    exact mul_le_mul_of_nonneg_left hTT (groupSpeed_pos b _).le
  have hs0 : 0 ≤ ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T' < p l), p l :=
    Finset.sum_nonneg (fun l hl => hp l (mem_range.mp (mem_filter.mp hl).1))
  have hsle : ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T' < p l), p l ≤
      ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T < p l), p l := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro l hl _
    simp only [mem_filter, mem_range] at hl
    exact hp l hl.1
  calc (∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T' < p l), p l) ^ γ
      ≤ (∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T < p l), p l) ^ γ :=
        Real.rpow_le_rpow hs0 hsle hγ.le
    _ ≤ T ^ γ * lqCap γ b k := hk k hk1 hkK
    _ ≤ T' ^ γ * lqCap γ b k :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hT hTT hγ.le) (lqCap_nonneg γ b k)

/-- Domination: raising rounded speeds keeps the test passing. -/
theorem lqOK_dom (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (hex : ∀ i, ex b i ≤ ex b' i) (p : ℕ → ℝ) (j : ℕ) {T : ℝ}
    (hT : 0 ≤ T) (h : lqOK γ b p j T) : lqOK γ b' p j T := by
  obtain ⟨h0, hk⟩ := h
  have hE : topEx b ≤ topEx b' := by
    obtain ⟨i0, h0'⟩ := exists_ex_top hm b
    rw [← h0']; exact le_trans (hex i0) (ex_le_top b' hb' i0)
  have hg1 : groupSpeed b 1 ≤ groupSpeed b' 1 := by
    rw [groupSpeed_eq, groupSpeed_eq, zpow_le_zpow_iff']; omega
  refine ⟨fun l hl => le_trans (h0 l hl) (mul_le_mul_of_nonneg_right hg1 hT), ?_⟩
  intro k hk1 hkK
  set d := topEx b' - topEx b with hd
  by_cases hkd : (k : ℤ) ≤ d
  · have hempty : (range j).filter (fun l => groupSpeed b' (k + 1) * T < p l) = ∅ := by
      ext l
      simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro hl
      refine le_trans (h0 l hl) (mul_le_mul_of_nonneg_right ?_ hT)
      rw [groupSpeed_eq, groupSpeed_eq, zpow_le_zpow_iff']
      push_cast; omega
    rw [hempty, Finset.sum_empty, Real.zero_rpow hγ.ne']
    exact mul_nonneg (Real.rpow_nonneg hT γ) (lqCap_nonneg γ b' k)
  · push Not at hkd
    set k' := k - d.toNat with hk'
    have hk'1 : 1 ≤ k' := by omega
    have hg : groupSpeed b' (k + 1) = groupSpeed b (k' + 1) := by
      rw [groupSpeed_eq, groupSpeed_eq]; congr 1; push_cast; omega
    have hcap : lqCap γ b k' ≤ lqCap γ b' k := by
      rw [lqCap_eq, lqCap_eq]
      calc ∑ i ∈ feasibleSet b k', wt γ b i
          ≤ ∑ i ∈ feasibleSet b k', wt γ b' i :=
            Finset.sum_le_sum (fun i _ => zr_mono hγ.le (hex i))
        _ ≤ ∑ i ∈ feasibleSet b' k, wt γ b' i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro i hi
              rw [mem_feasibleSet] at hi ⊢
              have := hex i
              omega
            · intro i _ _; exact (wt_pos γ b' i).le
    rw [hg]
    calc (∑ l ∈ (range j).filter (fun l => groupSpeed b (k' + 1) * T < p l), p l) ^ γ
        ≤ T ^ γ * lqCap γ b k' := hk k' hk'1 (by omega)
      _ ≤ T ^ γ * lqCap γ b' k := mul_le_mul_of_nonneg_left hcap (Real.rpow_nonneg hT γ)

/-- Shifting every exponent by `a` rescales the test by `2^a`. -/
theorem lqOK_shift (hm : 0 < m) (γ : ℝ) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (a : ℤ) (hex : ∀ i, ex b' i = ex b i + a) (p : ℕ → ℝ) (j : ℕ)
    (T : ℝ) (hT : 0 ≤ T) : lqOK γ b' p j T ↔ lqOK γ b p j ((2 : ℝ) ^ a * T) := by
  have hE : topEx b' = topEx b + a := by
    apply le_antisymm
    · obtain ⟨i0, h0⟩ := exists_ex_top hm b'
      rw [← h0, hex i0]; have := ex_le_top b hb i0; omega
    · obtain ⟨i0, h0⟩ := exists_ex_top hm b
      rw [← h0]; have := ex_le_top b' hb' i0; rw [hex i0] at this; omega
  have hg : ∀ k, groupSpeed b' k * T = groupSpeed b k * ((2 : ℝ) ^ a * T) := by
    intro k
    rw [groupSpeed_eq, groupSpeed_eq, ← mul_assoc, ← zpow_add₀ (by norm_num), hE]
    congr 2; ring
  have hfs : ∀ k, feasibleSet b' k = feasibleSet b k := by
    intro k; ext i
    rw [mem_feasibleSet, mem_feasibleSet, hE, hex i]; omega
  have hcap : ∀ k, T ^ γ * lqCap γ b' k = ((2 : ℝ) ^ a * T) ^ γ * lqCap γ b k := by
    intro k
    rw [lqCap_eq, lqCap_eq, hfs, Finset.mul_sum, Finset.mul_sum,
      Real.mul_rpow (two_zpow_pos' _).le hT]
    apply Finset.sum_congr rfl; intro i _
    unfold wt
    rw [hex i, zr_add]; ring
  unfold lqOK
  simp only [hg, hcap]

theorem lqOK_large (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ)
    (T : ℝ) (hT : 0 ≤ T) (hbig : ∀ l < j, p l ≤ groupSpeed b (numGroups m) * T) :
    lqOK γ b p j T := by
  have hgK : ∀ k, 1 ≤ k → k ≤ numGroups m → groupSpeed b (numGroups m) ≤ groupSpeed b k := by
    intro k hk hkK
    rw [groupSpeed_eq, groupSpeed_eq, zpow_le_zpow_iff']; omega
  refine ⟨fun l hl => le_trans (hbig l hl) (mul_le_mul_of_nonneg_right
    (hgK 1 le_rfl (by unfold numGroups; omega)) hT), ?_⟩
  intro k hk1 hkK
  have hempty : (range j).filter (fun l => groupSpeed b (k + 1) * T < p l) = ∅ := by
    ext l
    simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and, not_lt]
    intro hl
    exact le_trans (hbig l hl) (mul_le_mul_of_nonneg_right (hgK (k + 1) (by omega) hkK) hT)
  rw [hempty, Finset.sum_empty, Real.zero_rpow hγ.ne']
  exact mul_nonneg (Real.rpow_nonneg hT γ) (lqCap_nonneg γ b k)

/-- The set of passing exponents. -/
def zsetQ (γ : ℝ) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : Set ℤ :=
  {z : ℤ | lqOK γ b p j ((2 : ℝ) ^ z)}

theorem zsetQ_nonempty (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) (b : Fin m → ℝ) (p : ℕ → ℝ)
    (j : ℕ) : (zsetQ γ b p j).Nonempty := by
  set M := ∑ l ∈ range j, |p l| with hM
  have hg := groupSpeed_pos b (numGroups m)
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun l _ => abs_nonneg _)
  have hpos : 0 < (M + 1) / groupSpeed b (numGroups m) := div_pos (by linarith) hg
  set z := Int.clog 2 ((M + 1) / groupSpeed b (numGroups m)) with hz
  have hz' := (le_zpow_iff hpos z).mpr le_rfl
  refine ⟨z, lqOK_large hm hγ b p j _ (two_zpow_pos' z).le ?_⟩
  intro l hl
  have h1 : p l ≤ M := by
    calc p l ≤ |p l| := le_abs_self _
      _ ≤ M := Finset.single_le_sum (f := fun l => |p l|) (fun l _ => abs_nonneg _)
          (mem_range.mpr hl)
  rw [div_le_iff₀ hg] at hz'
  linarith

theorem zsetQ_bddBelow (γ : ℝ) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j)
    (hp0 : 0 < p 0) : BddBelow (zsetQ γ b p j) := by
  refine ⟨Int.clog 2 (p 0 / groupSpeed b 1), ?_⟩
  intro z hz
  have h := hz.1 0 hj
  have hg := groupSpeed_pos b 1
  rw [← le_zpow_iff (div_pos hp0 hg), div_le_iff₀ hg]
  linarith

theorem lqZ_mem (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ)
    (hj : 0 < j) (hp0 : 0 < p 0) : lqOK γ b p j ((2 : ℝ) ^ lqZ γ b p j) :=
  Int.csInf_mem (zsetQ_nonempty hm hγ b p j) (zsetQ_bddBelow γ b p j hj hp0)

theorem lqZ_le (γ : ℝ) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j) (hp0 : 0 < p 0)
    (z : ℤ) (hz : lqOK γ b p j ((2 : ℝ) ^ z)) : lqZ γ b p j ≤ z :=
  csInf_le (zsetQ_bddBelow γ b p j hj hp0) hz

theorem lqOK_iff_le (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ)
    (hj : 0 < j) (hp : ∀ l < j, 0 < p l) (z : ℤ) :
    lqOK γ b p j ((2 : ℝ) ^ z) ↔ lqZ γ b p j ≤ z := by
  have hp0 : 0 < p 0 := hp 0 hj
  constructor
  · exact lqZ_le γ b p j hj hp0 z
  · intro h
    exact lqOK_mono_T hγ b p j (fun l hl => (hp l hl).le) (two_zpow_pos' _).le
      ((zpow_le_zpow_iff' _ _).mpr h) (lqZ_mem hm hγ b p j hj hp0)

theorem lqZ_dom (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (hex : ∀ i, ex b i ≤ ex b' i) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j)
    (hp : ∀ l < j, 0 < p l) : lqZ γ b' p j ≤ lqZ γ b p j := by
  apply lqZ_le γ b' p j hj (hp 0 hj)
  exact lqOK_dom hm hγ b b' hb hb' hex p j (two_zpow_pos' _).le
    (lqZ_mem hm hγ b p j hj (hp 0 hj))

theorem lqZ_shift (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (a : ℤ) (hex : ∀ i, ex b' i = ex b i + a) (p : ℕ → ℝ) (j : ℕ)
    (hj : 0 < j) (hp : ∀ l < j, 0 < p l) : lqZ γ b' p j = lqZ γ b p j - a := by
  have key : ∀ z : ℤ, lqOK γ b' p j ((2 : ℝ) ^ z) ↔ lqOK γ b p j ((2 : ℝ) ^ (z + a)) := by
    intro z
    rw [lqOK_shift hm γ b b' hb hb' a hex p j _ (two_zpow_pos' _).le, ← zpow_add₀ (by norm_num),
      add_comm a z]
  apply le_antisymm
  · rw [← lqOK_iff_le hm hγ b' p j hj hp, key, sub_add_cancel]
    exact lqZ_mem hm hγ b p j hj (hp 0 hj)
  · have h := lqZ_mem hm hγ b' p j hj (hp 0 hj)
    rw [key, lqOK_iff_le hm hγ b p j hj hp] at h
    omega

/-! ## Thresholds and shares -/

/-- The exponent threshold of job `j`. -/
noncomputable def thrQ (γ : ℝ) (top : Bool) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : ℤ :=
  if j = 0 ∨ top = true then topEx b
  else max (topEx b + 1 - numGroups m) (min (topEx b) (Int.clog 2 (p j) - lqZ γ b p j))

theorem thrQ_le_top (γ : ℝ) (top : Bool) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) :
    thrQ γ top b p j ≤ topEx b := by
  unfold thrQ; have := numGroups_pos m; split_ifs <;> omega

theorem mem_fs_lq (γ : ℝ) (top : Bool) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j)
    (i : Fin m) :
    i ∈ feasibleSet b (jobLevel b (if top then 0 else lqLam γ b p j) (p j)) ↔
      thrQ γ top b p j ≤ ex b i := by
  unfold thrQ
  by_cases ht : top = true
  · simp only [ht, if_true, or_true]
    rw [jobLevel_zero b _ hpj, mem_fs_one]
  · have ht' : top = false := by simpa using ht
    simp only [ht', Bool.false_eq_true, if_false, or_false]
    unfold lqLam
    by_cases hj : j = 0
    · simp only [hj, if_true]
      rw [jobLevel_zero b _ (hj ▸ hpj), mem_fs_one]
    · simp only [hj, if_false]
      exact mem_fs_level b _ _ hpj i

theorem fs_lq_eq (γ : ℝ) (top : Bool) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j) :
    feasibleSet b (jobLevel b (if top then 0 else lqLam γ b p j) (p j)) =
      fsT b (thrQ γ top b p j) := by
  ext i; rw [mem_fs_lq γ top b p j hpj]; simp [fsT]

/-- Total weight above a threshold. -/
noncomputable def capQ (γ : ℝ) (b : Fin m → ℝ) (θ : ℤ) : ℝ := ∑ i ∈ fsT b θ, wt γ b i

theorem capQ_pos (hm : 0 < m) (γ : ℝ) (b : Fin m → ℝ) (θ : ℤ) (hθ : θ ≤ topEx b) :
    0 < capQ γ b θ := by
  obtain ⟨i0, h0⟩ := exists_ex_top hm b
  apply Finset.sum_pos (fun i _ => wt_pos γ b i)
  exact ⟨i0, by simp [fsT]; omega⟩

theorem lqFrac_eq (γ : ℝ) (top : Bool) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j)
    (i : Fin m) :
    lqFrac γ top b p j i =
      if thrQ γ top b p j ≤ ex b i then wt γ b i / capQ γ b (thrQ γ top b p j) else 0 := by
  unfold lqFrac propShare
  rw [fs_lq_eq γ top b p j hpj]
  simp only [fsT, mem_filter, mem_univ, true_and]
  rfl

theorem lqFrac_nonneg (γ : ℝ) (top : Bool) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ)
    (hpj : 0 < p j) (i : Fin m) : 0 ≤ lqFrac γ top b p j i := by
  rw [lqFrac_eq γ top b p j hpj]
  split_ifs
  · exact div_nonneg (wt_pos γ b i).le (Finset.sum_nonneg (fun i _ => (wt_pos γ b i).le))
  · exact le_rfl

theorem lqFrac_sum (hm : 0 < m) (γ : ℝ) (top : Bool) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ)
    (hpj : 0 < p j) : ∑ i, lqFrac γ top b p j i = 1 := by
  simp_rw [lqFrac_eq γ top b p j hpj]
  rw [← Finset.sum_filter]
  have : univ.filter (fun i => thrQ γ top b p j ≤ ex b i) = fsT b (thrQ γ top b p j) := rfl
  rw [this, ← Finset.sum_div]
  exact div_self (capQ_pos hm γ b _ (thrQ_le_top γ top b p j)).ne'

/-! ## Dependence on the earlier sizes only -/

theorem lqOK_congr (γ : ℝ) (b : Fin m → ℝ) (p q : ℕ → ℝ) (j : ℕ) (h : ∀ l < j, p l = q l)
    (T : ℝ) : lqOK γ b p j T ↔ lqOK γ b q j T := by
  unfold lqOK
  have hs : ∀ k, ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T < p l), p l =
      ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T < q l), q l := by
    intro k
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro l hl
    rw [h l (mem_range.mp hl)]
  simp only [hs]
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨fun l hl => h l hl ▸ h0 l hl, h1⟩
  · rintro ⟨h0, h1⟩; exact ⟨fun l hl => (h l hl).symm ▸ h0 l hl, h1⟩

theorem lqZ_congr (γ : ℝ) (b : Fin m → ℝ) (p q : ℕ → ℝ) (j : ℕ) (h : ∀ l < j, p l = q l) :
    lqZ γ b p j = lqZ γ b q j := by
  unfold lqZ
  congr 1
  ext z
  exact lqOK_congr γ b p q j h _

theorem lqFrac_congr (γ : ℝ) (top : Bool) (b : Fin m → ℝ) (p q : ℕ → ℝ) (j : ℕ)
    (h : ∀ l ≤ j, p l = q l) : lqFrac γ top b p j = lqFrac γ top b q j := by
  unfold lqFrac lqLam
  rw [lqZ_congr γ b p q j (fun l hl => h l hl.le), h j le_rfl]

/-! ## Machine-side monotonicity of one job's share -/

theorem lqFrac_machine_mono (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) (top : Bool)
    (β β' : Fin m → ℝ) (hβ : ∀ i, 0 < β i)
    (hβ' : ∀ i, 0 < β' i) (istar : Fin m) (a : ℤ) (ha : 0 ≤ a)
    (hs : ex β' istar = ex β istar + a) (ho : ∀ i, i ≠ istar → ex β' i = ex β i)
    (p : ℕ → ℝ) (j : ℕ) (hp : ∀ l ≤ j, 0 < p l) :
    lqFrac γ top β p j istar ≤ lqFrac γ top β' p j istar := by
  have hpj : 0 < p j := hp j le_rfl
  have hdom : ∀ i, ex β i ≤ ex β' i := by
    intro i; by_cases hi : i = istar
    · subst hi; omega
    · rw [ho i hi]
  have hE := topEx_mono hm β β' hβ' hdom
  have hEcase : ex β' istar = topEx β' ∨ topEx β' = topEx β := by
    by_cases h : ex β' istar = topEx β'
    · exact Or.inl h
    · right
      obtain ⟨i0, h0⟩ := exists_ex_top hm β'
      have hi0 : i0 ≠ istar := by rintro rfl; exact h h0
      have := ex_le_top β hβ i0
      rw [ho i0 hi0] at h0
      omega
  have hK := numGroups_pos m
  have hz : 0 < j → lqZ γ β' p j ≤ lqZ γ β p j ∧ lqZ γ β p j - a ≤ lqZ γ β' p j := by
    intro hj
    have hpl : ∀ l < j, 0 < p l := fun l hl => hp l hl.le
    refine ⟨lqZ_dom hm hγ β β' hβ hβ' hdom p j hj hpl, ?_⟩
    set δ : Fin m → ℝ := fun i => (2 : ℝ) ^ a * β i with hδ
    have hδpos : ∀ i, 0 < δ i := fun i => mul_pos (two_zpow_pos' a) (hβ i)
    have hexδ : ∀ i, ex δ i = ex β i + a := fun i => log_zpow_mul a (hβ i)
    have h1 := lqZ_shift hm hγ β δ hβ hδpos a hexδ p j hj hpl
    have h2 := lqZ_dom hm hγ β' δ hβ' hδpos (fun i => by
      rw [hexδ i]; by_cases hi : i = istar
      · subst hi; omega
      · rw [ho i hi]; omega) p j hj hpl
    omega
  have hthr : thrQ γ top β p j ≤ thrQ γ top β' p j := by
    unfold thrQ
    by_cases hj : j = 0 ∨ top = true
    · simp only [hj, if_true]; exact hE
    · simp only [hj, if_false]
      push Not at hj
      have := (hz (Nat.pos_of_ne_zero hj.1)).1
      omega
  have hmem : thrQ γ top β p j ≤ ex β istar → thrQ γ top β' p j ≤ ex β' istar := by
    intro h
    have htop := thrQ_le_top γ top β' p j
    rcases hEcase with h1 | h1
    · omega
    · unfold thrQ at h ⊢
      by_cases hj : j = 0 ∨ top = true
      · simp only [hj, if_true] at h ⊢; omega
      · simp only [hj, if_false] at h ⊢
        push Not at hj
        have := (hz (Nat.pos_of_ne_zero hj.1)).2
        omega
  by_cases hin : thrQ γ top β p j ≤ ex β istar
  · have hin' := hmem hin
    rw [lqFrac_eq γ top β p j hpj, lqFrac_eq γ top β' p j hpj, if_pos hin, if_pos hin']
    set C := capQ γ β (thrQ γ top β p j) with hC
    set C' := capQ γ β' (thrQ γ top β' p j) with hC'
    have hm1 : istar ∈ fsT β (thrQ γ top β p j) := by simp [fsT]; exact hin
    have hm2 : istar ∈ fsT β' (thrQ γ top β' p j) := by simp [fsT]; exact hin'
    have hCsplit : C = wt γ β istar + ∑ i ∈ (fsT β (thrQ γ top β p j)).erase istar, wt γ β i := by
      rw [hC, capQ]; exact (Finset.add_sum_erase _ _ hm1).symm
    have hC'split : C' = wt γ β' istar +
        ∑ i ∈ (fsT β' (thrQ γ top β' p j)).erase istar, wt γ β' i := by
      rw [hC', capQ]; exact (Finset.add_sum_erase _ _ hm2).symm
    have hrest : ∑ i ∈ (fsT β' (thrQ γ top β' p j)).erase istar, wt γ β' i ≤
        ∑ i ∈ (fsT β (thrQ γ top β p j)).erase istar, wt γ β i := by
      calc ∑ i ∈ (fsT β' (thrQ γ top β' p j)).erase istar, wt γ β' i
          = ∑ i ∈ (fsT β' (thrQ γ top β' p j)).erase istar, wt γ β i := by
            apply Finset.sum_congr rfl; intro i hi
            unfold wt; rw [ho i (Finset.ne_of_mem_erase hi)]
        _ ≤ ∑ i ∈ (fsT β (thrQ γ top β p j)).erase istar, wt γ β i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro i hi
              simp only [Finset.mem_erase, fsT, mem_filter, mem_univ, true_and] at hi ⊢
              refine ⟨hi.1, ?_⟩
              have := ho i hi.1
              omega
            · intro i _ _; exact (wt_pos γ β i).le
    set A := wt γ β istar
    set A' := wt γ β' istar
    set R := ∑ i ∈ (fsT β (thrQ γ top β p j)).erase istar, wt γ β i
    have hA : 0 < A := wt_pos γ β istar
    have hAA : A ≤ A' := zr_mono hγ.le (hdom istar)
    have hR : 0 ≤ R := Finset.sum_nonneg (fun i _ => (wt_pos γ β i).le)
    have hCpos : 0 < C := by rw [hCsplit]; linarith
    have hC'pos : 0 < C' := capQ_pos hm γ β' _ (thrQ_le_top γ top β' p j)
    rw [div_le_div_iff₀ hCpos hC'pos]
    have : C' ≤ A' + R := by rw [hC'split]; linarith
    rw [hCsplit]
    nlinarith
  · rw [lqFrac_eq γ top β p j hpj, if_neg hin]
    exact lqFrac_nonneg γ top β' p j hpj istar

/-! ## Averages over shrinking sets -/

end LqProof

end

-- ===== Solutions.Work.LqB =====
section
/-!
# The `ℓq` mechanism: the online algorithm (validity, law, expected loads, monotonicity)
-/

open OnlineSelfishLB Finset CMProof

namespace LqProof

variable {m : ℕ}

/-! ## Rounding to powers of `2^d` -/

theorem dRound_pos (d : ℕ) (s : ℝ) : 0 < dRound d s := two_zpow_pos' _

theorem ex_dRound (d : ℕ) (s : ℝ) : Int.log 2 (dRound d s) = (d : ℤ) * (Int.log 2 s / d) := by
  have := Int.log_zpow (R := ℝ) (b := 2) (by norm_num) ((d : ℤ) * (Int.log 2 s / d))
  simpa [dRound] using this

theorem ex_dRound_mono {d : ℕ} (hd : 1 ≤ d) {s s' : ℝ} (hs : 0 < s) (h : s ≤ s') :
    Int.log 2 (dRound d s) ≤ Int.log 2 (dRound d s') := by
  rw [ex_dRound, ex_dRound]
  have h1 := Int.log_mono_right (b := 2) hs h
  have h2 : Int.log 2 s / d ≤ Int.log 2 s' / d := Int.ediv_le_ediv (by omega) h1
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ## The algorithm -/

/-- The fractional allocation of `lqAlg` on a finite size sequence. -/
noncomputable def lqX (γ : ℝ) (d : ℕ) (top : Bool) {n : ℕ} (b : Fin m → ℝ) (p : Fin n → ℝ) :
    Fin m → Fin n → ℝ :=
  fun i j => lqFrac γ top (fun i => dRound d (b i)) (extendSeq p) j.val i

theorem outcomeProb_lq (γ : ℝ) (d : ℕ) (top : Bool) {n : ℕ} (b : Fin m → ℝ) (p : Fin n → ℝ)
    (ω : Fin n → Fin m) :
    outcomeProb (lqAlg γ d top (m := m)) b p ω = roundProb (lqX γ d top b p) ω := by
  unfold outcomeProb roundProb lqX lqAlg
  apply Finset.prod_congr rfl
  intro j _
  simp only
  rw [lqFrac_congr γ top _ (extendSeq (prefixOf p j)) (extendSeq p) j.val
    (fun l hl => extendSeq_prefixOf p j l hl)]

theorem lqX_frac_alloc (hm : 0 < m) (γ : ℝ) (d : ℕ) (top : Bool) {n : ℕ} (b : Fin m → ℝ)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) : IsFracAlloc (lqX γ d top b p) :=
  ⟨fun i j => lqFrac_nonneg γ top _ _ j.val (extendSeq_pos p hp j.val j.isLt) i,
   fun j => lqFrac_sum hm γ top _ _ j.val (extendSeq_pos p hp j.val j.isLt)⟩

/-- Expected load of the independent rounding: `E[L_i] = ∑_j p_j x_ij`. -/
theorem expLoad_lq (hm : 0 < m) (γ : ℝ) (d : ℕ) (top : Bool) {n : ℕ} (b : Fin m → ℝ)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (i : Fin m) :
    expLoad (lqAlg γ d top (m := m)) b p i = ∑ j, p j * lqX γ d top b p i j := by
  have hx : ∀ j, ∑ i, lqX γ d top b p i j = 1 := (lqX_frac_alloc hm γ d top b p hp).2
  unfold expLoad
  simp_rw [outcomeProb_lq]
  unfold load roundProb
  have e : ∀ ω : Fin n → Fin m, (∏ k, lqX γ d top b p (ω k) k) *
      ∑ j ∈ univ.filter (fun j => ω j = i), p j =
      ∑ j, p j * ((∏ k, lqX γ d top b p (ω k) k) * (if ω j = i then 1 else 0)) := by
    intro ω
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> ring
  simp_rw [e]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, sum_prod_marg _ hx j i]

theorem lqAlg_machineMonotone (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) {d : ℕ} (hd : 1 ≤ d)
    (top : Bool) : MachineMonotone (lqAlg γ d top (m := m)) := by
  intro n p hp b hb i σ σ' hσ hσσ'
  have hσ' : 0 < σ' := lt_of_lt_of_le hσ hσσ'
  set β := Function.update b i σ with hβdef
  set β' := Function.update b i σ' with hβ'def
  rw [expLoad_lq hm γ d top β p hp i, expLoad_lq hm γ d top β' p hp i]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hp j).le
  unfold lqX
  set R : Fin m → ℝ := fun k => dRound d (β k) with hR
  set R' : Fin m → ℝ := fun k => dRound d (β' k) with hR'
  have hle : ex R i ≤ ex R' i := by
    unfold ex; simp only [R, R', β, β', Function.update_self]
    exact ex_dRound_mono hd hσ hσσ'
  apply lqFrac_machine_mono hm hγ top R R' (fun k => dRound_pos d _) (fun k => dRound_pos d _) i
    (ex R' i - ex R i) (by omega) (by ring)
  · intro k hk; simp [ex, R, R', β, β', hk]
  · intro l hl; exact extendSeq_pos p hp l (by omega)

end LqProof

end

-- ===== Solutions.Work.LqRef1 =====
section
/-!
# A rational reference implementation of `lqMech`'s allocation

Rounded speeds `R i = 2^{d t_i}` and weights `W i = 2^{a t_i}` (`t_i = ⌊⌊log₂ b_i⌋ / d⌋`), so that
`W i = R i ^ γ` for `γ = a / d`. The certificate test `A^γ ≤ T^γ V` becomes `A^a ≤ T^a V^d`.
-/

open OnlineSelfishLB Finset CMProof

namespace LqProof

variable {m : ℕ}

/-! ## Rounding to powers of `2^d` -/

/-- `2^{d ⌊⌊log₂ q⌋ / d⌋}`. -/
noncomputable def dRoundQ (d : ℕ) (q : ℚ) : ℚ := (2 : ℚ) ^ ((d : ℤ) * (Int.log 2 q / (d : ℤ)))

/-- `2^{a ⌊⌊log₂ q⌋ / d⌋}`. -/
noncomputable def wQ (a d : ℕ) (q : ℚ) : ℚ := (2 : ℚ) ^ ((a : ℤ) * (Int.log 2 q / (d : ℤ)))

theorem dRound_cast (d : ℕ) (q : ℚ) (hq : 0 < q) :
    dRound d (q : ℝ) = ((dRoundQ d q : ℚ) : ℝ) := by
  unfold dRound dRoundQ; rw [int_log_cast q hq]; push_cast; rfl

theorem log_two_zpow (z : ℤ) : Int.log 2 ((2 : ℝ) ^ z) = z := by
  have := Int.log_zpow (R := ℝ) (b := 2) (by norm_num) z
  simpa using this

theorem roundSpeed_dRound (d : ℕ) (x : ℝ) : roundSpeed (dRound d x) = dRound d x := by
  unfold roundSpeed dRound
  rw [log_two_zpow]

theorem wQ_cast (a d : ℕ) (hd : 1 ≤ d) (q : ℚ) (hq : 0 < q) :
    (roundSpeed (dRound d (q : ℝ))) ^ ((a : ℝ) / d) = ((wQ a d q : ℚ) : ℝ) := by
  rw [roundSpeed_dRound, dRound_cast d q hq]
  unfold dRoundQ wQ
  set t := Int.log 2 q / (d : ℤ)
  push_cast
  have e1 : (2 : ℝ) ^ ((d : ℤ) * t) = (2 : ℝ) ^ ((((d : ℤ) * t : ℤ)) : ℝ) :=
    (Real.rpow_intCast _ _).symm
  have e2 : (2 : ℝ) ^ ((a : ℤ) * t) = (2 : ℝ) ^ ((((a : ℤ) * t : ℤ)) : ℝ) :=
    (Real.rpow_intCast _ _).symm
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [e1, e2, ← Real.rpow_mul (by norm_num)]
  congr 1; push_cast; field_simp

/-! ## The `γ`-capacity and the test in rational form -/

/-- `∑_{i<m, thr ≤ R i} W i`. -/
def qS2 (m : ℕ) (R W : ℕ → ℚ) (thr : ℚ) : ℚ :=
  ∑ i ∈ range m, if thr ≤ R i then W i else 0

/-- Weights of `β`: `W i = s̄_i^γ`. -/
def WOf (m : ℕ) (γ : ℝ) (β : Fin m → ℝ) (W : ℕ → ℚ) : Prop :=
  ∀ i : Fin m, ((W i.val : ℚ) : ℝ) = (roundSpeed (β i)) ^ γ

theorem lqCap_ref (hm : 0 < m) {γ : ℝ} (β : Fin m → ℝ) (R W : ℕ → ℚ) (hR : RoundOf m β R)
    (hW : WOf m γ β W) (k : ℕ) :
    ((qS2 m R W (qr (pmax R m) k) : ℚ) : ℝ) = lqCap γ β k := by
  unfold qS2 lqCap feasibleSet
  rw [Finset.sum_filter]
  push_cast
  rw [Finset.sum_range (fun i => ((if qr (pmax R m) k ≤ R i then W i else 0 : ℚ) : ℝ))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hW i, ← hR.2 i, ← groupSpeed_ref hm β R hR k]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 (by exact_mod_cast h1)
  · exfalso; exact h1 (by exact_mod_cast h2)
  · simp

theorem qS2_nonneg (m : ℕ) (R W : ℕ → ℚ) (hW : ∀ i < m, 0 ≤ W i) (thr : ℚ) :
    0 ≤ qS2 m R W thr := by
  unfold qS2
  apply Finset.sum_nonneg; intro i hi
  split_ifs
  · exact hW i (Finset.mem_range.mp hi)
  · exact le_rfl

theorem qBig_nonneg (P : ℕ → ℚ) (j : ℕ) (thr : ℚ) (h : 0 ≤ thr) : 0 ≤ qBig P j thr := by
  unfold qBig
  apply Finset.sum_nonneg; intro l _
  split_ifs with h1
  · linarith
  · exact le_rfl

/-- The certificate test in rational form. -/
def qOKL (a d m : ℕ) (R W P : ℕ → ℚ) (j : ℕ) (T : ℚ) : Prop :=
  (∀ l < j, P l ≤ qr (pmax R m) 1 * T) ∧
    ∀ k, 1 ≤ k → k + 1 ≤ numGroups m →
      qBig P j (qr (pmax R m) (k + 1) * T) ^ a ≤ T ^ a * qS2 m R W (qr (pmax R m) k) ^ d

theorem pow_iff (X T V : ℝ) (hX : 0 ≤ X) (hT : 0 ≤ T) (hV : 0 ≤ V) (a d : ℕ) (hd : 1 ≤ d) :
    X ^ ((a : ℝ) / d) ≤ T ^ ((a : ℝ) / d) * V ↔ X ^ a ≤ T ^ a * V ^ d := by
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have key : ∀ Y : ℝ, 0 ≤ Y → (Y ^ ((a : ℝ) / d)) ^ d = Y ^ a := by
    intro Y hY
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY, div_mul_cancel₀ _ hd0, Real.rpow_natCast]
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hX _)
    (mul_nonneg (Real.rpow_nonneg hT _) hV) (by omega : d ≠ 0), mul_pow, key X hX, key T hT]

theorem lqOK_ref (hm : 0 < m) (a d : ℕ) (hd : 1 ≤ d) (β : Fin m → ℝ) (R W P : ℕ → ℚ)
    (hR : RoundOf m β R) (hW : WOf m ((a : ℝ) / d) β W) (hW0 : ∀ i < m, 0 ≤ W i) (j : ℕ)
    (T : ℚ) (hT : 0 ≤ T) :
    lqOK ((a : ℝ) / d) β (fun l => (P l : ℝ)) j (T : ℝ) ↔ qOKL a d m R W P j T := by
  unfold lqOK qOKL
  have g : ∀ k, groupSpeed β k = ((qr (pmax R m) k : ℚ) : ℝ) := fun k =>
    (groupSpeed_ref hm β R hR k).symm
  have c : ∀ k, lqCap ((a : ℝ) / d) β k = ((qS2 m R W (qr (pmax R m) k) : ℚ) : ℝ) := fun k =>
    (lqCap_ref hm β R W hR hW k).symm
  simp only [g, c]
  have hb : ∀ k, (∑ l ∈ (range j).filter (fun l => ((qr (pmax R m) (k + 1) : ℚ) : ℝ) * (T : ℝ)
      < (P l : ℝ)), (P l : ℝ)) = ((qBig P j (qr (pmax R m) (k + 1) * T) : ℚ) : ℝ) := by
    intro k
    unfold qBig
    rw [Finset.sum_filter]; push_cast
    apply Finset.sum_congr rfl; intro l _
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 (by exact_mod_cast h1)
    · exfalso; exact h1 (by exact_mod_cast h2)
    · simp
  simp only [hb]
  have htop : 0 ≤ pmax R m := pmax_nonneg R m
  have hqr : ∀ k, 0 ≤ qr (pmax R m) k := fun k => by unfold qr; positivity
  have hiff : ∀ k, (((qBig P j (qr (pmax R m) (k + 1) * T) : ℚ) : ℝ) ^ ((a : ℝ) / d) ≤
      (T : ℝ) ^ ((a : ℝ) / d) * ((qS2 m R W (qr (pmax R m) k) : ℚ) : ℝ)) ↔
      qBig P j (qr (pmax R m) (k + 1) * T) ^ a ≤ T ^ a * qS2 m R W (qr (pmax R m) k) ^ d := by
    intro k
    rw [pow_iff _ _ _ (by exact_mod_cast qBig_nonneg P j _ (mul_nonneg (hqr _) hT))
      (by exact_mod_cast hT) (by exact_mod_cast qS2_nonneg m R W hW0 _) a d hd]
    constructor <;> intro h <;> exact_mod_cast h
  simp only [hiff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun l hl => by exact_mod_cast h1 l hl, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun l hl => by exact_mod_cast h1 l hl, h2⟩

/-- The least passing exponent (rational form). -/
noncomputable def qZL (a d m : ℕ) (R W P : ℕ → ℚ) (j : ℕ) : ℤ :=
  sInf {z : ℤ | qOKL a d m R W P j ((2 : ℚ) ^ z)}

theorem lqZ_ref (hm : 0 < m) (a d : ℕ) (hd : 1 ≤ d) (β : Fin m → ℝ) (R W P : ℕ → ℚ)
    (hR : RoundOf m β R) (hW : WOf m ((a : ℝ) / d) β W) (hW0 : ∀ i < m, 0 ≤ W i) (j : ℕ) :
    lqZ ((a : ℝ) / d) β (fun l => (P l : ℝ)) j = qZL a d m R W P j := by
  unfold lqZ qZL
  congr 1
  ext z
  simp only [Set.mem_setOf_eq]
  rw [← lqOK_ref hm a d hd β R W P hR hW hW0 j _ (by positivity)]
  push_cast; rfl

/-- The certified guess (rational form). -/
noncomputable def qLamL (a d m : ℕ) (R W P : ℕ → ℚ) (j : ℕ) : ℚ :=
  if j = 0 then 0 else (2 : ℚ) ^ qZL a d m R W P j

theorem lqLam_ref (hm : 0 < m) (a d : ℕ) (hd : 1 ≤ d) (β : Fin m → ℝ) (R W P : ℕ → ℚ)
    (hR : RoundOf m β R) (hW : WOf m ((a : ℝ) / d) β W) (hW0 : ∀ i < m, 0 ≤ W i) (j : ℕ) :
    lqLam ((a : ℝ) / d) β (fun l => (P l : ℝ)) j = ((qLamL a d m R W P j : ℚ) : ℝ) := by
  unfold lqLam qLamL
  split_ifs
  · simp
  · rw [lqZ_ref hm a d hd β R W P hR hW hW0 j]; push_cast; rfl

/-- The guess actually used (`0` for the top variant). -/
noncomputable def qLamT (a d m : ℕ) (top : Bool) (R W P : ℕ → ℚ) (j : ℕ) : ℚ :=
  if top then 0 else qLamL a d m R W P j

/-- The share of machine `i` (rational form). -/
noncomputable def qFracL (a d m : ℕ) (top : Bool) (R W P : ℕ → ℚ) (j i : ℕ) : ℚ :=
  let lev := qLevAux (pmax R m) (qLamT a d m top R W P j) (P j) (numGroups m)
  if qr (pmax R m) lev ≤ R i then W i / qS2 m R W (qr (pmax R m) lev) else 0

theorem lqFrac_ref (hm : 0 < m) (a d : ℕ) (hd : 1 ≤ d) (top : Bool) (β : Fin m → ℝ)
    (R W P : ℕ → ℚ) (hR : RoundOf m β R) (hW : WOf m ((a : ℝ) / d) β W)
    (hW0 : ∀ i < m, 0 ≤ W i) (j : ℕ) (i : Fin m) :
    lqFrac ((a : ℝ) / d) top β (fun l => (P l : ℝ)) j i =
      ((qFracL a d m top R W P j i.val : ℚ) : ℝ) := by
  have hlam : (if top then 0 else lqLam ((a : ℝ) / d) β (fun l => (P l : ℝ)) j) =
      ((qLamT a d m top R W P j : ℚ) : ℝ) := by
    unfold qLamT
    cases top
    · simp only [Bool.false_eq_true, if_false]; exact lqLam_ref hm a d hd β R W P hR hW hW0 j
    · simp
  unfold lqFrac propShare qFracL
  simp only
  rw [hlam, jobLevel_ref hm β R hR]
  set lev := qLevAux (pmax R m) (qLamT a d m top R W P j) (P j) (numGroups m)
  rw [show ∑ t ∈ feasibleSet β lev, roundSpeed (β t) ^ ((a : ℝ) / d) =
    lqCap ((a : ℝ) / d) β lev from rfl, ← lqCap_ref hm β R W hR hW lev]
  unfold feasibleSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hW i, ← groupSpeed_ref hm β R hR lev, ← hR.2 i]
  split_ifs with h1 h2 h2
  · push_cast; rfl
  · exfalso; exact h2 (by exact_mod_cast h1)
  · exfalso; exact h1 (by exact_mod_cast h2)
  · simp

/-! ## Rational speeds -/

/-- Rounded speeds `2^{d t_i}`. -/
noncomputable def RN (d : ℕ) {m : ℕ} (b : Fin m → ℚ) : ℕ → ℚ := fun i => dRoundQ d (extN b i)

/-- Weights `2^{a t_i}`. -/
noncomputable def WN (a d : ℕ) {m : ℕ} (b : Fin m → ℚ) : ℕ → ℚ := fun i => wQ a d (extN b i)

theorem roundOf_d {m : ℕ} (d : ℕ) (b : Fin m → ℚ) (hb : ∀ i, 0 < b i) :
    RoundOf m (fun i => dRound d (b i : ℝ)) (RN d b) := by
  refine ⟨fun i => dRound_pos d _, fun i => ?_⟩
  simp only [RN, extN, dif_pos i.isLt]
  rw [roundSpeed_dRound, dRound_cast d _ (hb i)]

theorem wOf_d {m : ℕ} (a d : ℕ) (hd : 1 ≤ d) (b : Fin m → ℚ) (hb : ∀ i, 0 < b i) :
    WOf m ((a : ℝ) / d) (fun i => dRound d (b i : ℝ)) (WN a d b) := by
  intro i
  simp only [WN, extN, dif_pos i.isLt]
  rw [wQ_cast a d hd _ (hb i)]

theorem WN_pos {m : ℕ} (a d : ℕ) (b : Fin m → ℚ) (i : ℕ) : 0 < WN a d b i := by
  unfold WN wQ; positivity

theorem RN_pos {m : ℕ} (d : ℕ) (b : Fin m → ℚ) (i : ℕ) : 0 < RN d b i := by
  unfold RN dRoundQ; positivity

end LqProof

end

-- ===== Solutions.Work.LqCalc =====
section
/-!
# Closed forms of the Myerson fee and Archer–Tardos payment of `lqMech`
-/

open OnlineSelfishLB Finset CMProof

namespace LqProof

variable {m : ℕ}

/-! ## Machine payments: a generic integral over dyadic pieces -/

section Generic

variable (L : ℝ → ℝ) (hround : ∀ u, 0 < u → L u = L ((2 : ℝ) ^ Int.clog 2 u))
  (hanti : AntitoneOn L (Set.Ioi 0))

include hanti in
theorem gen_intervalIntegrable (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable L MeasureTheory.volume x y := by
  apply AntitoneOn.intervalIntegrable
  apply hanti.mono
  intro t ht
  rw [Set.mem_uIcc] at ht
  simp only [Set.mem_Ioi]
  rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

include hround in
theorem gen_piece (a : ℤ) (x y : ℝ)
    (hx : (2 : ℝ) ^ (a - 1) ≤ x) (hxy : x ≤ y) (hy : y ≤ (2 : ℝ) ^ a) :
    ∫ u in x..y, L u = L ((2 : ℝ) ^ a) * (y - x) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (a - 1) := two_zpow_pos' _
  rw [intervalIntegral.integral_congr_ae (g := fun _ => L ((2 : ℝ) ^ a))]
  · simp [mul_comm]
  · refine Filter.Eventually.of_forall (fun u hu => ?_)
    rw [Set.uIoc_of_le hxy] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    rw [hround u hu0, clog_eq_of a u hu0 (by linarith [hu.1]) (le_trans hu.2 hy)]

include hround hanti in
theorem integral_gen (c : ℝ) (hc : 0 < c) :
    ∫ u in (1 : ℝ)..c, L u =
      if 1 ≤ c then
        ∑ k ∈ Finset.range (Int.clog 2 c).toNat,
          L ((2 : ℝ) ^ ((k : ℤ) + 1)) *
            (min c ((2 : ℝ) ^ ((k : ℤ) + 1)) - (2 : ℝ) ^ (k : ℤ))
      else
        -∑ k ∈ Finset.range (1 - Int.clog 2 c).toNat,
          L ((2 : ℝ) ^ (-(k : ℤ))) *
            ((2 : ℝ) ^ (-(k : ℤ)) - max c ((2 : ℝ) ^ (-(k : ℤ) - 1))) := by
  have hcl := (le_zpow_iff hc (Int.clog 2 c)).mpr le_rfl
  split_ifs with h1
  · have hA : 0 ≤ Int.clog 2 c := by
      by_contra hneg
      push_neg at hneg
      have h2 : (2 : ℝ) ^ Int.clog 2 c ≤ (2 : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at h2
      linarith
    set A := (Int.clog 2 c).toNat with hAdef
    have hAA : (A : ℤ) = Int.clog 2 c := Int.toNat_of_nonneg hA
    let a : ℕ → ℝ := fun k => min c ((2 : ℝ) ^ (k : ℤ))
    have ha0 : a 0 = 1 := by simp [a, h1]
    have haA : a A = c := by simp only [a]; rw [hAA]; exact min_eq_left hcl
    have hak : ∀ k < A, a k = (2 : ℝ) ^ (k : ℤ) := by
      intro k hk
      exact min_eq_right (lt_zpow_of_lt_clog c hc k (by omega)).le
    have hint : ∀ k < A, IntervalIntegrable L MeasureTheory.volume (a k) (a (k + 1)) := by
      intro k _
      apply gen_intervalIntegrable L hanti <;> simp only [a] <;>
        exact lt_min hc (two_zpow_pos' _)
    have hI : ∫ u in (1 : ℝ)..c, L u = ∫ u in a 0..a A, L u := by rw [ha0, haA]
    rw [hI, ← intervalIntegral.sum_integral_adjacent_intervals hint]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hak k hk]
    have e : (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 := by push_cast; ring
    simp only [a]
    rw [e]
    apply gen_piece L hround ((k : ℤ) + 1)
    · simp
    · exact le_min (lt_zpow_of_lt_clog c hc k (by omega)).le
        (zpow_le_zpow_right₀ (by norm_num) (by omega))
    · exact min_le_right _ _
  · push_neg at h1
    have hA : Int.clog 2 c ≤ 0 := (le_zpow_iff hc 0).mp (by simpa using h1.le)
    set N := (1 - Int.clog 2 c).toNat with hNdef
    have hNN : (N : ℤ) = 1 - Int.clog 2 c := Int.toNat_of_nonneg (by omega)
    let a : ℕ → ℝ := fun k => max c ((2 : ℝ) ^ (-(k : ℤ)))
    have ha0 : a 0 = 1 := by simp [a, h1.le]
    have haN : a N = c := by
      simp only [a]; rw [hNN]
      apply max_eq_left
      have := lt_zpow_of_lt_clog c hc (Int.clog 2 c - 1) (by omega)
      have e : -(1 - Int.clog 2 c) = Int.clog 2 c - 1 := by ring
      rw [e]; exact this.le
    have hak : ∀ k < N, a k = (2 : ℝ) ^ (-(k : ℤ)) := by
      intro k hk
      exact max_eq_right ((le_zpow_iff hc _).mpr (by omega))
    have hint : ∀ k < N, IntervalIntegrable L MeasureTheory.volume (a k) (a (k + 1)) := by
      intro k _
      apply gen_intervalIntegrable L hanti <;> simp only [a] <;>
        exact lt_max_of_lt_left hc
    have hI : ∫ u in (1 : ℝ)..c, L u = ∫ u in a 0..a N, L u := by rw [ha0, haN]
    rw [hI, ← intervalIntegral.sum_integral_adjacent_intervals hint, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hak k hk, intervalIntegral.integral_symm]
    have e : (-(((k + 1 : ℕ) : ℤ))) = -(k : ℤ) - 1 := by push_cast; ring
    simp only [a]
    rw [e]
    congr 1
    apply gen_piece L hround (-(k : ℤ))
    · exact le_max_right _ _
    · exact max_le ((le_zpow_iff hc _).mpr (by omega))
        (zpow_le_zpow_right₀ (by norm_num) (by omega))
    · exact le_rfl

end Generic

theorem dRound_inv_clog (d : ℕ) (u : ℝ) (hu : 0 < u) :
    dRound d (1 / u) = dRound d (1 / (2 : ℝ) ^ Int.clog 2 u) := by
  unfold dRound
  have hc : Int.clog 2 ((2 : ℝ) ^ Int.clog 2 u) = Int.clog 2 u := by
    have := Int.clog_zpow (R := ℝ) (b := 2) (by norm_num) (Int.clog 2 u)
    simpa using this
  rw [one_div, one_div, Int.log_inv, Int.log_inv, hc]

theorem atLoad_round_lq (hm : 0 < m) (γ : ℝ) (d : ℕ) (top : Bool) {n : ℕ} (b : Fin m → ℝ)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (i : Fin m) (u : ℝ) (hu : 0 < u) :
    atLoad (lqAlg γ d top (m := m)) b p i u =
      atLoad (lqAlg γ d top (m := m)) b p i ((2 : ℝ) ^ Int.clog 2 u) := by
  unfold atLoad
  rw [expLoad_lq hm γ d top _ p hp, expLoad_lq hm γ d top _ p hp]
  have e : (fun k => dRound d (Function.update b i (1 / u) k)) =
      (fun k => dRound d (Function.update b i (1 / (2 : ℝ) ^ Int.clog 2 u) k)) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp only [Function.update_self]; exact dRound_inv_clog d u hu
    · simp [Function.update_of_ne hk]
  unfold lqX
  rw [e]

theorem atLoad_antitoneOn_lq (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) {d : ℕ} (hd : 1 ≤ d)
    (top : Bool) {n : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (i : Fin m) :
    AntitoneOn (atLoad (lqAlg γ d top (m := m)) b p i) (Set.Ioi 0) := by
  intro u hu v hv huv
  unfold atLoad
  have hu' : (0 : ℝ) < u := hu
  have hv' : (0 : ℝ) < v := hv
  exact lqAlg_machineMonotone hm hγ hd top n p hp b hb i (1 / v) (1 / u) (by positivity)
    (one_div_le_one_div_of_le hu' huv)

/-- **Closed form of the Archer–Tardos payment of `lqMech`.** -/
theorem pay_closed_lq (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) {d : ℕ} (hd : 1 ≤ d) (top : Bool)
    (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (n : ℕ)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (i : Fin m) :
    let L : ℝ → ℝ := fun u => atLoad (lqAlg γ d top (m := m)) b p i u
    let c : ℝ := 1 / b i
    (lqMech γ d top m).pay b n p i = c * L c -
      (if 1 ≤ c then
        ∑ k ∈ Finset.range (Int.clog 2 c).toNat,
          L ((2 : ℝ) ^ ((k : ℤ) + 1)) * (min c ((2 : ℝ) ^ ((k : ℤ) + 1)) - (2 : ℝ) ^ (k : ℤ))
      else
        -∑ k ∈ Finset.range (1 - Int.clog 2 c).toNat,
          L ((2 : ℝ) ^ (-(k : ℤ))) * ((2 : ℝ) ^ (-(k : ℤ)) - max c ((2 : ℝ) ^ (-(k : ℤ) - 1)))) := by
  intro L c
  show atPay (lqAlg γ d top) b n p i = _
  unfold atPay
  rw [integral_gen (atLoad (lqAlg γ d top (m := m)) b p i)
    (atLoad_round_lq hm γ d top b p hp i) (atLoad_antitoneOn_lq hm hγ hd top b hb p hp i)
    (1 / b i) (by have := hb i; positivity)]

end LqProof

end

-- ===== Solutions.Work.LqRam1 =====
section
/-!
# Scans for the `ℓq` mechanism

Memory layout: `b i` at `8i`, `P l` at `8l+1`, `past l` at `8l+2`, the weight `W i` at `8i+3`,
the rounded speed `R i` at `8i+4`.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM CMProof LqProof

namespace RamKit

/-! ## `sLoop2`: `r[res] := ∑_{i<m, r[thr] ≤ R i} W i` -/

def sC2 (thr : ℕ) : Ex := .sub (.r thr) (.ld (addrE 8 4 20))

def sLoop2 (thr res : ℕ) : St := ifLoop 20 10 res 0 (sC2 thr) (sE res) (.r res)

theorem sLoop2_spec (inp : List Bool) (ω : ℕ → Bool) (thr res : ℕ) (hthr : thr < 1000)
    (hres : res < 1000) (h1 : thr ≠ 20) (h2 : res ≠ 20) (h3 : res ≠ 10) (h4 : thr ≠ res)
    (m B : ℕ) (R W : ℕ → ℚ) (s : State) (hm : s.regs 10 = m) (hmB : m ≤ B)
    (hW : ∀ i < m, s.mem ((8 * i + 3 : ℕ) : ℤ) = W i) (hWB : ∀ i < m, ratSize (W i) ≤ B)
    (hR : ∀ i < m, s.mem ((8 * i + 4 : ℕ) : ℤ) = R i) (hRB : ∀ i < m, ratSize (R i) ≤ B)
    (hthB : ratSize (s.regs thr) ≤ B) (hh : s.halted = false) :
    ∃ s', Exec inp ω (sLoop2 thr res) s s' ∧ s'.regs res = qS2 m R W (s.regs thr) ∧
      (∀ r < 1000, r ≠ 20 → r ≠ res → s'.regs r = s.regs r) ∧ s'.mem = s.mem ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 1000 * (B + 1) ^ 3 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set th := s.regs thr with hth
  have hX : (B + 1) ≤ (B + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  let A : ℕ → ℚ := fun k => ∑ i ∈ Finset.range k, if th ≤ R i then W i else 0
  have sA : ∀ k ≤ m, ratSize (A k) ≤ 2 * (B + 1) ^ 2 + 3 := by
    intro k hk
    have := psum_size (fun i => if th ≤ R i then W i else 0) k B
      (fun i hi => (ratSize_ite_le _ _).trans (hWB i (by omega)))
    have : k * B ≤ (B + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    simp only [A]; omega
  have hcwf : (sC2 thr).wf TB := by simp (maxDischargeDepth := 8) [sC2, addrE, Ex.wf, hTB, hthr]
  have hewf : (sE res).wf TB := by simp (maxDischargeDepth := 8) [sE, addrE, Ex.wf, hTB, hres]
  have hrwf : (Ex.r res).wf TB := by simp [Ex.wf, hTB, hres]
  have key := ifLoop_spec inp ω 20 10 res (by norm_num) (by norm_num) hres (by norm_num) h2 h3 0
      (sC2 thr) (sE res) (.r res) hcwf hewf hrwf m A (by simp [A]) (8 * (B + 1) ^ 2)
      (by rw [ratSize_zero']; omega) s hm hh ?_
  · obtain ⟨s', ex, hv, hf, hm', hp, ho, hc, hl, hcost⟩ := key
    refine ⟨s', ex, hv, hf, hm', hp, ho, hc, hl, hcost.trans (loop_cost _ B m _ _ hmB
      (by simp [sC2, sE, Ex.nodes, addrE]) rfl)⟩
  · intro t i hi ⟨g1, g2, g3, g4⟩
    have ht : t.regs thr = th := g4 thr hthr h1 h4
    have hmem : t.mem ((8 * i + 3 : ℕ) : ℤ) = W i := by rw [g3]; exact hW i hi
    have hmem4 : t.mem ((8 * i + 4 : ℕ) : ℤ) = R i := by rw [g3]; exact hR i hi
    obtain ⟨lev, lsz⟩ := ld_addr t 8 3 20 i (W i) (8 * (B + 1) ^ 2) g1 (by norm_num)
      (by omega) hmem (by have := hWB i hi; omega)
    obtain ⟨lev4, lsz4⟩ := ld_addr t 8 4 20 i (R i) (8 * (B + 1) ^ 2) g1 (by norm_num)
      (by omega) hmem4 (by have := hRB i hi; omega)
    have hAi := sA i (by omega)
    have hAi1 := sA (i + 1) (by omega)
    have hsbi := hWB i hi
    have hRi := hRB i hi
    have hsub := ratSize_sub_le th (R i)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sC2, SzLe_sub]
      exact ⟨by rw [SzLe_r, ht]; omega, lsz4, by rw [ev_r, ht]; omega, by rw [lev4]; omega⟩
    · rw [sC2, ev_sub, ev_r, ht, lev4]; omega
    · rw [sE, SzLe_add]
      exact ⟨by rw [SzLe_r, g2]; omega, lsz, by rw [ev_r, g2]; omega, by rw [lev]; omega⟩
    · rw [SzLe_r, g2]; omega
    · intro hc
      rw [sC2, ev_sub, ev_r, ht, lev4] at hc
      rw [sE, ev_add, ev_r, g2, lev]
      simp only [A, Finset.sum_range_succ]
      rw [if_pos (by linarith)]
    · intro hc
      rw [sC2, ev_sub, ev_r, ht, lev4] at hc
      rw [ev_r, g2]
      simp only [A, Finset.sum_range_succ]
      rw [if_neg (not_le.mpr (by linarith)), add_zero]

/-! ## `uLoop2`: `r[res] := ∑_{i<m, r[thr] ≤ R i} W i / b i` -/

def uLoop2 (thr res : ℕ) : St := ifLoop 20 10 res 0 (sC2 thr) (uE res) (.r res)

/-! ## Powers by repeated multiplication -/

theorem ratSize_pow_le (x : ℚ) (n : ℕ) : ratSize (x ^ n) ≤ n * ratSize x + 3 := by
  induction n with
  | zero => simp [ratSize_one']
  | succ n ih =>
    rw [pow_succ]
    have := ratSize_mul_le (x ^ n) x
    have e : (n + 1) * ratSize x = n * ratSize x + ratSize x := by ring
    omega

/-- `r[dst] := r[src] ^ n` (unrolled). -/
def powS (src dst : ℕ) : ℕ → St
  | 0 => sSet dst (.c 1)
  | n + 1 => .seq (powS src dst n) (sSet dst (.mul (.r dst) (.r src)))

theorem powS_spec (inp : List Bool) (ω : ℕ → Bool) (src dst : ℕ) (hsrc : src < 1000)
    (hdst : dst < 1000) (hne : src ≠ dst) (n G : ℕ) (s : State) (hG : ratSize (s.regs src) ≤ G)
    (hn : n ≤ G) :
    ∃ t, Exec inp ω (powS src dst n) s t ∧ t.regs dst = s.regs src ^ n ∧
      Fk (· ≠ dst) s t ∧ t.cost ≤ s.cost + (n + 1) * (8 * (G * G + 2 * G + 3) + 24) := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set W := G * G + 2 * G + 3 with hW
  induction n with
  | zero =>
    have w : (Ex.c 1).wf TB := trivial
    refine ⟨_, exec_set dst _ s w (hTB dst hdst), by rw [setS_regs_self _ _ _ _ _ w (hTB dst hdst)]; simp,
      Fk_set _ inp ω dst hdst (by simp) _ w s, ?_⟩
    have := setS_cost_le inp ω dst _ s w (hTB dst hdst) W (by simp [ratSize_one']; omega)
    simp only [Ex.nodes] at this
    omega
  | succ n ih =>
    obtain ⟨t, ex, v, fk, c⟩ := ih (by omega)
    have w : (Ex.mul (.r dst) (.r src)).wf TB := by simp (maxDischargeDepth := 8) [hTB, hsrc, hdst]
    have esrc : t.regs src = s.regs src := fk.1 src hsrc hne
    have s1 := ratSize_pow_le (s.regs src) n
    have s2 := ratSize_pow_le (s.regs src) (n + 1)
    have hnG : n * ratSize (s.regs src) ≤ G * G := Nat.mul_le_mul (by omega) hG
    have hnG' : (n + 1) * ratSize (s.regs src) ≤ G * G + G := by
      have := Nat.mul_le_mul (show n + 1 ≤ G + 1 by omega) hG
      have e : (G + 1) * G = G * G + G := by ring
      omega
    refine ⟨_, Exec.seq ex (exec_set dst _ t w (hTB dst hdst)), ?_, ?_, ?_⟩
    · rw [setS_regs_self _ _ _ _ _ w (hTB dst hdst)]; simp [v, esrc, pow_succ]
    · exact fk.trans (Fk_set _ inp ω dst hdst (by simp) _ w t)
    · have := setS_cost_le inp ω dst _ t w (hTB dst hdst) W
        (by simp only [SzLe_mul, SzLe_r, ev_r]; rw [v, esrc]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
      simp only [Ex.nodes] at this
      have e : (n + 1 + 1) * (8 * W + 24) = (n + 1) * (8 * W + 24) + (8 * W + 24) := by ring
      omega

end RamKit

end

-- ===== Solutions.Work.LqRam2 =====
section
/-!
# The `ℓq` certificate test on the RAM

`okBody2 a d`: with `r46 = qr top k`, `r15 = T`, flag `r44` if
`qBig P j (r46/2 · T)^a > T^a · qS2 m R W r46 ^ d`.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM CMProof LqProof

namespace RamKit

def okBody2 (a d : ℕ) : St :=
  .seq (sSet 47 (.mul (.div (.r 46) (.c 2)) (.r 15))) (.seq (bigLoop 47 48) (.seq (sLoop2 46 49)
    (.seq (powS 48 41 a) (.seq (powS 15 42 a) (.seq (powS 49 43 d)
    (.seq (sIf (.sub (.r 41) (.mul (.r 42) (.r 43))) (.code []) (sSet 44 (.c 1)))
      (.seq (sSet 46 (.div (.r 46) (.c 2))) (sSet 45 (.add (.r 45) (.c 1))))))))))

def okKeep2 (x : ℕ) : Prop := x ≠ 20 ∧ (x < 41 ∨ 49 < x)

theorem qS2_size (m : ℕ) (R W : ℕ → ℚ) (G : ℕ) (hWG : ∀ i < m, ratSize (W i) ≤ G) (th : ℚ) :
    ratSize (qS2 m R W th) ≤ 2 * (m * G) + 3 :=
  psum_size _ m G fun i hi => (ratSize_ite_le _ _).trans (hWG i hi)

/-- `(n+1) (8 (S² + 2S + 3) + 24) ≤ 144 Y^6` for `S + 1 ≤ 2 Y²`, `n ≤ S`. -/
theorem powS_cost_bound (n S Y : ℕ) (hn : n ≤ S) (hS : S + 1 ≤ 2 * Y ^ 2) (hY : 1 ≤ Y) :
    (n + 1) * (8 * (S * S + 2 * S + 3) + 24) ≤ 144 * Y ^ 6 := by
  have h1 : n + 1 ≤ 2 * Y ^ 2 := by omega
  have h2 : S * S + 2 * S + 3 ≤ (S + 1) * (S + 1) + 2 := by nlinarith
  have h3 : (S + 1) * (S + 1) ≤ (2 * Y ^ 2) * (2 * Y ^ 2) := Nat.mul_le_mul hS hS
  have h4 : 1 ≤ Y ^ 4 := Nat.one_le_pow _ _ hY
  have h5 : 8 * (S * S + 2 * S + 3) + 24 ≤ 72 * Y ^ 4 := by
    have : (2 * Y ^ 2) * (2 * Y ^ 2) = 4 * Y ^ 4 := by ring
    omega
  calc (n + 1) * (8 * (S * S + 2 * S + 3) + 24) ≤ (2 * Y ^ 2) * (72 * Y ^ 4) :=
        Nat.mul_le_mul h1 h5
    _ = 144 * Y ^ 6 := by ring

theorem Wf_bound (G : ℕ) : 8 * (G * (2 * (G * G) + 3) + 3) + 8 ≤ 80 * (G + 2) ^ 6 := by
  have h1 : G * (2 * (G * G) + 3) + 3 ≤ 2 * (G + 2) ^ 3 + 5 * (G + 2) := by
    have e : (G + 2) ^ 3 = G * G * G + 6 * (G * G) + 12 * G + 8 := by ring
    have e2 : G * (2 * (G * G) + 3) = 2 * (G * G * G) + 3 * G := by ring
    omega
  have h3 : (G + 2) ^ 3 ≤ (G + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : G + 2 ≤ (G + 2) ^ 6 := Nat.le_self_pow (by norm_num) _
  omega

theorem okBody2_spec (inp : List Bool) (ω : ℕ → Bool) (a d m j G k : ℕ) (P R W : ℕ → ℚ)
    (t : State)
    (hm : t.regs 10 = m) (hj : t.regs 11 = j) (hmG : m ≤ G) (hjG : j ≤ G) (haG : a ≤ G)
    (hdG : d ≤ G)
    (hP : ∀ l < j, t.mem ((8 * l + 1 : ℕ) : ℤ) = P l) (hPG : ∀ l < j, ratSize (P l) ≤ G)
    (hW : ∀ i < m, t.mem ((8 * i + 3 : ℕ) : ℤ) = W i) (hWG : ∀ i < m, ratSize (W i) ≤ G)
    (hR : ∀ i < m, t.mem ((8 * i + 4 : ℕ) : ℤ) = R i) (hRG : ∀ i < m, ratSize (R i) ≤ G)
    (hR46 : ratSize (t.regs 46) ≤ G) (hT : ratSize (t.regs 15) ≤ G)
    (hRT : ratSize (t.regs 46 / 2 * t.regs 15) ≤ G) (h45 : t.regs 45 = k) (hkG : k + 1 ≤ G)
    (hh : t.halted = false) :
    ∃ t', Exec inp ω (okBody2 a d) t t' ∧
      t'.regs 44 = (if qBig P j (t.regs 46 / 2 * t.regs 15) ^ a ≤
          t.regs 15 ^ a * qS2 m R W (t.regs 46) ^ d then t.regs 44 else 1) ∧
      t'.regs 46 = t.regs 46 / 2 ∧ t'.regs 45 = ((k + 1 : ℕ) : ℚ) ∧ Fk okKeep2 t t' ∧
      t'.cost ≤ t.cost + 5000 * (G + 2) ^ 6 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  set W0 := 10 * (G + 2) ^ 2 with hW0
  have hGW : G + 4 ≤ W0 := by nlinarith
  have w1 : (Ex.mul (.div (.r 46) (.c 2)) (.r 15)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have w2 : (Ex.sub (.r 41) (.mul (.r 42) (.r 43))).wf TB := by
    simp (maxDischargeDepth := 8) [hTB]
  have w3 : (Ex.div (.r 46) (.c 2)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have w4 : (Ex.add (.r 45) (.c 1)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have hR2 : ratSize (t.regs 46 / 2) ≤ G + 4 := by have := ratSize_div_le (t.regs 46) 2; rw [ratSize_two] at this; omega
  -- step 1
  set t1 := setS inp ω 47 (.mul (.div (.r 46) (.c 2)) (.r 15)) t with ht1
  have g1 : Fk (· ≠ 47) t t1 := Fk_set _ inp ω 47 (by norm_num) (by simp) _ w1 t
  have v1 : t1.regs 47 = t.regs 46 / 2 * t.regs 15 := by
    rw [ht1, setS_regs_self _ _ _ _ _ w1 (hTB 47 (by norm_num))]; simp
  have c1 : t1.cost ≤ t.cost + 7 * (2 * W0 + 6) := by
    have := setS_cost_le inp ω 47 _ t w1 (hTB 47 (by norm_num)) W0
      (by simp only [SzLe_mul, SzLe_div, SzLe_r, SzLe_c, ev_div, ev_r, ev_c]
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> (try rw [ratSize_two]) <;> omega)
    simpa [Ex.nodes] using this
  have hh1 : t1.halted = false := by rw [g1.2.2.2.2.2, hh]
  -- step 2: bigLoop
  obtain ⟨t2, ex2, v2, fr2, m2, p2, o2, c2', hl2, cost2⟩ := bigLoop_spec inp ω 47 48 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) j G P t1
    (by rw [g1.1 11 (by norm_num) (by norm_num), hj]) hjG
    (fun l hl => by rw [g1.2.1]; exact hP l hl) hPG (by rw [v1]; exact hRT) hh1
  have g2 : Fk (fun x => x ≠ 20 ∧ x ≠ 48) t1 t2 :=
    Fk_of_scan _ 48 (by simp) (by simp) t1 t2 fr2 m2 p2 o2 c2' hl2 hh1
  rw [v1] at v2
  -- step 3: sLoop2
  obtain ⟨t3, ex3, v3, fr3, m3, p3, o3, c3', hl3, cost3⟩ := sLoop2_spec inp ω 46 49 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m G R W t2
    (by rw [g2.1 10 (by norm_num) (by norm_num), g1.1 10 (by norm_num) (by norm_num), hm]) hmG
    (fun i hi => by rw [g2.2.1, g1.2.1]; exact hW i hi) hWG
    (fun i hi => by rw [g2.2.1, g1.2.1]; exact hR i hi) hRG
    (by rw [g2.1 46 (by norm_num) (by norm_num), g1.1 46 (by norm_num) (by norm_num)]; exact hR46) hl2
  have g3 : Fk (fun x => x ≠ 20 ∧ x ≠ 49) t2 t3 :=
    Fk_of_scan _ 49 (by simp) (by simp) t2 t3 fr3 m3 p3 o3 c3' hl3 hl2
  have e46 : t2.regs 46 = t.regs 46 := by
    rw [g2.1 46 (by norm_num) (by norm_num), g1.1 46 (by norm_num) (by norm_num)]
  rw [e46] at v3
  have r3 : ∀ x < 1000, x ≠ 20 → x ≠ 47 → x ≠ 48 → x ≠ 49 → t3.regs x = t.regs x := by
    intro x hx a' b' c' d'
    rw [g3.1 x hx ⟨a', d'⟩, g2.1 x hx ⟨a', c'⟩, g1.1 x hx b']
  have v48 : t3.regs 48 = qBig P j (t.regs 46 / 2 * t.regs 15) := by
    rw [g3.1 48 (by norm_num) (by norm_num), v2]
  have v15 : t3.regs 15 = t.regs 15 := r3 15 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  -- sizes
  set S0 := 2 * (G * G) + 3 with hS0
  have sBig := qBig_size P j G hPG (t.regs 46 / 2 * t.regs 15)
  have sS := qS2_size m R W G hWG (t.regs 46)
  have hjj : j * G ≤ G * G := Nat.mul_le_mul_right _ hjG
  have hmm : m * G ≤ G * G := Nat.mul_le_mul_right _ hmG
  set X := qBig P j (t.regs 46 / 2 * t.regs 15) with hX
  set T := t.regs 15 with hTdef
  set V := qS2 m R W (t.regs 46) with hV
  have hGG : G ≤ G * G := Nat.le_mul_self G
  have sX : ratSize X ≤ S0 := by omega
  have sV : ratSize V ≤ S0 := by omega
  have sT : ratSize T ≤ S0 := by omega
  have haS : a ≤ S0 := by omega
  have hdS : d ≤ S0 := by omega
  -- step 4-6: powers
  obtain ⟨t4, ex4, v4, g4, cost4⟩ := powS_spec inp ω 48 41 (by norm_num) (by norm_num) (by norm_num)
    a S0 t3 (by rw [v48]; exact sX) haS
  obtain ⟨t5, ex5, v5, g5, cost5⟩ := powS_spec inp ω 15 42 (by norm_num) (by norm_num) (by norm_num)
    a S0 t4 (by rw [g4.1 15 (by norm_num) (by norm_num), v15]; exact sT) haS
  obtain ⟨t6, ex6, v6, g6, cost6⟩ := powS_spec inp ω 49 43 (by norm_num) (by norm_num) (by norm_num)
    d S0 t5 (by rw [g5.1 49 (by norm_num) (by norm_num), g4.1 49 (by norm_num) (by norm_num), v3]
                exact sV) hdS
  have x41 : t6.regs 41 = X ^ a := by
    rw [g6.1 41 (by norm_num) (by norm_num), g5.1 41 (by norm_num) (by norm_num), v4, v48]
  have x42 : t6.regs 42 = T ^ a := by
    rw [g6.1 42 (by norm_num) (by norm_num), v5, g4.1 15 (by norm_num) (by norm_num), v15]
  have x43 : t6.regs 43 = V ^ d := by
    rw [v6, g5.1 49 (by norm_num) (by norm_num), g4.1 49 (by norm_num) (by norm_num), v3]
  -- flag
  set Wf := 8 * (G * S0 + 3) + 8 with hWf
  have pX := ratSize_pow_le X a
  have pT := ratSize_pow_le T a
  have pV := ratSize_pow_le V d
  have hGS : a * ratSize X ≤ G * S0 := Nat.mul_le_mul haG sX
  have hGT : a * ratSize T ≤ G * S0 := Nat.mul_le_mul haG sT
  have hGV : d * ratSize V ≤ G * S0 := Nat.mul_le_mul hdG sV
  have sTV := ratSize_mul_le (T ^ a) (V ^ d)
  have sD := ratSize_sub_le (X ^ a) (T ^ a * V ^ d)
  obtain ⟨t7, ex7, v7, g7, cost7⟩ := flagIf_spec inp ω _ w2 44 (by norm_num) t6 Wf
    (by simp only [SzLe_sub, SzLe_mul, SzLe_r, ev_mul, ev_r]
        rw [x41, x42, x43]
        refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> omega)
    (by simp only [ev_sub, ev_mul, ev_r]; rw [x41, x42, x43]; omega) (by omega)
  -- step 8, 9
  have hh6 : t6.halted = false := by
    rw [g6.2.2.2.2.2, g5.2.2.2.2.2, g4.2.2.2.2.2, g3.2.2.2.2.2, hl2]
  have hh7 : t7.halted = false := by rw [g7.2.2.2.2.2, hh6]
  have r6 : ∀ x < 1000, x ≠ 20 → x ≠ 41 → x ≠ 42 → x ≠ 43 → x ≠ 47 → x ≠ 48 → x ≠ 49 →
      t6.regs x = t.regs x := by
    intro x hx a1 a2 a3 a4 a5 a6 a7
    rw [g6.1 x hx a4, g5.1 x hx a3, g4.1 x hx a2, r3 x hx a1 a5 a6 a7]
  set t8 := setS inp ω 46 (.div (.r 46) (.c 2)) t7 with ht8
  have g8 : Fk (· ≠ 46) t7 t8 := Fk_set _ inp ω 46 (by norm_num) (by simp) _ w3 t7
  have e46' : t7.regs 46 = t.regs 46 := by
    rw [g7.1 46 (by norm_num) (by norm_num)]
    exact r6 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have c8 : t8.cost ≤ t7.cost + 4 * (2 * W0 + 6) := by
    have := setS_cost_le inp ω 46 _ t7 w3 (hTB 46 (by norm_num)) W0
      (by simp only [SzLe_div, SzLe_r, SzLe_c, ev_r, ev_c]; rw [e46', ratSize_two]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    simpa [Ex.nodes] using this
  set t9 := setS inp ω 45 (.add (.r 45) (.c 1)) t8 with ht9
  have g9 : Fk (· ≠ 45) t8 t9 := Fk_set _ inp ω 45 (by norm_num) (by simp) _ w4 t8
  have e45 : t8.regs 45 = k := by
    rw [g8.1 45 (by norm_num) (by norm_num), g7.1 45 (by norm_num) (by norm_num),
      r6 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num), h45]
  have c9 : t9.cost ≤ t8.cost + 4 * (2 * W0 + 6) := by
    have hk := ratSize_nat_small k
    have := setS_cost_le inp ω 45 _ t8 w4 (hTB 45 (by norm_num)) W0
      (by simp only [SzLe_add, SzLe_r, SzLe_c, ev_r, ev_c]; rw [e45, ratSize_one']
          refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    simpa [Ex.nodes] using this
  have hex : Exec inp ω (okBody2 a d) t t9 :=
    Exec.seq (exec_set 47 _ t w1 (hTB 47 (by norm_num))) (Exec.seq ex2 (Exec.seq ex3
      (Exec.seq ex4 (Exec.seq ex5 (Exec.seq ex6 (Exec.seq ex7
        (Exec.seq (exec_set 46 _ t7 w3 (hTB 46 (by norm_num)))
          (exec_set 45 _ t8 w4 (hTB 45 (by norm_num))))))))))
  refine ⟨t9, hex, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g9.1 44 (by norm_num) (by norm_num), g8.1 44 (by norm_num) (by norm_num), v7]
    simp only [ev_sub, ev_mul, ev_r]
    have hc : t6.regs 41 - t6.regs 42 * t6.regs 43 ≤ 0 ↔ X ^ a ≤ T ^ a * V ^ d := by
      rw [x41, x42, x43, sub_nonpos]
    have e44 : t6.regs 44 = t.regs 44 :=
      r6 44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    simp only [hc, e44]
  · rw [g9.1 46 (by norm_num) (by norm_num), ht8, setS_regs_self _ _ _ _ _ w3 (hTB 46 (by norm_num))]
    simp [e46']
  · rw [ht9, setS_regs_self _ _ _ _ _ w4 (hTB 45 (by norm_num))]
    simp [e45]
  · have q1 : Fk okKeep2 t t1 := Fk.mono (fun x hx => by unfold okKeep2 at hx; omega) g1
    have q2 : Fk okKeep2 t1 t2 := Fk.mono (fun x hx => by unfold okKeep2 at hx; omega) g2
    have q3 : Fk okKeep2 t2 t3 := Fk.mono (fun x hx => by unfold okKeep2 at hx; omega) g3
    have q4 : Fk okKeep2 t3 t4 := Fk.mono (fun x hx => by unfold okKeep2 at hx; omega) g4
    have q5 : Fk okKeep2 t4 t5 := Fk.mono (fun x hx => by unfold okKeep2 at hx; omega) g5
    have q6 : Fk okKeep2 t5 t6 := Fk.mono (fun x hx => by unfold okKeep2 at hx; omega) g6
    have q7 : Fk okKeep2 t6 t7 := Fk.mono (fun x hx => by unfold okKeep2 at hx; omega) g7
    have q8 : Fk okKeep2 t7 t8 := Fk.mono (fun x hx => by unfold okKeep2 at hx; omega) g8
    have q9 : Fk okKeep2 t8 t9 := Fk.mono (fun x hx => by unfold okKeep2 at hx; omega) g9
    exact (((((((q1.trans q2).trans q3).trans q4).trans q5).trans q6).trans q7).trans q8).trans q9
  · -- cost accounting
    obtain ⟨Y, hY⟩ : ∃ Y, Y = G + 2 := ⟨_, rfl⟩
    have hY1 : 1 ≤ Y := by omega
    have hYsq : Y ^ 2 = G * G + 4 * G + 4 := by rw [hY]; ring
    have hS0Y : S0 + 1 ≤ 2 * Y ^ 2 := by omega
    have b4 := powS_cost_bound a S0 Y haS hS0Y hY1
    have b5 := powS_cost_bound a S0 Y haS hS0Y hY1
    have b6 := powS_cost_bound d S0 Y hdS hS0Y hY1
    have hG1 : (G + 1) ^ 3 ≤ Y ^ 6 := by
      calc (G + 1) ^ 3 ≤ Y ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ ≤ Y ^ 6 := Nat.pow_le_pow_right hY1 (by norm_num)
    have hW0Y : W0 ≤ 10 * Y ^ 6 := by
      have : (G + 2) ^ 2 ≤ Y ^ 6 := by
        rw [← hY]; exact Nat.pow_le_pow_right hY1 (by norm_num)
      omega
    have hWfY : Wf ≤ 80 * Y ^ 6 := by
      rw [hWf, hS0, hY]; exact Wf_bound G
    have h6 : 1 ≤ Y ^ 6 := Nat.one_le_pow _ _ hY1
    have hY6 : (G + 2) ^ 6 = Y ^ 6 := by rw [hY]
    rw [hY6]
    simp only [Ex.nodes] at cost7
    omega

theorem okTest2_cost_aux (G : ℕ) : 5000 * (G + 2) ^ 6 + 9 * (10 * (G + 2) ^ 2) + 31 ≤
    5100 * (G + 2) ^ 6 := by
  have h2 : 16 * (G + 2) ^ 2 ≤ (G + 2) ^ 6 := by
    have : 16 ≤ (G + 2) ^ 4 := by
      have := Nat.pow_le_pow_left (show 2 ≤ G + 2 by omega) 4; simpa using this
    calc 16 * (G + 2) ^ 2 ≤ (G + 2) ^ 4 * (G + 2) ^ 2 := Nat.mul_le_mul_right _ this
      _ = (G + 2) ^ 6 := by ring
  have h3 : 1 ≤ (G + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

/-- The second half of the `ℓq` test (the program's loop test). -/
def qOK2L (a d m : ℕ) (R W P : ℕ → ℚ) (j : ℕ) (T : ℚ) : Prop :=
  ∀ k, 1 ≤ k → k + 1 ≤ OnlineSelfishLB.numGroups m →
    qBig P j (qr (pmax R m) (k + 1) * T) ^ a ≤ T ^ a * qS2 m R W (qr (pmax R m) k) ^ d

def okTest2 (a d : ℕ) : St :=
  .seq (sSet 44 (.c 0)) (.seq (sSet 45 (.c 1)) (.seq (sSet 46 (.r 13))
    (sWhile (.sub (.r 14) (.r 45)) (okBody2 a d))))

open Classical in
theorem okTest2_spec (inp : List Bool) (ω : ℕ → Bool) (a d m j K B : ℕ) (top : ℚ) (P R W : ℕ → ℚ)
    (s : State) (hm : s.regs 10 = m) (hj : s.regs 11 = j) (htopr : s.regs 13 = top)
    (hKr : s.regs 14 = K) (hK : K = OnlineSelfishLB.numGroups m) (htop : top = pmax R m) (hK1 : 1 ≤ K)
    (haB : a ≤ B) (hdB : d ≤ B)
    (hKB : K ≤ B) (hmB : m ≤ B) (hjB : j ≤ B)
    (hP : ∀ l < j, s.mem ((8 * l + 1 : ℕ) : ℤ) = P l) (hPB : ∀ l < j, ratSize (P l) ≤ B)
    (hW : ∀ i < m, s.mem ((8 * i + 3 : ℕ) : ℤ) = W i) (hWB : ∀ i < m, ratSize (W i) ≤ B)
    (hR : ∀ i < m, s.mem ((8 * i + 4 : ℕ) : ℤ) = R i) (hRB : ∀ i < m, ratSize (R i) ≤ B)
    (htopB : ratSize top ≤ B) (hT : ratSize (s.regs 15) ≤ 4 * B + 5) (hh : s.halted = false) :
    ∃ t', Exec inp ω (okTest2 a d) s t' ∧
      t'.regs 44 = (if qOK2L a d m R W P j (s.regs 15) then 0 else 1) ∧ Fk okKeep2 s t' ∧
      t'.cost ≤ s.cost + (B + 2) * (5100 * (10 * B + 22) ^ 6) := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  obtain ⟨G, hG⟩ : ∃ G, G = 10 * B + 20 := ⟨_, rfl⟩
  obtain ⟨W0, hW0⟩ : ∃ W0, W0 = 10 * (G + 2) ^ 2 := ⟨_, rfl⟩
  have hGW : G + 4 ≤ W0 := by rw [hW0]; nlinarith
  let okk : ℕ → Prop := fun k => qBig P j (qr top (k + 1) * s.regs 15) ^ a ≤
    s.regs 15 ^ a * qS2 m R W (qr top k) ^ d
  have w0 : (Ex.c 0).wf TB := trivial
  have w1 : (Ex.c 1).wf TB := trivial
  have w13 : (Ex.r 13).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have we : (Ex.sub (.r 14) (.r 45)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  set u1 := setS inp ω 44 (.c 0) s with hu1
  set u2 := setS inp ω 45 (.c 1) u1 with hu2
  set u3 := setS inp ω 46 (.r 13) u2 with hu3
  have fu : Fk okKeep2 s u3 :=
    ((Fk_set _ inp ω 44 (by norm_num) (by simp [okKeep2]) _ w0 s).trans
      (Fk_set _ inp ω 45 (by norm_num) (by simp [okKeep2]) _ w1 u1)).trans
      (Fk_set _ inp ω 46 (by norm_num) (by simp [okKeep2]) _ w13 u2)
  have cu : u3.cost ≤ s.cost + 3 * (2 * W0 + 6) := by
    have c1 : u1.cost ≤ s.cost + 1 * (2 * W0 + 6) :=
      setS_cost_le inp ω 44 _ s w0 (hTB 44 (by norm_num)) W0 (by simp [ratSize_zero']; omega)
    have c2 : u2.cost ≤ u1.cost + 1 * (2 * W0 + 6) :=
      setS_cost_le inp ω 45 _ u1 w1 (hTB 45 (by norm_num)) W0 (by simp [ratSize_one']; omega)
    have c3 : u3.cost ≤ u2.cost + 1 * (2 * W0 + 6) := by
      apply setS_cost_le inp ω 46 _ u2 w13 (hTB 46 (by norm_num)) W0
      have : u2.regs 13 = top := by simp (maxDischargeDepth := 8) [hu2, hu1, hTB, htopr]
      simp only [SzLe_r, this]; omega
    omega
  have v44 : u3.regs 44 = 0 := by simp (maxDischargeDepth := 8) [hu3, hu2, hu1, hTB]
  have v45 : u3.regs 45 = 1 := by simp (maxDischargeDepth := 8) [hu3, hu2, hu1, hTB]
  have v46 : u3.regs 46 = top := by simp (maxDischargeDepth := 8) [hu3, hu2, hu1, hTB, htopr]
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = 5100 * (G + 2) ^ 6 := ⟨_, rfl⟩
  let I : ℕ → State → Prop := fun i t => i + 1 ≤ K ∧ t.regs 45 = ((i + 1 : ℕ) : ℚ) ∧
    t.regs 46 = qr top (i + 1) ∧
    t.regs 44 = (if ∀ k', 1 ≤ k' → k' < i + 1 → okk k' then 0 else 1) ∧ Fk okKeep2 s t
  have hI0 : I 0 u3 := ⟨by omega, by rw [v45]; simp, by rw [v46, qr_one],
    by rw [v44, if_pos (fun k' h1 h2 => by omega)], fu⟩
  have hcond : ∀ i t, I i t → (condS inp ω (.sub (.r 14) (.r 45)) t).cost ≤ t.cost + 9 * W0 + 25 := by
    intro i t ⟨hi, h45, _, _, hf⟩
    have e14 : t.regs 14 = K := by rw [hf.1 14 (by norm_num) (by simp [okKeep2]), hKr]
    have s14 : ratSize (t.regs 14) ≤ W0 := by
      rw [e14]; have := ratSize_nat_small K; omega
    have s45 : ratSize (t.regs 45) ≤ W0 := by
      rw [h45]; have := ratSize_nat_small (i + 1); omega
    have sd := ratSize_sub_le (t.regs 14) (t.regs 45)
    have := condS_cost_le inp ω _ t we W0
      (by simp only [SzLe_sub, SzLe_r, ev_r]; exact ⟨s14, s45, s14, s45⟩)
      (by simp only [ev_sub, ev_r]; rw [e14, h45]
          have := ratSize_nat_small K; have := ratSize_nat_small (i + 1)
          rw [e14, h45] at sd; nlinarith)
    simp only [Ex.nodes] at this
    omega
  have hstep : ∀ i t, I i t → t.halted = false → 0 < (Ex.sub (.r 14) (.r 45)).ev t → i < K - 1 ∧
      ∃ t', Exec inp ω (okBody2 a d) (condS inp ω (.sub (.r 14) (.r 45)) t) t' ∧ I (i + 1) (jmp t') ∧
        (jmp t').cost ≤ t.cost + Bd := by
    intro i t hI hth hgt
    obtain ⟨hi, h45, h46, h44, hf⟩ := hI
    have e14 : t.regs 14 = K := by rw [hf.1 14 (by norm_num) (by simp [okKeep2]), hKr]
    have hiK : i + 1 < K := by
      simp only [ev_sub, ev_r, e14, h45] at hgt
      have : ((i + 1 : ℕ) : ℚ) < K := by linarith
      exact_mod_cast this
    refine ⟨by omega, ?_⟩
    set t0 := condS inp ω (.sub (.r 14) (.r 45)) t with ht0
    have f0 : Fk okKeep2 t t0 := Fk_cond _ inp ω _ we t
    have r0 : ∀ x < 1000, t0.regs x = t.regs x := fun x hx => condS_regs _ _ _ _ we x (hTB x hx)
    have ef : ∀ x < 1000, okKeep2 x → t0.regs x = s.regs x := fun x hx hk =>
      (r0 x hx).trans (hf.1 x hx hk)
    have sR := qr_size top B (i + 1) (by omega) htopB
    have sR2 := qr_size top B (i + 2) (by omega) htopB
    have hR2 : t0.regs 46 / 2 = qr top (i + 2) := by
      rw [r0 46 (by norm_num), h46, qr_succ top (i + 1) (by omega)]
    obtain ⟨t', ex', v44', v46', v45', fk', cost'⟩ := okBody2_spec inp ω a d m j G (i + 1) P R W t0
      (by rw [ef 10 (by norm_num) (by simp [okKeep2]), hm])
      (by rw [ef 11 (by norm_num) (by simp [okKeep2]), hj]) (by omega) (by omega) (by omega) (by omega)
      (fun l hl => by rw [f0.2.1, hf.2.1]; exact hP l hl) (fun l hl => (hPB l hl).trans (by omega))
      (fun i hi => by rw [f0.2.1, hf.2.1]; exact hW i hi) (fun i hi => (hWB i hi).trans (by omega))
      (fun i hi => by rw [f0.2.1, hf.2.1]; exact hR i hi) (fun i hi => (hRB i hi).trans (by omega))
      (by rw [r0 46 (by norm_num), h46]; omega)
      (by rw [ef 15 (by norm_num) (by simp [okKeep2])]; omega)
      (by rw [hR2, ef 15 (by norm_num) (by simp [okKeep2])]
          have := ratSize_mul_le (qr top (i + 2)) (s.regs 15)
          omega)
      (by rw [r0 45 (by norm_num), h45]) (by omega)
      (by rw [f0.2.2.2.2.2, hf.2.2.2.2.2, hh])
    refine ⟨t', ex', ⟨by omega, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [jmp_regs _ _ (by norm_num), v45']
    · rw [jmp_regs _ _ (by norm_num), v46', hR2]
    · rw [jmp_regs _ _ (by norm_num), v44', hR2, r0 44 (by norm_num), h44,
        ef 15 (by norm_num) (by simp [okKeep2]), r0 46 (by norm_num), h46]
      by_cases hok : okk (i + 1)
      · have hok' : qBig P j (qr top (i + 2) * s.regs 15) ^ a ≤
            s.regs 15 ^ a * qS2 m R W (qr top (i + 1)) ^ d := hok
        rw [if_pos hok']
        congr 1
        apply propext
        constructor
        · intro h k' h1 h2
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with h3 | h3
          · exact h k' h1 h3
          · subst h3; exact hok
        · intro h k' h1 h2; exact h k' h1 (by omega)
      · have hok' : ¬ qBig P j (qr top (i + 2) * s.regs 15) ^ a ≤
            s.regs 15 ^ a * qS2 m R W (qr top (i + 1)) ^ d := hok
        rw [if_neg hok', if_neg]
        intro h; exact hok (h (i + 1) (by omega) (by omega))
    · exact (hf.trans f0).trans (fk'.trans (Fk_jmp _ t'))
    · rw [jmp_cost']
      have hc0 := hcond i t ⟨hi, h45, h46, h44, hf⟩
      rw [← ht0] at hc0
      have := okTest2_cost_aux G
      rw [← hW0] at this
      omega
  obtain ⟨i, s0, hin, hex, ⟨hi, h45, h46, h44, hf⟩, hle, hcost⟩ :=
    while_cnt I (.sub (.r 14) (.r 45)) we (okBody2 a d) Bd (K - 1) hstep
      (fun i t hI => (hcond i t hI).trans (by
        have := okTest2_cost_aux G; rw [← hW0] at this; omega)) u3 hI0
      (by rw [fu.2.2.2.2.2, hh])
  have hiK : i + 1 = K := by
    have e14 : s0.regs 14 = K := by rw [hf.1 14 (by norm_num) (by simp [okKeep2]), hKr]
    simp only [ev_sub, ev_r, e14, h45] at hle
    have : (K : ℚ) ≤ ((i + 1 : ℕ) : ℚ) := by linarith
    have : K ≤ i + 1 := by exact_mod_cast this
    omega
  refine ⟨_, .seq (exec_set 44 _ s w0 (hTB 44 (by norm_num))) (.seq (exec_set 45 _ u1 w1
    (hTB 45 (by norm_num))) (.seq (exec_set 46 _ u2 w13 (hTB 46 (by norm_num))) hex)), ?_, ?_, ?_⟩
  · rw [condS_regs _ _ _ _ we 44 (hTB 44 (by norm_num)), h44, hiK]
    congr 1
    apply propext
    unfold qOK2L
    rw [← hK, ← htop]
    constructor
    · intro h k h1 h2; exact h k h1 (by omega)
    · intro h k h1 h2; exact h k h1 (by omega)
  · exact hf.trans (Fk_cond _ inp ω _ we s0)
  · have hBdG : Bd ≤ 5100 * (10 * B + 22) ^ 6 := by rw [hBd, hG]
    have h1 : (i + 1) * Bd ≤ B * Bd := Nat.mul_le_mul_right _ (by omega)
    have h2 : 3 * (2 * W0 + 6) ≤ Bd := by
      rw [hBd, hW0]
      have : (G + 2) ^ 2 ≤ (G + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h8 : 1 ≤ (G + 2) ^ 6 := Nat.one_le_pow _ _ (by omega)
      omega
    have h3 : (B + 2) * Bd ≤ (B + 2) * (5100 * (10 * B + 22) ^ 6) := Nat.mul_le_mul_left _ hBdG
    have h4 : (B + 2) * Bd = B * Bd + Bd + Bd := by ring
    omega

/-! ## The search for `Λ_j = 2^Z` -/

def search2 (a d : ℕ) : St :=
  .seq (pmaxLoop 41) (.seq (sSet 42 (.div (.r 13) (.r 41))) (.seq (rpow 42 43)
    (.seq (sSet 15 (.div (.c 1) (.r 43))) (.seq (okTest2 a d)
      (sWhile (.r 44) (.seq (sSet 15 (.mul (.c 2) (.r 15))) (okTest2 a d)))))))

theorem okKeep2_of_search (x : ℕ) (h : searchKeep x) : okKeep2 x := by
  unfold searchKeep at h; unfold okKeep2; omega

theorem search2_cost_aux (B X a b c d e f : ℕ) (hX : X = (10 * B + 22) ^ 6)
    (ha : a ≤ 1000 * (B + 1) ^ 3) (hb : b ≤ 2000 * (2 * B + 3) ^ 2) (hc : c ≤ X)
    (hd : d ≤ (B + 2) * (5100 * X)) (he : e ≤ (B + 1) * ((B + 3) * (5200 * X))) (hf : f ≤ X) :
    a + b + c + d + e + f ≤ (B + 3) ^ 2 * (6000 * X) := by
  have h1 : (B + 1) ^ 3 ≤ X := by
    rw [hX]; exact (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h2 : (2 * B + 3) ^ 2 ≤ X := by
    rw [hX]
    calc (2 * B + 3) ^ 2 ≤ (10 * B + 22) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (10 * B + 22) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e1 : (B + 3) ^ 2 * (6000 * X) = (B + 1) * ((B + 3) * (5200 * X)) +
      (B + 2) * (5100 * X) + (800 * (B * B) + 10100 * B + 28200) * X := by ring
  have e2 : 3003 * X ≤ (800 * (B * B) + 10100 * B + 28200) * X :=
    Nat.mul_le_mul_right _ (by omega)
  omega

open Classical in
theorem search2_spec (inp : List Bool) (ω : ℕ → Bool) (a d m j K B : ℕ) (top : ℚ) (P R W : ℕ → ℚ)
    (Z : ℤ) (s : State) (hm : s.regs 10 = m) (hj : s.regs 11 = j) (htopr : s.regs 13 = top)
    (hKr : s.regs 14 = K) (hK : K = OnlineSelfishLB.numGroups m) (htop : top = pmax R m)
    (hK1 : 1 ≤ K) (haB : a ≤ B) (hdB : d ≤ B) (hKB : K ≤ B) (hmB : m ≤ B) (hjB : j ≤ B) (hj0 : 0 < j)
    (hP : ∀ l < j, s.mem ((8 * l + 1 : ℕ) : ℤ) = P l) (hPB : ∀ l < j, ratSize (P l) ≤ B)
    (hPpos : ∀ l < j, 0 < P l)
    (hW : ∀ i < m, s.mem ((8 * i + 3 : ℕ) : ℤ) = W i) (hWB : ∀ i < m, ratSize (W i) ≤ B)
    (hR : ∀ i < m, s.mem ((8 * i + 4 : ℕ) : ℤ) = R i) (hRB : ∀ i < m, ratSize (R i) ≤ B)
    (htopB : ratSize top ≤ B) (htop0 : 0 < top)
    (hZ1 : qz0 m R P j ≤ Z) (hZ2 : Z ≤ qz0 m R P j + (K - 1 : ℕ))
    (hZ : ∀ z, qz0 m R P j ≤ z → (qOK2L a d m R W P j ((2 : ℚ) ^ z) ↔ Z ≤ z))
    (hh : s.halted = false) :
    ∃ t', Exec inp ω (search2 a d) s t' ∧ t'.regs 15 = (2 : ℚ) ^ Z ∧ Fk searchKeep s t' ∧
      t'.cost ≤ s.cost + (B + 3) ^ 2 * (6000 * (10 * B + 22) ^ 6) := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  obtain ⟨X, hX⟩ : ∃ X, X = (10 * B + 22) ^ 6 := ⟨_, rfl⟩
  -- pmax P j
  obtain ⟨s1, ex1, v1, fr1, m1, p1, o1, c1', hl1, cost1⟩ := mxLoop_spec inp ω 1 11 41 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) j B P s hj hjB hP hPB hh
  have g1 : Fk searchKeep s s1 :=
    Fk_of_scan _ 41 (by simp [searchKeep]) (by simp [searchKeep]) s s1 fr1 m1 p1 o1 c1' hl1 hh
  set pm := pmax P j with hpm
  have hpm0 : 0 < pm := pmax_pos P j hj0 (hPpos 0 hj0)
  have hpmB : ratSize pm ≤ B + 2 := pmax_size P j B hPB j le_rfl
  -- q = top / pm
  have w2 : (Ex.div (.r 13) (.r 41)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  set s2 := setS inp ω 42 (.div (.r 13) (.r 41)) s1 with hs2
  have g2 : Fk searchKeep s1 s2 := Fk_set _ inp ω 42 (by norm_num) (by simp [searchKeep]) _ w2 s1
  have e13 : s1.regs 13 = top := by rw [g1.1 13 (by norm_num) (by simp [searchKeep]), htopr]
  have v2 : s2.regs 42 = top / pm := by
    rw [hs2, setS_regs_self _ _ _ _ _ w2 (hTB 42 (by norm_num))]; simp [e13, v1, hpm]
  have hqB : ratSize (top / pm) ≤ 2 * B + 2 := by have := ratSize_div_le top pm; omega
  have hq0 : 0 < top / pm := div_pos htop0 hpm0
  have c2 : s2.cost ≤ s1.cost + 4 * (2 * (2 * B + 2) + 6) := by
    have := setS_cost_le inp ω 42 _ s1 w2 (hTB 42 (by norm_num)) (2 * B + 2)
      (by simp only [SzLe_div, SzLe_r, ev_r]; rw [e13, v1]; exact ⟨by omega, by omega, by omega, by omega⟩)
    simpa [Ex.nodes] using this
  have hh2 : s2.halted = false := by rw [g2.2.2.2.2.2, g1.2.2.2.2.2, hh]
  -- rpow
  obtain ⟨s3, ex3, v3, fr3, cost3⟩ := rpow_spec inp ω 42 43 (by norm_num) (by norm_num)
    (by norm_num) (top / pm) hq0 s2 v2 hh2
  have g3 : Fk searchKeep s2 s3 := Fk_of_FrR _ 43 (by simp [searchKeep]) s2 s3 fr3 hh2
  set L := Int.log 2 (top / pm) with hL
  have hLB := log_natAbs_le (top / pm) hq0
  rw [← hL] at hLB
  -- T0 = 1 / 2^L = 2^qz0
  have hz0 : qz0 m R P j = -L := by
    unfold qz0
    rw [← htop, ← hpm, show pm / top = (top / pm)⁻¹ by rw [inv_div], Int.clog_inv]
  have w4 : (Ex.div (.c 1) (.r 43)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  set s4 := setS inp ω 15 (.div (.c 1) (.r 43)) s3 with hs4
  have g4 : Fk searchKeep s3 s4 := Fk_set _ inp ω 15 (by norm_num) (by simp [searchKeep]) _ w4 s3
  have v4 : s4.regs 15 = (2 : ℚ) ^ qz0 m R P j := by
    rw [hs4, setS_regs_self _ _ _ _ _ w4 (hTB 15 (by norm_num))]
    simp only [ev_div, ev_c, ev_r]
    rw [v3, hz0, zpow_neg, one_div]
  have c4 : s4.cost ≤ s3.cost + 4 * (2 * (2 * B + 6) + 6) := by
    have hs43 : ratSize ((2 : ℚ) ^ L) ≤ 2 * B + 6 := by rw [ratSize_two_zpow]; omega
    have hs41 : ratSize (1 / (2 : ℚ) ^ L) ≤ 2 * B + 6 := by
      rw [one_div, ← zpow_neg, ratSize_two_zpow]; omega
    have := setS_cost_le inp ω 15 _ s3 w4 (hTB 15 (by norm_num)) (2 * B + 6)
      (by simp only [SzLe_div, SzLe_r, SzLe_c, ev_r, ev_c]; rw [v3, ratSize_one']
          exact ⟨by omega, hs43, by omega, hs43⟩)
    simpa [Ex.nodes] using this
  have g04 : Fk searchKeep s s4 := ((g1.trans g2).trans g3).trans g4
  have hh4 : s4.halted = false := by rw [g04.2.2.2.2.2, hh]
  obtain ⟨z0, hz0def⟩ : ∃ z0, z0 = qz0 m R P j := ⟨_, rfl⟩
  rw [← hz0def] at hZ1 hZ2 v4 hz0
  have hZ' : ∀ z, z0 ≤ z → (qOK2L a d m R W P j ((2 : ℚ) ^ z) ↔ Z ≤ z) := by
    intro z hz; rw [hz0def] at hz; exact hZ z hz
  clear hZ
  have hz0abs : z0.natAbs ≤ 2 * B + 1 := by rw [hz0]; simp; omega
  -- first test
  have ek : ∀ x < 1000, searchKeep x → s4.regs x = s.regs x := g04.1
  have hTsz : ∀ k : ℕ, k ≤ K - 1 → ratSize ((2 : ℚ) ^ (z0 + k)) ≤ 4 * B + 5 := by
    intro k hk; rw [ratSize_two_zpow]; omega
  obtain ⟨s5, ex5, v5, g5, cost5⟩ := okTest2_spec inp ω a d m j K B top P R W s4
    (by rw [ek 10 (by norm_num) (by simp [searchKeep]), hm])
    (by rw [ek 11 (by norm_num) (by simp [searchKeep]), hj])
    (by rw [ek 13 (by norm_num) (by simp [searchKeep]), htopr])
    (by rw [ek 14 (by norm_num) (by simp [searchKeep]), hKr]) hK htop hK1 haB hdB hKB hmB hjB
    (fun l hl => by rw [g04.2.1]; exact hP l hl) hPB (fun i hi => by rw [g04.2.1]; exact hW i hi)
    hWB (fun i hi => by rw [g04.2.1]; exact hR i hi) hRB htopB (by rw [v4]; have := hTsz 0 (by omega); simpa using this) hh4
  rw [v4] at v5
  -- the loop
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = (B + 3) * (5200 * X) := ⟨_, rfl⟩
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, (n0 : ℤ) = Z - z0 := ⟨(Z - z0).toNat, by omega⟩
  have hn0K : n0 ≤ K - 1 := by omega
  have w15 : (Ex.mul (.c 2) (.r 15)).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have w44 : (Ex.r 44).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  let I : ℕ → State → Prop := fun k t => k ≤ n0 ∧ t.regs 15 = (2 : ℚ) ^ (z0 + k) ∧
    t.regs 44 = (if qOK2L a d m R W P j ((2 : ℚ) ^ (z0 + k)) then 0 else 1) ∧ Fk searchKeep s t
  have hI0 : I 0 s5 := by
    refine ⟨by omega, ?_, ?_, g04.trans (Fk.mono okKeep2_of_search g5)⟩
    · show s5.regs 15 = (2 : ℚ) ^ (z0 + ((0 : ℕ) : ℤ))
      rw [g5.1 15 (by norm_num) (by simp [okKeep2]), v4]; simp
    · show s5.regs 44 = (if qOK2L a d m R W P j ((2 : ℚ) ^ (z0 + ((0 : ℕ) : ℤ))) then 0 else 1)
      simpa using v5
  have hcond : ∀ k t, I k t → (condS inp ω (.r 44) t).cost ≤ t.cost + 16 := by
    intro k t ⟨_, _, h44, _⟩
    have h3 : ratSize (t.regs 44) ≤ 3 := by
      rw [h44]; split_ifs <;> simp [ratSize_zero', ratSize_one']
    have := condS_cost_le inp ω (.r 44) t w44 3 (by simpa using h3) (by simpa using h3)
    simp only [Ex.nodes] at this
    omega
  have hXlin : 22 * 22 * (10 * B + 22) ≤ X := by
    have h1 : 22 * 22 ≤ (10 * B + 22) ^ 2 := by
      have := Nat.pow_le_pow_left (show 22 ≤ 10 * B + 22 by omega) 2; simpa [sq] using this
    have h2 : (10 * B + 22) ^ 3 = (10 * B + 22) ^ 2 * (10 * B + 22) := by ring
    have h3 : 22 * 22 * (10 * B + 22) ≤ (10 * B + 22) ^ 2 * (10 * B + 22) :=
      Nat.mul_le_mul_right _ h1
    have h4 : (10 * B + 22) ^ 3 ≤ (10 * B + 22) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hX8 : 16 + 6 + 4 * (2 * (4 * B + 9) + 6) ≤ X := by omega
  have hXBd : 5200 * X ≤ Bd := by rw [hBd]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hstep : ∀ k t, I k t → t.halted = false → 0 < (Ex.r 44).ev t → k < n0 ∧
      ∃ t', Exec inp ω (.seq (sSet 15 (.mul (.c 2) (.r 15))) (okTest2 a d))
        (condS inp ω (.r 44) t) t' ∧ I (k + 1) (jmp t') ∧ (jmp t').cost ≤ t.cost + Bd := by
    intro k t ⟨hk, h15, h44, hf⟩ hth hgt
    have hnot : ¬ qOK2L a d m R W P j ((2 : ℚ) ^ (z0 + k)) := by
      intro hq; simp only [ev_r] at hgt; rw [h44, if_pos hq] at hgt; simp at hgt
    have hlt : z0 + k < Z := by
      by_contra hc; exact hnot ((hZ' (z0 + k) (by omega)).mpr (by omega))
    refine ⟨by omega, ?_⟩
    set t0 := condS inp ω (.r 44) t with ht0
    have f0 : Fk searchKeep t t0 := Fk_cond _ inp ω _ w44 t
    have r0 : ∀ x < 1000, t0.regs x = t.regs x := fun x hx => condS_regs _ _ _ _ w44 x (hTB x hx)
    set t1 := setS inp ω 15 (.mul (.c 2) (.r 15)) t0 with ht1
    have f1 : Fk (fun x => okKeep2 x ∧ x ≠ 15) t0 t1 :=
      Fk_set _ inp ω 15 (by norm_num) (by simp) _ w15 t0
    have v15 : t1.regs 15 = (2 : ℚ) ^ (z0 + (k + 1 : ℕ)) := by
      rw [ht1, setS_regs_self _ _ _ _ _ w15 (hTB 15 (by norm_num))]
      simp only [ev_mul, ev_c, ev_r]
      rw [r0 15 (by norm_num), h15, Nat.cast_succ, ← add_assoc, zpow_add_one₀ two_ne_zero]
      ring
    have c1 : t1.cost ≤ t0.cost + 4 * (2 * (4 * B + 9) + 6) := by
      have hs := hTsz k (by omega)
      have := setS_cost_le inp ω 15 _ t0 w15 (hTB 15 (by norm_num)) (4 * B + 9)
        (by simp only [SzLe_mul, SzLe_r, SzLe_c, ev_r, ev_c]; rw [r0 15 (by norm_num), h15, ratSize_two]
            exact ⟨by omega, by omega, by omega, by omega⟩)
      simpa [Ex.nodes] using this
    have ek' : ∀ x < 1000, okKeep2 x → x ≠ 15 → searchKeep x → t1.regs x = s.regs x := by
      intro x hx hk hx15 hs
      rw [f1.1 x hx ⟨hk, hx15⟩, f0.1 x hx hs, hf.1 x hx hs]
    have hth1 : t1.halted = false := by rw [f1.2.2.2.2.2, f0.2.2.2.2.2, hth]
    obtain ⟨t2, ex2, v2, g2', cost2⟩ := okTest2_spec inp ω a d m j K B top P R W t1
      (by rw [ek' 10 (by norm_num) (by simp [okKeep2]) (by norm_num) (by simp [searchKeep]), hm])
      (by rw [ek' 11 (by norm_num) (by simp [okKeep2]) (by norm_num) (by simp [searchKeep]), hj])
      (by rw [ek' 13 (by norm_num) (by simp [okKeep2]) (by norm_num) (by simp [searchKeep]), htopr])
      (by rw [ek' 14 (by norm_num) (by simp [okKeep2]) (by norm_num) (by simp [searchKeep]), hKr])
      hK htop hK1 haB hdB hKB hmB hjB (fun l hl => by rw [f1.2.1, f0.2.1, hf.2.1]; exact hP l hl) hPB
      (fun i hi => by rw [f1.2.1, f0.2.1, hf.2.1]; exact hW i hi) hWB
      (fun i hi => by rw [f1.2.1, f0.2.1, hf.2.1]; exact hR i hi) hRB htopB
      (by rw [v15]; exact hTsz (k + 1) (by omega)) hth1
    rw [v15] at v2
    refine ⟨t2, .seq (exec_set 15 _ t0 w15 (hTB 15 (by norm_num))) ex2, ⟨by omega, ?_, ?_, ?_⟩, ?_⟩
    · rw [jmp_regs _ _ (by norm_num), g2'.1 15 (by norm_num) (by simp [okKeep2]), v15]
    · rw [jmp_regs _ _ (by norm_num), v2]
    · have fs : Fk searchKeep t0 t1 := Fk_set _ inp ω 15 (by norm_num) (by simp [searchKeep]) _ w15 t0
      exact ((hf.trans f0).trans fs).trans ((Fk.mono okKeep2_of_search g2').trans (Fk_jmp _ t2))
    · rw [jmp_cost']
      have hc0 := hcond k t ⟨hk, h15, h44, hf⟩
      rw [← ht0] at hc0
      have hBd' : (B + 2) * (5100 * (10 * B + 22) ^ 6) + X ≤ Bd := by
        rw [hBd, ← hX]
        have e : (B + 3) * (5200 * X) = (B + 2) * (5100 * X) + (B + 2) * (100 * X) + 5200 * X := by
          ring
        omega
      rw [← hX] at cost2 hBd'
      omega
  obtain ⟨k, s0, hkn, hex, ⟨hk, h15, h44, hf⟩, hle, hcost⟩ :=
    while_cnt I (.r 44) w44 _ Bd n0 hstep
      (fun k t hI => (hcond k t hI).trans (by
        omega)) s5 hI0 (by rw [g5.2.2.2.2.2, hh4])
  have hok : qOK2L a d m R W P j ((2 : ℚ) ^ (z0 + k)) := by
    by_contra hc
    simp only [ev_r, h44, if_neg hc] at hle; norm_num at hle
  have hZk : z0 + k = Z := by
    have := (hZ' (z0 + k) (by omega)).mp hok
    omega
  refine ⟨_, .seq ex1 (.seq (exec_set 42 _ s1 w2 (hTB 42 (by norm_num))) (.seq ex3
    (.seq (exec_set 15 _ s3 w4 (hTB 15 (by norm_num))) (.seq ex5 hex)))), ?_, ?_, ?_⟩
  · rw [condS_regs _ _ _ _ w44 15 (hTB 15 (by norm_num)), h15, hZk]
  · exact hf.trans (Fk_cond _ inp ω _ w44 s0)
  · have hcc : (k + 1) * Bd ≤ (B + 1) * Bd := Nat.mul_le_mul_right _ (by omega)
    rw [hBd] at hcc
    have hrp : 2000 * (ratSize (top / pm) + 1) ^ 2 ≤ 2000 * (2 * B + 3) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    have hsm : 4 * (2 * (2 * B + 2) + 6) + 4 * (2 * (2 * B + 6) + 6) ≤ X := by omega
    have := search2_cost_aux B X (s1.cost - s.cost) (s3.cost - s2.cost)
      (s2.cost - s1.cost + (s4.cost - s3.cost)) (s5.cost - s4.cost)
      ((condS inp ω (Ex.r 44) s0).cost - s5.cost) 0 hX (by omega) (by omega) (by omega)
      (by rw [← hX] at cost5; omega) (by rw [hBd] at hcost; omega) (by omega)
    rw [← hX]
    omega

/-! ## `jobCore2` -/

noncomputable def lamT2 (tp : Bool) (j : ℕ) (Z : ℤ) : ℚ := if tp then 0 else lamOf j Z

def lamPart (a d : ℕ) : Bool → St
  | true => sSet 15 (.c 0)
  | false => sIf (.r 11) (sSet 15 (.c 0)) (search2 a d)

def jobCore2 (a d : ℕ) (tp : Bool) : St :=
  .seq (sSet 50 (.ld (addrE 8 1 11))) (.seq (lamPart a d tp) (.seq levLoop (sLoop2 17 18)))

theorem jobCore2_cost_aux (B X a b c d : ℕ) (hX : X = (10 * B + 22) ^ 6) (ha : a ≤ X)
    (hb : b ≤ X + (B + 3) ^ 2 * (6000 * X) + 6) (hc : c ≤ (B + 2) * (3000 * (B + 2)))
    (hd : d ≤ 1000 * (2 * B + 3 + 1) ^ 3) :
    a + b + c + d ≤ (B + 3) ^ 2 * (7000 * X) := by
  have h1 : (B + 2) * (3000 * (B + 2)) ≤ 1000 * X := by
    have : (B + 2) * (B + 2) ≤ (10 * B + 22) ^ 6 := by
      calc (B + 2) * (B + 2) = (B + 2) ^ 2 := by ring
        _ ≤ (10 * B + 22) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (10 * B + 22) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    rw [hX]; nlinarith
  have h2 : 1000 * (2 * B + 3 + 1) ^ 3 ≤ 1000 * X := by
    rw [hX]; exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
  have hX1 : 1 ≤ X := by rw [hX]; exact Nat.one_le_pow _ _ (by omega)
  have h3 : 9 * (1000 * X) ≤ (B + 3) ^ 2 * (1000 * X) :=
    Nat.mul_le_mul_right _ (by nlinarith)
  have e : (B + 3) ^ 2 * (7000 * X) = (B + 3) ^ 2 * (6000 * X) + (B + 3) ^ 2 * (1000 * X) := by ring
  omega

open Classical in
theorem jobCore2_spec (inp : List Bool) (ω : ℕ → Bool) (a d : ℕ) (tp : Bool) (m j K B : ℕ) (top : ℚ)
    (P R W : ℕ → ℚ)
    (Z : ℤ) (s : State) (hm : s.regs 10 = m) (hj : s.regs 11 = j) (htopr : s.regs 13 = top)
    (hKr : s.regs 14 = K) (hK : K = OnlineSelfishLB.numGroups m) (htop : top = pmax R m)
    (hK1 : 1 ≤ K) (haB : a ≤ B) (hdB : d ≤ B) (hKB : K ≤ B) (hmB : m ≤ B) (hjB : j ≤ B)
    (hP : ∀ l ≤ j, s.mem ((8 * l + 1 : ℕ) : ℤ) = P l) (hPB : ∀ l ≤ j, ratSize (P l) ≤ B)
    (hPpos : ∀ l < j, 0 < P l)
    (hW : ∀ i < m, s.mem ((8 * i + 3 : ℕ) : ℤ) = W i) (hWB : ∀ i < m, ratSize (W i) ≤ B)
    (hR : ∀ i < m, s.mem ((8 * i + 4 : ℕ) : ℤ) = R i) (hRB : ∀ i < m, ratSize (R i) ≤ B)
    (htopB : ratSize top ≤ B) (htop0 : 0 < top)
    (hZ : 0 < j → qz0 m R P j ≤ Z ∧ Z ≤ qz0 m R P j + (K - 1 : ℕ) ∧
      ∀ z, qz0 m R P j ≤ z → (qOK2L a d m R W P j ((2 : ℚ) ^ z) ↔ Z ≤ z))
    (hh : s.halted = false) :
    ∃ t', Exec inp ω (jobCore2 a d tp) s t' ∧
      t'.regs 15 = lamT2 tp j Z ∧
      t'.regs 16 = (qLevAux top (lamT2 tp j Z) (P j) K : ℚ) ∧
      t'.regs 17 = qr top (qLevAux top (lamT2 tp j Z) (P j) K) ∧
      t'.regs 18 = qS2 m R W (qr top (qLevAux top (lamT2 tp j Z) (P j) K)) ∧
      1 ≤ qLevAux top (lamT2 tp j Z) (P j) K ∧ qLevAux top (lamT2 tp j Z) (P j) K ≤ K ∧
      ratSize (lamT2 tp j Z) ≤ 4 * B + 5 ∧
      ratSize (qr top (qLevAux top (lamT2 tp j Z) (P j) K)) ≤ 2 * B + 3 ∧
      ratSize (qS2 m R W (qr top (qLevAux top (lamT2 tp j Z) (P j) K))) ≤ 2 * (B * B) + 3 ∧
      Fk jcKeep s t' ∧
      t'.cost ≤ s.cost + (B + 3) ^ 2 * (7000 * (10 * B + 22) ^ 6) := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  obtain ⟨X, hX⟩ : ∃ X, X = (10 * B + 22) ^ 6 := ⟨_, rfl⟩
  have hXlin : 22 * 22 * (10 * B + 22) ≤ X := by
    have h1 : 22 * 22 ≤ (10 * B + 22) ^ 2 := by
      have := Nat.pow_le_pow_left (show 22 ≤ 10 * B + 22 by omega) 2; simpa [sq] using this
    have h2 : (10 * B + 22) ^ 3 = (10 * B + 22) ^ 2 * (10 * B + 22) := by ring
    have h3 : 22 * 22 * (10 * B + 22) ≤ (10 * B + 22) ^ 2 * (10 * B + 22) :=
      Nat.mul_le_mul_right _ h1
    have h4 : (10 * B + 22) ^ 3 ≤ (10 * B + 22) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  obtain ⟨W0, hW0⟩ : ∃ W0, W0 = 9 * B + 11 := ⟨_, rfl⟩
  -- lam size
  have hlamB : ratSize (lamT2 tp j Z) ≤ 4 * B + 5 := by
    unfold lamT2
    cases tp
    swap
    · simp only [if_true, ratSize_zero']; omega
    simp only [Bool.false_eq_true, if_false]
    unfold lamOf
    split_ifs with hj0
    · rw [ratSize_zero']; omega
    · obtain ⟨h1, h2, _⟩ := hZ (Nat.pos_of_ne_zero hj0)
      have hpm0 : 0 < pmax P j := pmax_pos P j (Nat.pos_of_ne_zero hj0) (hPpos 0 (Nat.pos_of_ne_zero hj0))
      have hpmB : ratSize (pmax P j) ≤ B + 2 :=
        pmax_size P j B (fun l hl => hPB l hl.le) j le_rfl
      have := qz0_abs m j B R P hpm0 hpmB (htop ▸ htop0) (htop ▸ htopB)
      rw [ratSize_two_zpow]; omega
  set lam := lamT2 tp j Z with hlam
  set lev := qLevAux top lam (P j) K with hlev
  have hlev1 : 1 ≤ lev := qLevAux_pos _ _ _ _
  have hlevK : lev ≤ K := by have := qLevAux_le top lam (P j) K; omega
  have hthrB : ratSize (qr top lev) ≤ 2 * B + 3 := qr_size top B lev (by omega) htopB
  -- step a: r50 := P j
  have wl : (Ex.ld (addrE 8 1 11)).wf TB := by simp (maxDischargeDepth := 8) [addrE, hTB]
  set t1 := setS inp ω 50 (.ld (addrE 8 1 11)) s with ht1
  have f1 : Fk (· ≠ 50) s t1 := Fk_set _ inp ω 50 (by norm_num) (by simp) _ wl s
  obtain ⟨lev1, lsz1⟩ := ld_addr s 8 1 11 j (P j) W0 hj (by norm_num) (by omega) (hP j le_rfl)
    (by have := hPB j le_rfl; omega)
  have v50 : t1.regs 50 = P j := by
    rw [ht1, setS_regs_self _ _ _ _ _ wl (hTB 50 (by norm_num)), lev1]
  have c1 : t1.cost ≤ s.cost + 8 * (2 * W0 + 6) := by
    have := setS_cost_le inp ω 50 _ s wl (hTB 50 (by norm_num)) W0 lsz1
    rw [← ht1] at this
    simpa [Ex.nodes, addrE] using this
  have hh1 : t1.halted = false := by rw [f1.2.2.2.2.2, hh]
  -- step b: the guess
  have w11 : (Ex.r 11).wf TB := by simp (maxDischargeDepth := 8) [hTB]
  have w0 : (Ex.c 0).wf TB := trivial
  have hX0 : 1 * (2 * W0 + 6) + W0 + 1 + 1 * (2 * W0 + 6) ≤ (B + 3) ^ 2 * (6000 * X) := by
    have : 1 ≤ (B + 3) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h4 : 1 * (2 * W0 + 6) + W0 + 1 + 1 * (2 * W0 + 6) ≤ 6000 * X := by omega
    nlinarith
  obtain ⟨t2, ex2, v15, f2, c2⟩ : ∃ t2, Exec inp ω (lamPart a d tp) t1 t2 ∧
      t2.regs 15 = lam ∧ Fk searchKeep t1 t2 ∧
      t2.cost ≤ t1.cost + 1 * (2 * W0 + 6) + W0 + 1 + (B + 3) ^ 2 * (6000 * X) + 6 := by
    cases tp
    swap
    · refine ⟨setS inp ω 15 (.c 0) t1, exec_set 15 _ t1 w0 (hTB 15 (by norm_num)), ?_, ?_, ?_⟩
      · rw [setS_regs_self _ _ _ _ _ w0 (hTB 15 (by norm_num)), ev_c, hlam, lamT2, if_pos rfl]
      · exact Fk_set _ inp ω 15 (by norm_num) (by simp [searchKeep]) _ w0 t1
      · have hcs := setS_cost_le inp ω 15 _ t1 w0 (hTB 15 (by norm_num)) W0
          (by simp [ratSize_zero']; omega)
        simp only [Ex.nodes] at hcs
        omega
    set c0 := condS inp ω (.r 11) t1 with hc0
    have fc : Fk (· ≠ 50) s c0 := f1.trans (Fk_cond _ inp ω _ w11 t1)
    have ek : ∀ x < 1000, x ≠ 50 → c0.regs x = s.regs x := fun x hx h => fc.1 x hx h
    have cc : c0.cost ≤ t1.cost + 1 * (2 * W0 + 6) + W0 + 1 := by
      have hs : ratSize (t1.regs 11) ≤ W0 := by
        rw [f1.1 11 (by norm_num) (by norm_num), hj]; have := ratSize_nat_small j; omega
      exact condS_cost_le inp ω _ t1 w11 W0 (by simpa using hs) (by simpa using hs)
    have hh0 : c0.halted = false := by rw [fc.2.2.2.2.2, hh]
    by_cases hj0 : j = 0
    · have hle : (Ex.r 11).ev t1 ≤ 0 := by
        simp only [ev_r]; rw [f1.1 11 (by norm_num) (by norm_num), hj, hj0]; simp
      refine ⟨setS inp ω 15 (.c 0) c0, exec_if_le _ w11 _ _ t1 _ hle
        (exec_set 15 _ c0 w0 (hTB 15 (by norm_num))), ?_, ?_, ?_⟩
      · rw [setS_regs_self _ _ _ _ _ w0 (hTB 15 (by norm_num)), ev_c, hlam, lamT2, lamOf,
          if_pos hj0]; simp
      · exact (Fk_cond _ inp ω _ w11 t1).trans
          (Fk_set _ inp ω 15 (by norm_num) (by simp [searchKeep]) _ w0 c0)
      · have hcs := setS_cost_le inp ω 15 _ c0 w0 (hTB 15 (by norm_num)) W0
          (by simp [ratSize_zero']; omega)
        simp only [Ex.nodes] at hcs
        omega
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      have hgt : 0 < (Ex.r 11).ev t1 := by
        simp only [ev_r]; rw [f1.1 11 (by norm_num) (by norm_num), hj]; exact_mod_cast hjpos
      obtain ⟨hZ1, hZ2, hZ3⟩ := hZ hjpos
      obtain ⟨t', ex', v', f', c'⟩ := search2_spec inp ω a d m j K B top P R W Z c0
        (by rw [ek 10 (by norm_num) (by norm_num), hm]) (by rw [ek 11 (by norm_num) (by norm_num), hj])
        (by rw [ek 13 (by norm_num) (by norm_num), htopr]) (by rw [ek 14 (by norm_num) (by norm_num), hKr])
        hK htop hK1 haB hdB hKB hmB hjB hjpos (fun l hl => by rw [fc.2.1]; exact hP l hl.le)
        (fun l hl => hPB l hl.le) hPpos (fun i hi => by rw [fc.2.1]; exact hW i hi) hWB
        (fun i hi => by rw [fc.2.1]; exact hR i hi) hRB htopB
        htop0 hZ1 hZ2 hZ3 hh0
      refine ⟨jmp t', exec_if_gt _ w11 _ _ t1 t' hgt ex', ?_, ?_, ?_⟩
      · rw [jmp_regs _ _ (by norm_num), v', hlam, lamT2, lamOf, if_neg hj0]; simp
      · exact ((Fk_cond _ inp ω _ w11 t1).trans f').trans (Fk_jmp _ t')
      · rw [jmp_cost']; rw [← hX] at c'; omega
  -- step c: level
  have hh2 : t2.halted = false := by rw [f2.2.2.2.2.2, hh1]
  obtain ⟨t3, ex3, v16, v17, f3, c3⟩ := levLoop_spec inp ω K B top lam (P j) t2
    (by rw [f2.1 13 (by norm_num) (by simp [searchKeep]), f1.1 13 (by norm_num) (by norm_num), htopr])
    (by rw [f2.1 14 (by norm_num) (by simp [searchKeep]), f1.1 14 (by norm_num) (by norm_num), hKr]) v15
    (by rw [f2.1 50 (by norm_num) (by simp [searchKeep]), v50])
    hKB htopB hlamB (hPB j le_rfl) hh2
  rw [← hlev] at v16 v17
  -- step d: group speed
  have hh3 : t3.halted = false := by rw [f3.2.2.2.2.2, hh2]
  obtain ⟨t4, ex4, v18, fr4, m4, p4, o4, c4', hl4, cost4⟩ := sLoop2_spec inp ω 17 18 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m (2 * B + 3) R W t3
    (by rw [f3.1 10 (by norm_num) (by simp [levKeep]), f2.1 10 (by norm_num) (by simp [searchKeep]),
      f1.1 10 (by norm_num) (by norm_num), hm]) (by omega)
    (fun i hi => by rw [f3.2.1, f2.2.1, f1.2.1]; exact hW i hi)
    (fun i hi => (hWB i hi).trans (by omega))
    (fun i hi => by rw [f3.2.1, f2.2.1, f1.2.1]; exact hR i hi)
    (fun i hi => (hRB i hi).trans (by omega)) (by rw [v17]; exact hthrB) hh3
  have f4 : Fk (fun x => x ≠ 20 ∧ x ≠ 18) t3 t4 :=
    Fk_of_scan _ 18 (by simp) (by simp) t3 t4 fr4 m4 p4 o4 c4' hl4 hh3
  rw [v17] at v18
  refine ⟨t4, .seq (exec_set 50 _ s wl (hTB 50 (by norm_num))) (.seq ex2 (.seq ex3 ex4)),
    ?_, ?_, ?_, v18, hlev1, hlevK, hlamB, hthrB, ?_, ?_, ?_⟩
  · rw [f4.1 15 (by norm_num) (by simp), f3.1 15 (by norm_num) (by simp [levKeep]), v15]
  · rw [f4.1 16 (by norm_num) (by simp), v16]
  · rw [f4.1 17 (by norm_num) (by simp), v17]
  · have := qS2_size m R W B hWB (qr top lev)
    have : m * B ≤ B * B := Nat.mul_le_mul_right _ hmB
    omega
  · exact (((Fk.mono (fun x hx => by unfold jcKeep at hx; omega) f1).trans
      (Fk.mono (fun x hx => by unfold jcKeep at hx; unfold searchKeep; omega) f2)).trans
      (Fk.mono (fun x hx => by unfold jcKeep at hx; unfold levKeep; omega) f3)).trans
      (Fk.mono (fun x hx => by unfold jcKeep at hx; omega) f4)
  · have hsmall : 8 * (2 * W0 + 6) + (1 * (2 * W0 + 6) + W0 + 1) + 6 ≤ X := by omega
    have := jobCore2_cost_aux B X (t1.cost - s.cost) (t2.cost - t1.cost) (t3.cost - t2.cost)
      (t4.cost - t3.cost) hX (by omega) (by omega) (by omega) (by omega)
    rw [← hX]
    omega

end RamKit

end

-- ===== Solutions.Work.SelMath =====
section
/-!
# Selection by prefix sums

With natural weights `w`, prefix sums `C k = ∑_{i<k} w i` and `sel V = #{i < m | C (i+1) ≤ V}`,
exactly `w i` values `V < C m` select `i`.
-/

namespace SelMath

open Finset

def C (w : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ range k, w i

def sel (w : ℕ → ℕ) (m V : ℕ) : ℕ := ((range m).filter (fun i => C w (i + 1) ≤ V)).card

end SelMath

end

-- ===== Solutions.Work.ArrMath =====
section
/-!
# Integer weights of the sampler

Rounded speeds are powers of two, so with `thr = qr top lev` every weight `sb i / thr` of a machine
with `thr ≤ sb i` is a natural number; the selection probabilities `w i / N` are the fractions
`qFrac`.
-/

open OnlineSelfishLB Finset RamKit

namespace CMProof

section
variable (m : ℕ) (sb : ℕ → ℚ) (hsb : ∀ i < m, ∃ a : ℤ, sb i = 2 ^ a) (lev : ℕ) (hlev : 1 ≤ lev)
include hsb

end

end CMProof

end

-- ===== Solutions.Work.LqRef2 =====
section
/-!
# Rational reference of `lqMech`: the search window, the weight threshold `W*`, the fee
-/

open OnlineSelfishLB Finset CMProof RamKit

namespace LqProof

variable {m : ℕ}

/-! ## The search window -/

theorem gam_pos' (a d : ℕ) (hd : 1 ≤ d) (had : d ≤ a) : (0 : ℝ) < (a : ℝ) / d := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : (d : ℝ) ≤ a := by exact_mod_cast had
  apply div_pos <;> linarith

theorem qOKL_iff (hm : 0 < m) (a d : ℕ) (hd : 1 ≤ d) (had : d ≤ a) (β : Fin m → ℝ)
    (R W P : ℕ → ℚ) (hR : RoundOf m β R) (hW : WOf m ((a : ℝ) / d) β W) (hW0 : ∀ i < m, 0 ≤ W i)
    (j : ℕ) (hj : 0 < j) (hP : ∀ l < j, 0 < P l) (z : ℤ) :
    qOKL a d m R W P j ((2 : ℚ) ^ z) ↔ qZL a d m R W P j ≤ z := by
  rw [← lqOK_ref hm a d hd β R W P hR hW hW0 j _ (by positivity),
    ← lqZ_ref hm a d hd β R W P hR hW hW0 j]
  push_cast
  exact lqOK_iff_le hm (gam_pos' a d hd had) β _ j hj (fun l hl => by exact_mod_cast hP l hl) z

theorem qOKL_iff_qOK2L (m : ℕ) (a d : ℕ) (R W P : ℕ → ℚ) (j : ℕ) (hj : 0 < j) (hP0 : 0 < P 0)
    (htop : 0 < pmax R m) (z : ℤ) (hz : qz0 m R P j ≤ z) :
    qOKL a d m R W P j ((2 : ℚ) ^ z) ↔ qOK2L a d m R W P j ((2 : ℚ) ^ z) := by
  unfold qOKL qOK2L
  rw [cond1_iff m R P j hj hP0 htop z]
  tauto

theorem qOKL_large (m : ℕ) (a d : ℕ) (ha : 1 ≤ a) (R W P : ℕ → ℚ) (j : ℕ) (hj : 0 < j)
    (hP0 : 0 < P 0) (htop : 0 < pmax R m) (hW : ∀ i < m, 0 ≤ W i) :
    qOKL a d m R W P j ((2 : ℚ) ^ (qz0 m R P j + (numGroups m - 1 : ℕ))) := by
  set z0 := qz0 m R P j
  have h1 := (cond1_iff m R P j hj hP0 htop z0).mpr le_rfl
  rw [qr_one] at h1
  refine ⟨?_, ?_⟩
  · rw [cond1_iff m R P j hj hP0 htop]; omega
  · intro k hk hkK
    have hz : qBig P j (qr (pmax R m) (k + 1) * (2 : ℚ) ^ (z0 + (numGroups m - 1 : ℕ))) = 0 := by
      unfold qBig
      apply Finset.sum_eq_zero
      intro l hl
      rw [if_neg]
      push_neg
      refine le_trans (h1 l (Finset.mem_range.mp hl)) ?_
      · unfold qr
        rw [zpow_add₀ (by norm_num), zpow_natCast]
        have e : (2 : ℚ) ^ (numGroups m - 1) = 2 ^ (k + 1 - 1) * 2 ^ (numGroups m - 1 - k) := by
          rw [← pow_add]; congr 1; omega
        rw [e]
        have : (1 : ℚ) ≤ 2 ^ (numGroups m - 1 - k) := one_le_pow₀ (by norm_num)
        have h2 : (0 : ℚ) < 2 ^ (k + 1 - 1) := by positivity
        rw [div_mul_eq_mul_div, le_div_iff₀ h2]
        have h3 : 0 < pmax R m * (2 : ℚ) ^ z0 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this (le_of_lt (mul_pos h3 h2))]
    rw [hz, zero_pow (by omega)]
    exact mul_nonneg (by positivity) (pow_nonneg (qS2_nonneg m R W hW _) _)

/-- The search hypotheses of `jobCore2`. -/
theorem hZL (hm : 0 < m) (a d : ℕ) (hd : 1 ≤ d) (had : d ≤ a) (β : Fin m → ℝ)
    (R W P : ℕ → ℚ) (hR : RoundOf m β R) (hW : WOf m ((a : ℝ) / d) β W) (hW0 : ∀ i < m, 0 ≤ W i)
    (j : ℕ) (hP : ∀ l < j, 0 < P l) (htop : 0 < pmax R m) :
    0 < j → qz0 m R P j ≤ qZL a d m R W P j ∧
      qZL a d m R W P j ≤ qz0 m R P j + (numGroups m - 1 : ℕ) ∧
      ∀ z, qz0 m R P j ≤ z → (qOK2L a d m R W P j ((2 : ℚ) ^ z) ↔ qZL a d m R W P j ≤ z) := by
  intro hj
  have hP0 := hP 0 hj
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · have := (qOKL_iff hm a d hd had β R W P hR hW hW0 j hj hP _).mpr le_rfl
    exact (cond1_iff m R P j hj hP0 htop _).mp this.1
  · exact (qOKL_iff hm a d hd had β R W P hR hW hW0 j hj hP _).mp
      (qOKL_large m a d (by omega) R W P j hj hP0 htop hW0)
  · exact (qOKL_iff_qOK2L m a d R W P j hj hP0 htop z hz).symm.trans
      (qOKL_iff hm a d hd had β R W P hR hW hW0 j hj hP z)

theorem qLamT_eq (a d m : ℕ) (top : Bool) (R W P : ℕ → ℚ) (j : ℕ) :
    qLamT a d m top R W P j = lamT2 top j (qZL a d m R W P j) := by
  unfold qLamT lamT2 qLamL lamOf
  rfl

/-! ## The weight threshold `W*` -/

/-! ## Integer weights for a general power-of-two threshold -/

section
variable (m : ℕ) (sb : ℕ → ℚ) (hsb : ∀ i < m, ∃ a : ℤ, sb i = 2 ^ a) (thr : ℚ)
  (hthr : ∃ e : ℤ, thr = 2 ^ e) (i0 : ℕ) (hi0 : i0 < m) (ht0 : thr ≤ sb i0)
include hsb hthr

end

/-! ## The fee in rational form -/

end LqProof

end

-- ===== Solutions.Work.CertPayL =====
section
/-!
# The machine payments of the `ℓq` mechanism in rational form
-/

open OnlineSelfishLB Finset CMProof

namespace LqProof

variable {m : ℕ}

/-- Expected load of machine `i` under rounded speeds `R` and weights `W`. -/
noncomputable def qLL (a d m : ℕ) (top : Bool) (R W P : ℕ → ℚ) (n i : ℕ) : ℚ :=
  ∑ j ∈ range n, P j * qFracL a d m top R W P j i

/-- Expected load of machine `i` when it reports speed `x` instead of `b i`. -/
noncomputable def qLU (a d m : ℕ) (top : Bool) (b : Fin m → ℚ) (P : ℕ → ℚ) (n i : ℕ) (x : ℚ) :
    ℚ :=
  qLL a d m top (sbUpd (RN d b) i (dRoundQ d x)) (sbUpd (WN a d b) i (wQ a d x)) P n i

/-- The machine payment of the `ℓq` mechanism in rational form. -/
noncomputable def qPayL (a d : ℕ) (top : Bool) (m n : ℕ) (b : Fin m → ℚ) (p : Fin n → ℚ)
    (i : ℕ) : ℚ :=
  (1 / extN b i) * qLL a d m top (RN d b) (WN a d b) (seqN p) n i -
    (if 1 ≤ 1 / extN b i then
      ∑ k ∈ range (Int.clog 2 (1 / extN b i)).toNat,
        qLU a d m top b (seqN p) n i ((2 : ℚ) ^ (-((k : ℤ) + 1))) *
          (min (1 / extN b i) ((2 : ℚ) ^ ((k : ℤ) + 1)) - (2 : ℚ) ^ (k : ℤ))
    else
      -∑ k ∈ range (1 - Int.clog 2 (1 / extN b i)).toNat,
        qLU a d m top b (seqN p) n i ((2 : ℚ) ^ (k : ℤ)) *
          ((2 : ℚ) ^ (-(k : ℤ)) - max (1 / extN b i) ((2 : ℚ) ^ (-(k : ℤ) - 1))))

end LqProof

end

-- ===== Solutions.Work.RamQL2 =====
section
/-!
# `qLLoop2`: the expected load `qLL a d m tp R W P n i` of machine `i` (register 110)

Inputs: `r10 = m`, `r100 = n`, `r101 = i`, `r14 = K = numGroups m`; sizes `P l` at `8l+1`,
weights `W k` at `8k+3`, rounded speeds `R k` at `8k+4`. Recomputes `top = pmax R m` into `r13`,
then for each job `j < n` runs `jobCore2` (with `r11 = j`) and adds
`P j · [thr ≤ R i] W i / S` to `r110`. Clobbers the same registers as `qLLoop`.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM CMProof OnlineSelfishLB LqProof

namespace RamKit

def qfE2 : Ex := .sub (.r 17) (.ld (addrE 8 4 101))
def qfF2 : Ex := .add (.r 110) (.mul (.ld (addrE 8 1 111)) (.div (.ld (addrE 8 3 101)) (.r 18)))

def qlBody2 (a d : ℕ) (tp : Bool) : St :=
  .seq (sSet 11 (.r 111)) (.seq (jobCore2 a d tp) (sIf qfE2 (sSet 110 qfF2) (.code [])))

def qLLoop2 (a d : ℕ) (tp : Bool) : St :=
  .seq (sSet 110 (.c 0)) (.seq (mxLoop 4 10 13) (sFor 111 100 (qlBody2 a d tp)))

theorem qL2_cost_aux (B n : ℕ) (hn : n ≤ B) (W Bd : ℕ) (hW : W = 12 * (B + 1) ^ 3 + 20)
    (hBd : Bd = (2 * W + 6) + (B + 3) ^ 2 * (7000 * (10 * B + 22) ^ 6) + 35 * (2 * W + 6) + W + 7) :
    (2 * W + 6) + 1000 * (B + 1) ^ 3 + (n * (Bd + 4 * Nat.size n + 26) + 3 * Nat.size n + 11) ≤
      10000000000 * (B + 3) ^ 9 := by
  have hs : Nat.size n ≤ n := size_le_self n
  obtain ⟨X, hX⟩ : ∃ X, X = B + 3 := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by omega
  obtain ⟨Jc, hJc⟩ : ∃ Jc, Jc = (B + 3) ^ 2 * (7000 * (10 * B + 22) ^ 6) := ⟨_, rfl⟩
  rw [← hJc] at hBd
  obtain ⟨Y3, hY3⟩ : ∃ Y, Y = X ^ 3 := ⟨_, rfl⟩
  obtain ⟨Y8, hY8⟩ : ∃ Y, Y = X ^ 8 := ⟨_, rfl⟩
  obtain ⟨Y9, hY9⟩ : ∃ Y, Y = X ^ 9 := ⟨_, rfl⟩
  have hB1 : (B + 1) ^ 3 ≤ Y3 := by rw [hY3]; exact Nat.pow_le_pow_left (by omega) 3
  have h22 : (10 * B + 22) ^ 6 ≤ 1000000 * X ^ 6 := by
    have : (10 * B + 22) ^ 6 ≤ (10 * X) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    have e : (10 * X) ^ 6 = 1000000 * X ^ 6 := by ring
    omega
  have hjc : Jc ≤ 7000000000 * Y8 := by
    rw [hJc, hY8, ← hX]
    calc X ^ 2 * (7000 * (10 * B + 22) ^ 6) ≤ X ^ 2 * (7000 * (1000000 * X ^ 6)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h22)
      _ = 7000000000 * X ^ 8 := by ring
  have h38 : Y3 ≤ Y8 := by rw [hY3, hY8]; exact Nat.pow_le_pow_right hX1 (by norm_num)
  have h89 : Y8 ≤ Y9 := by rw [hY8, hY9]; exact Nat.pow_le_pow_right hX1 (by norm_num)
  have hXX : X ≤ Y3 := by rw [hY3]; exact Nat.le_self_pow (by norm_num) X
  have hnX : n ≤ X := by omega
  have hBd' : Bd + 4 * Nat.size n + 26 ≤ 8000000000 * Y8 := by omega
  have e1 : n * (Bd + 4 * Nat.size n + 26) ≤ X * (8000000000 * Y8) := Nat.mul_le_mul hnX hBd'
  have e2 : X * (8000000000 * Y8) = 8000000000 * Y9 := by rw [hY8, hY9]; ring
  have hgoal : 10000000000 * (B + 3) ^ 9 = 10000000000 * Y9 := by rw [hY9, hX]
  rw [hgoal]
  omega

theorem qLL_size (a d m n B : ℕ) (tp : Bool) (R W P : ℕ → ℚ) (i : ℕ) (hmB : m ≤ B)
    (hnB : n ≤ B) (hPB : ∀ l < n, ratSize (P l) ≤ B) (hWB : ∀ k < m, ratSize (W k) ≤ B)
    (hi : i < m) (k : ℕ) (hk : k ≤ n) :
    ratSize (∑ j ∈ Finset.range k, P j * qFracL a d m tp R W P j i) ≤
      2 * (B * (2 * (B * B) + 2 * B + 3)) + 3 := by
  have hT : ∀ j < k, ratSize (P j * qFracL a d m tp R W P j i) ≤ 2 * (B * B) + 2 * B + 3 := by
    intro j hj
    refine (ratSize_mul_le _ _).trans ?_
    have h1 := hPB j (by omega)
    have h2 : ratSize (qFracL a d m tp R W P j i) ≤ B + (2 * (m * B) + 3) := by
      unfold qFracL
      exact (ratSize_ite_le _ _).trans ((ratSize_div_le _ _).trans
        (Nat.add_le_add (hWB i hi) (qS2_size m R W B hWB _)))
    have : m * B ≤ B * B := Nat.mul_le_mul_right _ hmB
    omega
  have := psum_size _ k _ hT
  have : k * (2 * (B * B) + 2 * B + 3) ≤ B * (2 * (B * B) + 2 * B + 3) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem qLLoop2_spec (inp : List Bool) (ω : ℕ → Bool) (a d : ℕ) (tp : Bool) (m n i K B : ℕ)
    (R W P : ℕ → ℚ) (s : State)
    (h10 : s.regs 10 = m) (hm1 : 1 ≤ m) (hmB : m ≤ B) (h100 : s.regs 100 = n) (hnB : n ≤ B)
    (h101 : s.regs 101 = i) (hi : i < m) (h14 : s.regs 14 = K) (hK : K = numGroups m)
    (hK1 : 1 ≤ K) (hKB : K ≤ B) (haB : a ≤ B) (hdB : d ≤ B)
    (hP : ∀ l < n, s.mem ((8 * l + 1 : ℕ) : ℤ) = P l) (hPpos : ∀ l < n, 0 < P l)
    (hPB : ∀ l < n, ratSize (P l) ≤ B)
    (hW : ∀ k < m, s.mem ((8 * k + 3 : ℕ) : ℤ) = W k) (hWB : ∀ k < m, ratSize (W k) ≤ B)
    (hR : ∀ k < m, s.mem ((8 * k + 4 : ℕ) : ℤ) = R k) (hRpos : ∀ k < m, 0 < R k)
    (hRB : ∀ k < m, ratSize (R k) ≤ B)
    (hZ : ∀ j < n, 0 < j → qz0 m R P j ≤ qZL a d m R W P j ∧
      qZL a d m R W P j ≤ qz0 m R P j + (K - 1 : ℕ) ∧
      ∀ z, qz0 m R P j ≤ z → (qOK2L a d m R W P j ((2 : ℚ) ^ z) ↔ qZL a d m R W P j ≤ z))
    (hh : s.halted = false) :
    ∃ s', Exec inp ω (qLLoop2 a d tp) s s' ∧ s'.regs 110 = qLL a d m tp R W P n i ∧
      ratSize (qLL a d m tp R W P n i) ≤ 2 * (B * (2 * (B * B) + 2 * B + 3)) + 3 ∧
      (∀ x < 1000, qlKeep x → s'.regs x = s.regs x) ∧ s'.mem = s.mem ∧ s'.inPos = s.inPos ∧
      s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 10000000000 * (B + 3) ^ 9 := by
  subst hK
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  obtain ⟨W0, hW0⟩ : ∃ W0, W0 = 12 * (B + 1) ^ 3 + 20 := ⟨_, rfl⟩
  have hB3 : B + 1 ≤ (B + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hBB : B * B ≤ (B + 1) ^ 3 := by
    have : B * B ≤ (B + 1) * (B + 1) := Nat.mul_le_mul (by omega) (by omega)
    have e : (B + 1) ^ 3 = (B + 1) * (B + 1) * (B + 1) := by ring
    have : (B + 1) * (B + 1) ≤ (B + 1) * (B + 1) * (B + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hBBB : B * (2 * (B * B) + 2 * B + 3) ≤ 5 * (B + 1) ^ 3 := by
    have e : (B + 1) ^ 3 = B * B * B + 3 * (B * B) + 3 * B + 1 := by ring
    have e2 : B * (2 * (B * B) + 2 * B + 3) = 2 * (B * B * B) + 2 * (B * B) + 3 * B := by ring
    omega
  have hqS : ∀ th, ratSize (qS2 m R W th) ≤ 2 * (B * B) + 3 := by
    intro th
    have := qS2_size m R W B hWB th
    have : m * B ≤ B * B := Nat.mul_le_mul_right _ hmB
    omega
  -- top
  have htop0 : 0 < pmax R m := by
    have h0 := le_pmax R m 0 (by omega)
    have := hRpos 0 (by omega)
    linarith
  have htopB : ratSize (pmax R m) ≤ B := by
    rcases pmax_mem R m with h | ⟨k, hk, he⟩
    · rw [h] at htop0; exact absurd htop0 (lt_irrefl 0)
    · rw [he]; exact hRB k hk
  -- initial set
  have w0 : (Ex.c 0).wf TB := trivial
  obtain ⟨_, v0, rk0, m0, p0, o0, c0, h0, cost0⟩ := setS_spec inp ω 110 (.c 0) s w0 (hTB 110 (by norm_num))
  have cost0' : (setS inp ω 110 (.c 0) s).cost ≤ s.cost + 1 * (2 * W0 + 6) :=
    setS_cost_le inp ω 110 (.c 0) s w0 (hTB 110 (by norm_num)) W0 (by simp [ratSize_zero']; omega)
  obtain ⟨s1, e1, r13, rk1, m1, p1, o1, co1, hh1, cost1⟩ :=
    mxLoop_spec inp ω 4 10 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) m B R (setS inp ω 110 (.c 0) s)
      (by rw [rk0 10 (hTB 10 (by norm_num)) (by norm_num), h10]) hmB
      (fun k hk => by rw [m0]; exact hR k hk) hRB (by rw [h0, hh])
  -- the loop
  let J : ℕ → State → Prop := fun k t =>
    t.regs 110 = ∑ j ∈ Finset.range k, P j * qFracL a d m tp R W P j i ∧ t.regs 13 = pmax R m ∧
    (∀ x < 1000, qlKeep x → t.regs x = s.regs x) ∧ t.mem = s.mem ∧ t.inPos = s.inPos ∧
    t.out = s.out ∧ t.coins = s.coins
  have hst : ∀ k, Stable 111 (J k) := by
    intro k a b ⟨j1, j2, j3, j4, j5, j6, j7⟩ hr hm' hp ho hc
    refine ⟨by rw [hr 110 (by norm_num) (by norm_num), j1], by rw [hr 13 (by norm_num) (by norm_num), j2],
      fun x hx hk => ?_, by rw [hm', j4], by rw [hp, j5], by rw [ho, j6], by rw [hc, j7]⟩
    have : x ≠ 111 := by
      intro h; subst h; exact absurd hk.2.2.2 (by norm_num)
    rw [hr x hx this, j3 x hx hk]
  have hJ0 : J 0 s1 := by
    refine ⟨?_, r13, fun x hx hk => ?_, by rw [m1, m0], by rw [p1, p0], by rw [o1, o0], by rw [co1, c0]⟩
    · rw [rk1 110 (by norm_num) (by norm_num) (by norm_num), v0]; simp
    · have h20 : x ≠ 20 := hk.2.2.1.2.2.2.2.1
      have h110 : x ≠ 110 := by intro h; subst h; exact absurd hk.2.2.2 (by norm_num)
      rw [rk1 x hx h20 hk.2.1, rk0 x (hTB x hx) h110]
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = (2 * W0 + 6) + (B + 3) ^ 2 * (7000 * (10 * B + 22) ^ 6) +
      35 * (2 * W0 + 6) + W0 + 7 := ⟨_, rfl⟩
  have hbody : ∀ k < n, ∀ t, J k t → t.halted = false → t.regs 111 = k → t.regs 100 = n →
      ∃ t', Exec inp ω (qlBody2 a d tp) t t' ∧ J (k + 1) t' ∧ t'.regs 111 = k ∧ t'.regs 100 = n ∧
        t'.cost ≤ t.cost + Bd := by
    intro k hk t ⟨j1, j2, j3, j4, j5, j6, j7⟩ hth h111 h100'
    have keep : ∀ x < 1000, qlKeep x → t.regs x = s.regs x := j3
    have t10 : t.regs 10 = m := by
      rw [keep 10 (by norm_num) (by simp [qlKeep, jcKeep]), h10]
    have t14 : t.regs 14 = (numGroups m : ℚ) := by
      rw [keep 14 (by norm_num) (by simp [qlKeep, jcKeep]), h14]
    have t101 : t.regs 101 = i := by
      rw [keep 101 (by norm_num) (by simp [qlKeep, jcKeep]), h101]
    have wr : (Ex.r 111).wf TB := by simp [Ex.wf, hTB]
    obtain ⟨_, v11, rk11, mm11, pp11, oo11, cc11, hh11, _⟩ :=
      setS_spec inp ω 11 (.r 111) t wr (hTB 11 (by norm_num))
    set t1 := setS inp ω 11 (.r 111) t with ht1
    have cost11 : t1.cost ≤ t.cost + 1 * (2 * W0 + 6) :=
      setS_cost_le inp ω 11 (.r 111) t wr (hTB 11 (by norm_num)) W0
        (by simp only [SzLe_r, h111]; have := ratSize_nat_small k; omega)
    have t1r : ∀ x < 1000, x ≠ 11 → t1.regs x = t.regs x := fun x hx a => rk11 x (hTB x hx) a
    obtain ⟨t2, e2, r15, r16, r17, r18, -, -, -, hthrB, hSB, fk2, cost2⟩ :=
      jobCore2_spec inp ω a d tp m k (numGroups m) B (pmax R m) P R W (qZL a d m R W P k) t1
        (by rw [t1r 10 (by norm_num) (by norm_num), t10])
        (by rw [v11, ev_r, h111])
        (by rw [t1r 13 (by norm_num) (by norm_num), j2])
        (by rw [t1r 14 (by norm_num) (by norm_num), t14]) rfl rfl hK1 haB hdB hKB hmB (by omega)
        (fun l hl => by rw [mm11, j4]; exact hP l (by omega)) (fun l hl => hPB l (by omega))
        (fun l hl => hPpos l (by omega))
        (fun k' hk' => by rw [mm11, j4]; exact hW k' hk') hWB
        (fun k' hk' => by rw [mm11, j4]; exact hR k' hk') hRB htopB htop0
        (fun hj => hZ k hk hj) (by rw [hh11, hth])
    have hlam : lamT2 tp k (qZL a d m R W P k) = qLamT a d m tp R W P k := (qLamT_eq _ _ _ _ _ _ _ _).symm
    rw [hlam] at r17 r18 hthrB hSB
    obtain ⟨fk, fm, fp, fo, fc, fh⟩ := fk2
    have t2r : ∀ x < 1000, x ≠ 11 → jcKeep x → t2.regs x = t.regs x := fun x hx a b => by
      rw [fk x hx b, t1r x hx a]
    have t2_101 : t2.regs 101 = i := by
      rw [t2r 101 (by norm_num) (by norm_num) (by simp [jcKeep]), t101]
    have t2_111 : t2.regs 111 = k := by
      rw [t2r 111 (by norm_num) (by norm_num) (by simp [jcKeep]), h111]
    have t2_110 : t2.regs 110 = ∑ j ∈ Finset.range k, P j * qFracL a d m tp R W P j i := by
      rw [t2r 110 (by norm_num) (by norm_num) (by simp [jcKeep]), j1]
    have t2mem : t2.mem = s.mem := by rw [fm, mm11, j4]
    set thr := qr (pmax R m) (qLevAux (pmax R m) (qLamT a d m tp R W P k) (P k) (numGroups m))
      with hthr
    -- reads
    obtain ⟨lR, lRz⟩ := ld_addr t2 8 4 101 i (R i) W0 t2_101 (by norm_num) (by omega)
      (by rw [t2mem]; exact hR i hi) (by have := hRB i hi; omega)
    obtain ⟨lsb, lsbz⟩ := ld_addr t2 8 3 101 i (W i) W0 t2_101 (by norm_num) (by omega)
      (by rw [t2mem]; exact hW i hi) (by have := hWB i hi; omega)
    obtain ⟨lP, lPz⟩ := ld_addr t2 8 1 111 k (P k) W0 t2_111 (by norm_num) (by omega)
      (by rw [t2mem]; exact hP k hk) (by have := hPB k hk; omega)
    have hsum := qLL_size a d m n B tp R W P i hmB hnB hPB hWB hi k hk.le
    have hsbi := hWB i hi
    have hRi := hRB i hi
    have hPk := hPB k hk
    have hS := hqS thr
    have hdiv : ratSize (W i / qS2 m R W thr) ≤ B + (2 * (B * B) + 3) :=
      (ratSize_div_le _ _).trans (by omega)
    have hmul : ratSize (P k * (W i / qS2 m R W thr)) ≤ B + (B + (2 * (B * B) + 3)) :=
      (ratSize_mul_le _ _).trans (by omega)
    have wE : qfE2.wf TB := by simp (maxDischargeDepth := 8) [qfE2, addrE, Ex.wf, hTB]
    have wF : qfF2.wf TB := by simp (maxDischargeDepth := 8) [qfF2, addrE, Ex.wf, hTB]
    have evE : qfE2.ev t2 = thr - R i := by rw [qfE2, ev_sub, ev_r, r17, lR]
    have evF : qfF2.ev t2 = (∑ j ∈ Finset.range k, P j * qFracL a d m tp R W P j i) +
        P k * (W i / qS2 m R W thr) := by
      rw [qfF2, ev_add, ev_mul, ev_div, ev_r, ev_r, t2_110, lP, lsb, r18]
    obtain ⟨t3, e3, v3, f3, m3, p3, o3, co3, hh3, cost3⟩ := ifSet_spec inp ω qfE2 qfF2 110 wE wF
      (by norm_num) t2 (by rw [fh, hh11, hth]) W0
      (by rw [qfE2, SzLe_sub]
          exact ⟨by rw [SzLe_r, r17]; omega, lRz, by rw [ev_r, r17]; omega, by rw [lR]; omega⟩)
      (by rw [evE]; have := ratSize_sub_le thr (R i); omega)
      (by rw [qfF2, SzLe_add, SzLe_mul, SzLe_div]
          refine ⟨by rw [SzLe_r, t2_110]; omega,
            ⟨lPz, ⟨lsbz, by rw [SzLe_r, r18]; omega, by rw [lsb]; omega, by rw [ev_r, r18]; omega⟩,
              by rw [lP]; omega, by rw [ev_div, lsb, ev_r, r18]; omega⟩,
            by rw [ev_r, t2_110]; omega, ?_⟩
          rw [ev_mul, ev_div, lP, lsb, ev_r, r18]; omega)
    refine ⟨t3, Exec.seq (exec_set 11 _ t wr (hTB 11 (by norm_num))) (Exec.seq e2 e3),
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [v3, evE, evF, Finset.sum_range_succ]
      have hq : qFracL a d m tp R W P k i = if thr ≤ R i then W i / qS2 m R W thr else 0 := rfl
      rw [hq]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (by linarith : thr ≤ R i) h2
      · exact absurd (by linarith : thr - R i ≤ 0) h1
      · rw [t2_110, mul_zero, add_zero]
    · rw [f3 13 (by norm_num) (by norm_num), t2r 13 (by norm_num) (by norm_num) (by simp [jcKeep]), j2]
    · intro x hx hk'
      have h110 : x ≠ 110 := by intro h; subst h; exact absurd hk'.2.2.2 (by norm_num)
      rw [f3 x hx h110, t2r x hx hk'.1 hk'.2.2.1, keep x hx hk']
    · rw [m3, t2mem]
    · rw [p3, fp, pp11, j5]
    · rw [o3, fo, oo11, j6]
    · rw [co3, fc, cc11, j7]
    · rw [f3 111 (by norm_num) (by norm_num), t2_111]
    · rw [f3 100 (by norm_num) (by norm_num), t2r 100 (by norm_num) (by norm_num) (by simp [jcKeep]),
        h100']
    · have n3 : qfE2.nodes + qfF2.nodes = 35 := by decide
      rw [n3] at cost3
      rw [hBd]; omega
  obtain ⟨s', ex, ⟨j1, j2, j3, j4, j5, j6, j7⟩, -, -, hc⟩ :=
    for_spec (inp := inp) (ω := ω) 111 100 (by norm_num) (by norm_num) (by norm_num) n
      (qlBody2 a d tp) J Bd hst hbody s1 hJ0 hh1
      (by rw [rk1 100 (by norm_num) (by norm_num) (by norm_num),
            rk0 100 (hTB 100 (by norm_num)) (by norm_num), h100])
  have hh' : s'.halted = false := by rw [ex.halted, hh1]
  refine ⟨s', .seq (exec_set 110 _ s w0 (hTB 110 (by norm_num))) (.seq e1 ex), by rw [j1]; rfl,
    qLL_size a d m n B tp R W P i hmB hnB hPB hWB hi n le_rfl, j3, j4, j5, j6, j7, hh', ?_⟩
  have := qL2_cost_aux B n hnB W0 Bd hW0 hBd
  omega

end RamKit

end

-- ===== Solutions.Work.PayMath =====
section
/-!
# Arithmetic facts for the payment program
-/

open OnlineSelfishLB CMProof

namespace PayMath

theorem count_clog (v : ℚ) (hv : 0 < v) (k : ℕ) (h1 : v ≤ 2 ^ k)
    (h2 : ∀ k' < k, (2 : ℚ) ^ k' < v) : k = (Int.clog 2 v).toNat := by
  have hc : Int.clog 2 v ≤ k := by
    have := (Int.le_zpow_iff_clog_le (R := ℚ) (b := 2) (by norm_num) hv (x := (k : ℤ))).mp
      (by push_cast; exact_mod_cast h1)
    exact this
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · subst h0; omega
  · have h3 := h2 (k - 1) (by omega)
    have h4 : ¬ Int.clog 2 v ≤ ((k - 1 : ℕ) : ℤ) := by
      intro hle
      have := (Int.le_zpow_iff_clog_le (R := ℚ) (b := 2) (by norm_num) hv
        (x := ((k - 1 : ℕ) : ℤ))).mpr hle
      push_cast at this
      rw [zpow_natCast] at this
      linarith
    omega

theorem count_log (b : ℚ) (hb : 0 < b) (k : ℕ) (h1 : b < 2 ^ k)
    (h2 : ∀ k' < k, (2 : ℚ) ^ k' ≤ b) : k = (1 - Int.clog 2 (1 / b)).toNat := by
  rw [one_div, Int.clog_inv, sub_neg_eq_add]
  have hc : Int.log 2 b < k := by
    have := (Int.lt_zpow_iff_log_lt (R := ℚ) (b := 2) (by norm_num) hb (x := (k : ℤ))).mp
      (by rw [zpow_natCast]; exact h1)
    exact this
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · subst h0; omega
  · have h3 := h2 (k - 1) (by omega)
    have h4 : ((k - 1 : ℕ) : ℤ) ≤ Int.log 2 b :=
      (Int.zpow_le_iff_le_log (R := ℚ) (b := 2) (by norm_num) hb).mp (by rw [zpow_natCast]; exact h3)
    omega

/-- The floor test of the second counting loop. -/
theorem floor_test (b : ℚ) (k : ℕ) :
    (0 < ((⌊b⌋ : ℚ) + 1) - (2 : ℚ) ^ k) ↔ (2 : ℚ) ^ k ≤ b := by
  constructor
  · intro h
    have h1 : ((2 ^ k : ℕ) : ℤ) < ⌊b⌋ + 1 := by
      have : ((2 ^ k : ℕ) : ℚ) < (⌊b⌋ : ℚ) + 1 := by push_cast; linarith
      exact_mod_cast this
    have h2 : ((2 ^ k : ℕ) : ℤ) ≤ ⌊b⌋ := by omega
    have h3 := (Int.le_floor.mp h2)
    push_cast at h3; exact h3
  · intro h
    have h2 : ((2 ^ k : ℕ) : ℤ) ≤ ⌊b⌋ := Int.le_floor.mpr (by push_cast; exact h)
    have : ((2 ^ k : ℕ) : ℚ) ≤ (⌊b⌋ : ℚ) := by exact_mod_cast h2
    push_cast at this; linarith

theorem zpow_neg_succ (k : ℕ) : (2 : ℚ) ^ (-((k : ℤ) + 1)) = 1 / (2 * 2 ^ k) := by
  rw [zpow_neg, one_div, zpow_add_one₀ (by norm_num), zpow_natCast, mul_comm]

theorem zpow_succ' (k : ℕ) : (2 : ℚ) ^ ((k : ℤ) + 1) = 2 * 2 ^ k := by
  rw [zpow_add_one₀ (by norm_num), zpow_natCast]; ring

theorem zpow_neg' (k : ℕ) : (2 : ℚ) ^ (-(k : ℤ)) = 1 / 2 ^ k := by
  rw [zpow_neg, zpow_natCast, one_div]

theorem zpow_neg_sub (k : ℕ) : (2 : ℚ) ^ (-(k : ℤ) - 1) = 1 / (2 * 2 ^ k) := by
  rw [show -(k : ℤ) - 1 = -((k : ℤ) + 1) by ring, zpow_neg_succ]

theorem lt_two_pow_ratSize (q : ℚ) (hq : 0 < q) : q < 2 ^ BlottoFPTAS.Main.ratSize q := by
  have h1 := RamKit.lt_log_succ q hq
  have h2 := RamKit.log_natAbs_le q hq
  have h3 : (2 : ℚ) ^ (Int.log 2 q + 1) ≤ (2 : ℚ) ^ ((BlottoFPTAS.Main.ratSize q : ℕ) : ℤ) :=
    (RamKit.zpow_two_le_iff _ _).mpr (by omega)
  rw [zpow_natCast] at h3
  linarith

theorem floor_succ_le (q : ℚ) (hq : 0 < q) :
    (⌊q⌋ : ℚ) + 1 ≤ 2 ^ (BlottoFPTAS.Main.ratSize q + 1) := by
  have h1 := lt_two_pow_ratSize q hq
  have h2 : (⌊q⌋ : ℚ) ≤ q := Int.floor_le q
  have h3 : (1 : ℚ) ≤ 2 ^ BlottoFPTAS.Main.ratSize q := one_le_pow₀ (by norm_num)
  rw [pow_succ]; linarith

end PayMath

end

-- ===== Solutions.Work.RamD =====
section
/-!
# Bit length for the sampler: `r32 := D` with `N < 2^D ≤ 2N`, where `N = r31`. Scratch `63`.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

def dCond : Ex := .sub (.add (.r 31) (.c 1)) (.r 63)
def dBody : St := .seq (sSet 63 (.add (.r 63) (.r 63))) (sSet 32 (.add (.r 32) (.c 1)))
def dLoop : St := .seq (sSet 32 (.c 1)) (.seq (sSet 63 (.c 2)) (sWhile dCond dBody))

end RamKit

end

-- ===== Solutions.Work.RamCnt =====
section
/-!
# A counting loop: `r122 := k`, `r123 := 2^k` for the least `k` with `v ≤ 2^k`
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

theorem Ex.SzLe_mono (e : Ex) (s : State) {W W' : ℕ} (h : e.SzLe s W) (hW : W ≤ W') :
    e.SzLe s W' := by
  induction e with
  | r k => simp only [Ex.SzLe] at h ⊢; omega
  | c q => simp only [Ex.SzLe] at h ⊢; omega
  | add a b iha ihb => simp only [Ex.SzLe] at h ⊢; exact ⟨iha h.1, ihb h.2.1, by omega, by omega⟩
  | sub a b iha ihb => simp only [Ex.SzLe] at h ⊢; exact ⟨iha h.1, ihb h.2.1, by omega, by omega⟩
  | mul a b iha ihb => simp only [Ex.SzLe] at h ⊢; exact ⟨iha h.1, ihb h.2.1, by omega, by omega⟩
  | div a b iha ihb => simp only [Ex.SzLe] at h ⊢; exact ⟨iha h.1, ihb h.2.1, by omega, by omega⟩
  | fl a iha => simp only [Ex.SzLe] at h ⊢; exact ⟨iha h.1, by omega⟩
  | gcd a b iha ihb => simp only [Ex.SzLe] at h ⊢; exact ⟨iha h.1, ihb h.2.1, by omega, by omega⟩
  | ld a iha => simp only [Ex.SzLe] at h ⊢; exact ⟨iha h.1, by omega, by omega⟩

def cBody : St := .seq (sSet 123 (.add (.r 123) (.r 123))) (sSet 122 (.add (.r 122) (.c 1)))
def cntLoop (v : Ex) : St :=
  .seq (sSet 122 (.c 0)) (.seq (sSet 123 (.c 1)) (sWhile (.sub v (.r 123)) cBody))

theorem cnt_nat_le (k : ℕ) : ratSize (k : ℚ) ≤ k + 2 := by
  rw [ratSize_nat]; have : Nat.size k ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self; omega

theorem cntLoop_spec (inp : List Bool) (ω : ℕ → Bool) (v : Ex) (hv : v.wf TB) (V : ℚ) (n0 W : ℕ)
    (s : State)
    (hV : ∀ t : State, (∀ x < 1000, x ≠ 122 → x ≠ 123 → t.regs x = s.regs x) → t.mem = s.mem →
      v.ev t = V ∧ v.SzLe t W)
    (hVW : ratSize V ≤ W) (hVn : V ≤ 2 ^ n0) (hnW : n0 + 4 ≤ W) (hh : s.halted = false) :
    ∃ (s' : State) (k : ℕ), Exec inp ω (cntLoop v) s s' ∧ s'.regs 122 = k ∧
      s'.regs 123 = (2 : ℚ) ^ k ∧ V ≤ 2 ^ k ∧ (∀ k' < k, (2 : ℚ) ^ k' < V) ∧ k ≤ n0 ∧
      (∀ x < 1000, x ≠ 122 → x ≠ 123 → s'.regs x = s.regs x) ∧ s'.mem = s.mem ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + (n0 + 3) * ((v.nodes + 12) * (2 * (4 * W) + 6) + 4 * W + 20) := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  obtain ⟨W4, hW4⟩ : ∃ W4, W4 = 4 * W := ⟨_, rfl⟩
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = (v.nodes + 12) * (2 * W4 + 6) + W4 + 20 := ⟨_, rfl⟩
  have wc : (Ex.sub v (.r 123)).wf TB := by
    simp only [Ex.wf] at hv ⊢; exact ⟨hv, hTB 123 (by norm_num)⟩
  have wa : (Ex.add (.r 123) (.r 123)).wf TB := by simp (maxDischargeDepth := 8) [Ex.wf, hTB]
  have wb : (Ex.add (.r 122) (.c 1)).wf TB := by simp (maxDischargeDepth := 8) [Ex.wf, hTB]
  have hpw : ∀ k ≤ n0 + 1, ratSize ((2 : ℚ) ^ k) ≤ W := fun k hk => by rw [ratSize_two_pow]; omega
  have hkW : ∀ k ≤ n0 + 1, ratSize (k : ℚ) ≤ W := fun k hk => by have := cnt_nat_le k; omega
  set s1 := setS inp ω 122 (.c 0) s with hs1
  set s2 := setS inp ω 123 (.c 1) s1 with hs2
  obtain ⟨_, v1, r1, m1, p1, o1, c1, h1, cost1⟩ := setS_spec inp ω 122 (.c 0) s (by simp [Ex.wf])
    (hTB 122 (by norm_num))
  obtain ⟨_, v2, r2, m2, p2, o2, c2, h2, cost2⟩ := setS_spec inp ω 123 (.c 1) s1 (by simp [Ex.wf])
    (hTB 123 (by norm_num))
  let I : ℕ → State → Prop := fun k t => k ≤ n0 ∧ t.regs 122 = (k : ℚ) ∧
    t.regs 123 = (2 : ℚ) ^ k ∧ (∀ k' < k, (2 : ℚ) ^ k' < V) ∧
    (∀ x < 1000, x ≠ 122 → x ≠ 123 → t.regs x = s.regs x) ∧
    t.mem = s.mem ∧ t.inPos = s.inPos ∧ t.out = s.out ∧ t.coins = s.coins ∧ t.halted = false
  have hI0 : I 0 s2 := by
    refine ⟨by omega, ?_, ?_, fun k' hk' => absurd hk' (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs2, r2 122 (hTB 122 (by norm_num)) (by norm_num), v1]; simp
    · rw [hs2, v2]; simp
    · intro x hx a b
      rw [hs2, r2 x (hTB x hx) b, hs1, r1 x (hTB x hx) a]
    · rw [hs2, m2, m1]
    · rw [hs2, p2, p1]
    · rw [hs2, o2, o1]
    · rw [hs2, c2, c1]
    · rw [hs2, h2, h1, hh]
  have hcondP : ∀ k t, I k t → (condS inp ω (.sub v (.r 123)) t).cost ≤
      t.cost + (v.nodes + 3) * (2 * W4 + 6) + W4 + 1 := by
    intro k t ⟨hk, _, h123, _, hfr, hm, _⟩
    obtain ⟨hev, hsz⟩ := hV t hfr hm
    have hs : ratSize (V - 2 ^ k) ≤ W4 := by
      have := ratSize_sub_le V (2 ^ k); have := hpw k (by omega); omega
    have := condS_cost_le inp ω (.sub v (.r 123)) t wc W4
      (by simp only [SzLe_sub, SzLe_r, ev_r, h123, hev]
          exact ⟨Ex.SzLe_mono v t hsz (by omega), by have := hpw k (by omega); omega,
            by omega, by have := hpw k (by omega); omega⟩)
      (by simp only [ev_sub, ev_r, h123, hev]; exact hs)
    have hn : (Ex.sub v (.r 123)).nodes = v.nodes + 3 := by simp only [Ex.nodes]
    rw [hn] at this
    exact this
  have hcond : ∀ k t, I k t → (condS inp ω (.sub v (.r 123)) t).cost ≤ t.cost + Bd := by
    intro k t hI
    have := hcondP k t hI
    have : (v.nodes + 3) * (2 * W4 + 6) ≤ (v.nodes + 12) * (2 * W4 + 6) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hstep : ∀ k t, I k t → t.halted = false → 0 < (Ex.sub v (.r 123)).ev t → k < n0 ∧
      ∃ t', Exec inp ω cBody (condS inp ω (.sub v (.r 123)) t) t' ∧ I (k + 1) (jmp t') ∧
        (jmp t').cost ≤ t.cost + Bd := by
    intro k t ⟨hk, h122, h123, hlt, hfr, hm, hp, ho, hc, hth⟩ _ hgt
    obtain ⟨hev, hsz⟩ := hV t hfr hm
    simp only [ev_sub, ev_r, h123, hev] at hgt
    have hVk : (2 : ℚ) ^ k < V := by linarith
    have hkn : k < n0 := by
      by_contra hc'
      have : (2 : ℚ) ^ n0 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    refine ⟨hkn, ?_⟩
    set t0 := condS inp ω (.sub v (.r 123)) t with ht0
    set t1 := setS inp ω 123 (.add (.r 123) (.r 123)) t0 with ht1
    set t2 := setS inp ω 122 (.add (.r 122) (.c 1)) t1 with ht2
    have e0 : ∀ x < TB, t0.regs x = t.regs x := fun x hx => condS_regs _ _ _ _ wc x hx
    have hex : Exec inp ω cBody t0 t2 :=
      Exec.seq (exec_set 123 _ t0 wa (hTB 123 (by norm_num)))
        (exec_set 122 _ t1 wb (hTB 122 (by norm_num)))
    have t0_123 : t0.regs 123 = (2 : ℚ) ^ k := by rw [e0 123 (hTB 123 (by norm_num)), h123]
    have t1_122 : t1.regs 122 = (k : ℚ) := by
      rw [ht1, setS_regs_ne _ _ _ _ _ wa (hTB 123 (by norm_num)) 122 (hTB 122 (by norm_num))
        (by norm_num), e0 122 (hTB 122 (by norm_num)), h122]
    have v123 : t2.regs 123 = (2 : ℚ) ^ (k + 1) := by
      rw [ht2, setS_regs_ne _ _ _ _ _ wb (hTB 122 (by norm_num)) 123 (hTB 123 (by norm_num))
        (by norm_num), ht1, setS_regs_self _ _ _ _ _ wa (hTB 123 (by norm_num))]
      simp only [ev_add, ev_r]; rw [t0_123]; ring
    have v122 : t2.regs 122 = ((k + 1 : ℕ) : ℚ) := by
      rw [ht2, setS_regs_self _ _ _ _ _ wb (hTB 122 (by norm_num))]
      simp only [ev_add, ev_r, ev_c]; rw [t1_122]; push_cast; ring
    have f2 : ∀ x < 1000, x ≠ 122 → x ≠ 123 → t2.regs x = t.regs x := by
      intro x hx a b
      rw [ht2, setS_regs_ne _ _ _ _ _ wb (hTB 122 (by norm_num)) x (hTB x hx) a,
        ht1, setS_regs_ne _ _ _ _ _ wa (hTB 123 (by norm_num)) x (hTB x hx) b, e0 x (hTB x hx)]
    have misc : t2.mem = t.mem ∧ t2.inPos = t.inPos ∧ t2.out = t.out ∧ t2.coins = t.coins ∧
        t2.halted = t.halted := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (maxDischargeDepth := 8) [ht2, ht1, ht0, hTB, wa, wb, wc]
    have c0 : t0.cost ≤ t.cost + (v.nodes + 3) * (2 * W4 + 6) + W4 + 1 :=
      hcondP k t ⟨hk, h122, h123, hlt, hfr, hm, hp, ho, hc, hth⟩
    have c1 : t1.cost ≤ t0.cost + 4 * (2 * W4 + 6) := by
      have := setS_cost_le inp ω 123 _ t0 wa (hTB 123 (by norm_num)) W4
        (by simp only [SzLe_add, SzLe_r, ev_r, t0_123]
            have h1 := hpw k (by omega)
            exact ⟨by omega, by omega, by omega, by omega⟩)
      simpa [Ex.nodes] using this
    have c2 : t2.cost ≤ t1.cost + 4 * (2 * W4 + 6) := by
      have := setS_cost_le inp ω 122 _ t1 wb (hTB 122 (by norm_num)) W4
        (by simp only [SzLe_add, SzLe_r, SzLe_c, ev_r, ev_c, t1_122, ratSize_one']
            have h1 := hkW k (by omega)
            exact ⟨by omega, by omega, by omega, by omega⟩)
      simpa [Ex.nodes] using this
    clear_value t0 t1 t2
    refine ⟨t2, hex, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [jmp_regs _ _ (by norm_num), v122]
    · rw [jmp_regs _ _ (by norm_num), v123]
    · intro k' hk'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with h | h
      · exact hlt k' h
      · rw [h]; exact hVk
    · intro x hx a b; rw [jmp_regs _ _ hx, f2 x hx a b, hfr x hx a b]
    · rw [jmp_mem, misc.1, hm]
    · rw [jmp_inPos, misc.2.1, hp]
    · rw [jmp_out, misc.2.2.1, ho]
    · rw [jmp_coins, misc.2.2.2.1, hc]
    · rw [jmp_halted, misc.2.2.2.2, hth]
    · rw [jmp_cost']
      have : (v.nodes + 12) * (2 * W4 + 6) = (v.nodes + 3) * (2 * W4 + 6) + 9 * (2 * W4 + 6) := by
        ring
      omega
  obtain ⟨k, s0, hkn, hex, ⟨hk, h122, h123, hlt, hfr, hm, hp, ho, hc, hth⟩, hle, hcost⟩ :=
    while_cnt I (.sub v (.r 123)) wc cBody Bd n0 hstep hcond s2 hI0 (by rw [hs2, h2, h1, hh])
  obtain ⟨hev, -⟩ := hV s0 hfr hm
  simp only [ev_sub, ev_r, h123, hev] at hle
  refine ⟨condS inp ω (.sub v (.r 123)) s0, k,
    .seq (exec_set 122 _ s (by simp [Ex.wf]) (hTB 122 (by norm_num)))
      (.seq (exec_set 123 _ s1 (by simp [Ex.wf]) (hTB 123 (by norm_num))) hex),
    ?_, ?_, by linarith, hlt, hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [condS_regs _ _ _ _ wc 122 (hTB 122 (by norm_num)), h122]
  · rw [condS_regs _ _ _ _ wc 123 (hTB 123 (by norm_num)), h123]
  · intro x hx a b; rw [condS_regs _ _ _ _ wc x (hTB x hx), hfr x hx a b]
  · rw [condS_mem _ _ _ _ wc, hm]
  · rw [condS_inPos _ _ _ _ wc, hp]
  · rw [condS_out _ _ _ _ wc, ho]
  · rw [condS_coins _ _ _ _ wc, hc]
  · rw [condS_halted _ _ _ _ wc, hth]
  · have e1 : s2.cost ≤ s.cost + 2 * (2 * W4 + 6) := by
      have cost1' : s1.cost = s.cost + (Ex.c 0).cost s := by rw [hs1, cost1]
      rw [hs2, cost2]
      have a1 : (Ex.c 0).cost s ≤ 1 * (2 * W4 + 6) :=
        Ex.cost_le (Ex.c 0) s W4 (by simp [ratSize_zero']; omega)
      have a2 : (Ex.c 1).cost s1 ≤ 1 * (2 * W4 + 6) :=
        Ex.cost_le (Ex.c 1) s1 W4 (by simp [ratSize_one']; omega)
      omega
    have hk' : (k + 1) * Bd ≤ (n0 + 1) * Bd := Nat.mul_le_mul_right _ (by omega)
    have : (n0 + 3) * Bd = (n0 + 1) * Bd + 2 * Bd := by ring
    rw [← hW4, ← hBd]
    have : 2 * W4 + 6 ≤ (v.nodes + 12) * (2 * W4 + 6) := Nat.le_mul_of_pos_left _ (by omega)
    omega

end RamKit

end

-- ===== Solutions.Work.RamPaySum =====
section
/-!
# The threshold sums of the payment formula

`sumA` / `sumB` accumulate in `r125` the sums `accA` / `accB` over `k < c` (`c = r122`), where
the `k`-th term runs `qLLoop` with the rounded speed of machine `i = r101` replaced by
`2^{-(k+1)}` (resp. `2^k`). `r124` holds `2^k`, `r126` is scratch, `r127` the loop index.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM CMProof OnlineSelfishLB

namespace RamKit

def xE : Ex := .div (.c 1) (.ld (addrE 8 0 101))
def psBodyA : St :=
  .seq (sStore (addrE 8 3 101) (.div (.c 1) (.add (.r 124) (.r 124))))
  (.seq qLLoop
  (.seq (sSet 126 (.add (.r 124) (.r 124)))
  (.seq (sIf (.sub xE (.add (.r 124) (.r 124))) (sSet 126 xE) (.code []))
  (.seq (sSet 125 (.add (.r 125) (.mul (.r 110) (.sub (.r 126) (.r 124)))))
  (sSet 124 (.add (.r 124) (.r 124)))))))
def sumA : St := .seq (sSet 125 (.c 0)) (.seq (sSet 124 (.c 1)) (sFor 127 122 psBodyA))
def psBodyB : St :=
  .seq (sStore (addrE 8 3 101) (.r 124))
  (.seq qLLoop
  (.seq (sSet 126 xE)
  (.seq (sIf (.sub xE (.div (.c 1) (.add (.r 124) (.r 124))))
      (sSet 126 (.div (.c 1) (.add (.r 124) (.r 124)))) (.code []))
  (.seq (sSet 125 (.add (.r 125) (.mul (.r 110) (.sub (.div (.c 1) (.r 124)) (.r 126)))))
  (sSet 124 (.add (.r 124) (.r 124)))))))
def sumB : St := .seq (sSet 125 (.c 0)) (.seq (sSet 124 (.c 1)) (sFor 127 122 psBodyB))
noncomputable def accA (m n : ℕ) (b : Fin m → ℚ) (p : Fin n → ℚ) (i c : ℕ) : ℚ :=
  ∑ k ∈ Finset.range c, qL m (sbUpd (rsbN b) i (1 / (2 * 2 ^ k))) (seqN p) n i *
    ((if 1 / extN b i ≤ 2 * 2 ^ k then 1 / extN b i else 2 * 2 ^ k) - 2 ^ k)
noncomputable def accB (m n : ℕ) (b : Fin m → ℚ) (p : Fin n → ℚ) (i c : ℕ) : ℚ :=
  ∑ k ∈ Finset.range c, qL m (sbUpd (rsbN b) i (2 ^ k)) (seqN p) n i *
    (1 / 2 ^ k - (if 1 / extN b i ≤ 1 / (2 * 2 ^ k) then 1 / (2 * 2 ^ k) else 1 / extN b i))

theorem addr_SzLe (t : State) (stride off ir i W : ℕ) (hi : t.regs ir = i) (hs : 1 ≤ stride)
    (hW : stride * i + off + stride + 2 ≤ W) :
    (addrE stride off ir).SzLe t W ∧ ratSize ((addrE stride off ir).ev t) ≤ W := by
  have hav := addrE_ev stride off ir t i hi
  have h1 := ratSize_nat_small stride
  have h2 := ratSize_nat_small i
  have h3 := ratSize_nat_small off
  have h4 := ratSize_nat_small (stride * i)
  have h5 := ratSize_nat_small (stride * i + off)
  refine ⟨?_, by rw [hav]; omega⟩
  simp only [addrE, SzLe_add, SzLe_mul, SzLe_c, SzLe_r, ev_mul, ev_c, ev_r, hi]
  rw [← Nat.cast_mul]
  have : i ≤ stride * i := Nat.le_mul_of_pos_left i hs
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega⟩

theorem opCost_le (e : Ex) (s : State) (c : ℕ) : e.opCost s c ≤ c := by
  unfold Ex.opCost; split_ifs <;> omega

theorem store_cost_le (inp : List Bool) (ω : ℕ → Bool) (a v : Ex) (s : State) (ha : a.wf TB)
    (hv : v.wf TB) (W : ℕ) (haW : a.SzLe s W) (hvW : v.SzLe s W) (haW' : ratSize (a.ev s) ≤ W)
    (hvW' : ratSize (v.ev s) ≤ W) :
    (storeS inp ω a v s).cost ≤ s.cost + (a.nodes + v.nodes) * (2 * W + 6) + 2 * W + 1 := by
  rw [(storeS_spec inp ω a v s ha hv).2.2.2.2.2.2.2]
  have := opCost_le a s (a.cost s)
  have := opCost_le v s (v.cost s)
  have := Ex.cost_le a s W haW
  have := Ex.cost_le v s W hvW
  have : (a.nodes + v.nodes) * (2 * W + 6) = a.nodes * (2 * W + 6) + v.nodes * (2 * W + 6) := by ring
  omega

theorem numGroups_le (m : ℕ) (hm : 1 ≤ m) : 1 ≤ numGroups m ∧ numGroups m ≤ m := by
  unfold numGroups
  have := Nat.log_lt_self 2 (show m ≠ 0 by omega)
  omega

/-- Polynomial size bound of the accumulated sums. -/
def psAcc (B : ℕ) : ℕ := 2 * (B * (2 * (B * (2 * (B * B) + 2 * B + 3)) + 4 * B + 15)) + 3

end RamKit

end

-- ===== Solutions.Work.RamPowDW =====
section
open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM CMProof LqProof

namespace RamKit

/-- `r := 2^{d ⌊⌊log₂ x⌋/d⌋}`, `w := 2^{a ⌊⌊log₂ x⌋/d⌋}` (paired rounding to powers of `2^d`). -/
def rpowDW (a d x r w : ℕ) : St :=
  .seq (sSet r (.c 1)) (.seq (sSet w (.c 1))
    (.seq (sWhile (.sub (.r r) (.r x))
        (.seq (sSet r (.div (.r r) (.c ((2 : ℚ) ^ d)))) (sSet w (.div (.r w) (.c ((2 : ℚ) ^ a))))))
      (sWhile (.fl (.div (.r x) (.mul (.c ((2 : ℚ) ^ d)) (.r r))))
        (.seq (sSet r (.mul (.c ((2 : ℚ) ^ d)) (.r r))) (sSet w (.mul (.c ((2 : ℚ) ^ a)) (.r w)))))))

/-- Frame of `rpowDW`: everything except registers `r`, `w` is unchanged and the machine runs. -/
def FrR2 (r w : ℕ) (s t : State) : Prop :=
  (∀ k < 1000, k ≠ r → k ≠ w → t.regs k = s.regs k) ∧ t.mem = s.mem ∧ t.inPos = s.inPos ∧
    t.out = s.out ∧ t.coins = s.coins ∧ t.halted = false

theorem FrR2_set (r w j : ℕ) (hj : j = r ∨ j = w) (hjb : j < 1000) (e : Ex) (he : e.wf TB)
    (inp : List Bool) (ω : ℕ → Bool) (s t : State) (h : FrR2 r w s t) :
    FrR2 r w s (setS inp ω j e t) := by
  obtain ⟨_, _, fr, m, p, o, c, hl, _⟩ := setS_spec inp ω j e t he (by unfold TB; omega)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun k hk hkr hkw => (fr k (by unfold TB; omega) ?_).trans (h1 k hk hkr hkw),
    m.trans h2, p.trans h3, o.trans h4, c.trans h5, hl.trans h6⟩
  rcases hj with rfl | rfl <;> assumption

theorem FrR2_cond (r w : ℕ) (e : Ex) (he : e.wf TB) (inp : List Bool) (ω : ℕ → Bool)
    (s t : State) (h : FrR2 r w s t) : FrR2 r w s (condS inp ω e t) := by
  obtain ⟨_, _, sa, _⟩ := condS_spec inp ω e t he
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨fun k hk hkr hkw => (sa.regs k (by unfold TB; omega)).trans (h1 k hk hkr hkw),
    sa.mem.trans h2, sa.inPos.trans h3, sa.out.trans h4, sa.coins.trans h5, sa.halted.trans h6⟩

theorem FrR2_jmp (r w : ℕ) (s t : State) (h : FrR2 r w s t) : FrR2 r w s (jmp t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨fun k hk hkr hkw => (jmp_regs t k hk).trans (h1 k hk hkr hkw), h2, h3, h4, h5, h6⟩

theorem two_pow_mul_zpow (c : ℕ) (z : ℤ) :
    (2 : ℚ) ^ c * (2 : ℚ) ^ ((c : ℤ) * z) = (2 : ℚ) ^ ((c : ℤ) * (z + 1)) := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring

theorem zpow_div_two_pow (c : ℕ) (z : ℤ) :
    (2 : ℚ) ^ ((c : ℤ) * z) / (2 : ℚ) ^ c = (2 : ℚ) ^ ((c : ℤ) * (z - 1)) := by
  rw [← zpow_natCast, ← zpow_sub₀ (by norm_num)]; congr 1; ring

theorem sz_cz (B c : ℕ) (z : ℤ) (hc : c ≤ B) (hz : z.natAbs ≤ B + 1) :
    ratSize ((2 : ℚ) ^ ((c : ℤ) * z)) ≤ (B + 1) ^ 2 + 3 := by
  rw [ratSize_two_zpow, Int.natAbs_mul, Int.natAbs_natCast]
  have := Nat.mul_le_mul hc hz
  nlinarith

theorem ediv_eq_of_bounds (d : ℕ) (hd : 1 ≤ d) (e L : ℤ) (h1 : (d : ℤ) * e ≤ L)
    (h2 : L < (d : ℤ) * (e + 1)) : L / (d : ℤ) = e := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  apply le_antisymm
  · have := (Int.ediv_lt_iff_lt_mul hd').mpr (by linarith : L < (e + 1) * d)
    omega
  · exact (Int.le_ediv_iff_mul_le hd').mpr (by linarith)

theorem exp_le_max (d : ℕ) (hd : 1 ≤ d) (e L : ℤ) (h : (d : ℤ) * e ≤ L) : e ≤ max 0 L := by
  have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
  rcases le_or_gt e 0 with h0 | h0
  · exact le_max_of_le_left h0
  · have : e ≤ (d : ℤ) * e := by nlinarith
    exact le_max_of_le_right (by linarith)

theorem neg_mul_le' (d : ℕ) (hd : 1 ≤ d) (k : ℕ) : (d : ℤ) * (-(k : ℤ)) ≤ -(k : ℤ) := by
  have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have : (0 : ℤ) ≤ k := by positivity
  nlinarith

theorem aux_dw (B P k1 k2 Bd W : ℕ) (hP : P = (B + 1) ^ 2) (h1 : k1 ≤ B) (h2 : k2 ≤ 2 * B)
    (hW : W = 4 * P + 20) (hBd : Bd = 33 * W + 103) :
    8 + (k1 + 1) * Bd + (k2 + 1) * Bd ≤ 100000 * (B + 1) ^ 3 := by
  subst hP hW hBd
  have := Nat.mul_le_mul_right (33 * (4 * (B + 1) ^ 2 + 20) + 103) (show k1 + 1 ≤ B + 1 by omega)
  have := Nat.mul_le_mul_right (33 * (4 * (B + 1) ^ 2 + 20) + 103)
    (show k2 + 1 ≤ 2 * (B + 1) by omega)
  nlinarith

theorem rpowDW_spec (inp : List Bool) (ω : ℕ → Bool) (a d x r w : ℕ) (hd : 1 ≤ d) (hda : d ≤ a)
    (hx : x < 1000) (hr : r < 1000) (hw : w < 1000) (hxr : x ≠ r) (hxw : x ≠ w) (hrw : r ≠ w)
    (q : ℚ) (hq : 0 < q) (B : ℕ) (hqB : ratSize q ≤ B) (haB : a ≤ B) (s : State)
    (hsx : s.regs x = q) (hh : s.halted = false) :
    ∃ s', Exec inp ω (rpowDW a d x r w) s s' ∧ s'.regs r = dRoundQ d q ∧
      s'.regs w = wQ a d q ∧ FrR2 r w s s' ∧
      s'.cost ≤ s.cost + 100000 * (B + 1) ^ 3 := by
  have hTB : ∀ y < 1000, y < TB := fun y hy => by unfold TB; omega
  obtain ⟨L, hL⟩ : ∃ L, L = Int.log 2 q := ⟨_, rfl⟩
  obtain ⟨rs, hrs⟩ : ∃ rs, rs = ratSize q := ⟨_, rfl⟩
  have hLb : L.natAbs + 1 ≤ rs := by rw [hL, hrs]; exact log_natAbs_le q hq
  have hrsB : rs ≤ B := hrs ▸ hqB
  have hlog1 : (2 : ℚ) ^ L ≤ q := hL ▸ log_le_self q hq
  have hlog2 : q < (2 : ℚ) ^ (L + 1) := hL ▸ lt_log_succ q hq
  obtain ⟨P, hP⟩ : ∃ P, P = (B + 1) ^ 2 := ⟨_, rfl⟩
  have hBP : B + 1 ≤ P := by rw [hP]; nlinarith
  have szP : ∀ (c : ℕ) (z : ℤ), c ≤ B → z.natAbs ≤ B + 1 →
      ratSize ((2 : ℚ) ^ ((c : ℤ) * z)) ≤ P + 3 :=
    fun c z hc hz => hP ▸ sz_cz B c z hc hz
  have hdB : d ≤ B := by omega
  have szD : ratSize ((2 : ℚ) ^ d) ≤ B + 3 := by rw [ratSize_two_pow]; omega
  have szA : ratSize ((2 : ℚ) ^ a) ≤ B + 3 := by rw [ratSize_two_pow]; omega
  obtain ⟨W, hW⟩ : ∃ W, W = 4 * P + 20 := ⟨_, rfl⟩
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = 33 * W + 103 := ⟨_, rfl⟩
  have hFr0 : FrR2 r w s s := ⟨fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl, hh⟩
  have hxval : ∀ t, FrR2 r w s t → t.regs x = q := fun t h => (h.1 x hx hxr hxw).trans hsx
  -- initialisation
  have hc1 : (Ex.c 1).wf TB := by simp
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = setS inp ω r (.c 1) s := ⟨_, rfl⟩
  have ex1 : Exec inp ω (sSet r (.c 1)) s s1 := hs1 ▸ exec_set r _ s hc1 (hTB r hr)
  obtain ⟨_, v1, _, _, _, _, _, _, cost1⟩ := setS_spec inp ω r (.c 1) s hc1 (hTB r hr)
  rw [← hs1] at v1 cost1
  have hF1 : FrR2 r w s s1 := hs1 ▸ FrR2_set r w r (Or.inl rfl) hr _ hc1 inp ω s s hFr0
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = setS inp ω w (.c 1) s1 := ⟨_, rfl⟩
  have ex2 : Exec inp ω (sSet w (.c 1)) s1 s2 := hs2 ▸ exec_set w _ s1 hc1 (hTB w hw)
  obtain ⟨_, v2, fr2, _, _, _, _, _, cost2⟩ := setS_spec inp ω w (.c 1) s1 hc1 (hTB w hw)
  rw [← hs2] at v2 fr2 cost2
  have hF2 : FrR2 r w s s2 := hs2 ▸ FrR2_set r w w (Or.inr rfl) hw _ hc1 inp ω s s1 hF1
  have hR2 : s2.regs r = 1 := by rw [fr2 r (hTB r hr) hrw, v1]; simp
  have hW2 : s2.regs w = 1 := by rw [v2]; simp
  have hcost2 : s2.cost = s.cost + 8 := by
    rw [cost2, cost1]; simp [Ex.cost, ratSize]
  -- loop 1
  let e1 : Ex := .sub (.r r) (.r x)
  have he1 : e1.wf TB := by simp (maxDischargeDepth := 8) [e1, hTB, hr, hx]
  let b1 : Ex := .div (.r r) (.c ((2 : ℚ) ^ d))
  have hb1 : b1.wf TB := by simp (maxDischargeDepth := 8) [b1, hTB, hr]
  let c1 : Ex := .div (.r w) (.c ((2 : ℚ) ^ a))
  have hc1' : c1.wf TB := by simp (maxDischargeDepth := 8) [c1, hTB, hw]
  let I1 : ℕ → State → Prop := fun k t => FrR2 r w s t ∧
    t.regs r = (2 : ℚ) ^ ((d : ℤ) * (-(k : ℤ))) ∧ t.regs w = (2 : ℚ) ^ ((a : ℤ) * (-(k : ℤ))) ∧
    (k : ℤ) ≤ max 0 (-L)
  have hk_B : ∀ k : ℕ, (k : ℤ) ≤ max 0 (-L) → k + 1 ≤ B := by intro k hk; omega
  have hstep1 : ∀ k t, I1 k t → t.halted = false → 0 < e1.ev t → k < (max 0 (-L)).toNat ∧
      ∃ t', Exec inp ω (.seq (sSet r b1) (sSet w c1)) (condS inp ω e1 t) t' ∧
        I1 (k + 1) (jmp t') ∧ (jmp t').cost ≤ t.cost + Bd := by
    intro k t ⟨hF, hR, hWr, hk⟩ _ hpos
    have hqx := hxval t hF
    simp only [e1, ev_sub, ev_r, hR, hqx, sub_pos] at hpos
    have hlt : (d : ℤ) * (-(k : ℤ)) > L := by
      by_contra hc; push_neg at hc
      have := (zpow_two_le_iff _ _).mpr hc
      linarith
    have hneg := neg_mul_le' d hd k
    refine ⟨by omega, ?_⟩
    obtain ⟨t0, ht0⟩ : ∃ t0, t0 = condS inp ω e1 t := ⟨_, rfl⟩
    obtain ⟨_, _, sa, c0⟩ := condS_spec inp ω e1 t he1
    rw [← ht0] at sa c0
    have r0 : t0.regs r = (2 : ℚ) ^ ((d : ℤ) * (-(k : ℤ))) := (sa.regs r (hTB r hr)).trans hR
    have w0 : t0.regs w = (2 : ℚ) ^ ((a : ℤ) * (-(k : ℤ))) := (sa.regs w (hTB w hw)).trans hWr
    obtain ⟨t1, ht1⟩ : ∃ t1, t1 = setS inp ω r b1 t0 := ⟨_, rfl⟩
    obtain ⟨_, v1', f1', _, _, _, _, _, c1''⟩ := setS_spec inp ω r b1 t0 hb1 (hTB r hr)
    rw [← ht1] at v1' f1' c1''
    obtain ⟨t2, ht2⟩ : ∃ t2, t2 = setS inp ω w c1 t1 := ⟨_, rfl⟩
    obtain ⟨_, v2', f2', _, _, _, _, _, c2''⟩ := setS_spec inp ω w c1 t1 hc1' (hTB w hw)
    rw [← ht2] at v2' f2' c2''
    have w1 : t1.regs w = (2 : ℚ) ^ ((a : ℤ) * (-(k : ℤ))) :=
      (f1' w (hTB w hw) (Ne.symm hrw)).trans w0
    have hFt2 : FrR2 r w s t2 := ht2 ▸ FrR2_set r w w (Or.inr rfl) hw _ hc1' inp ω s t1
      (ht1 ▸ FrR2_set r w r (Or.inl rfl) hr _ hb1 inp ω s t0
        (ht0 ▸ FrR2_cond r w _ he1 inp ω s t hF))
    refine ⟨t2, ?_, ⟨FrR2_jmp r w s t2 hFt2, ?_, ?_, by omega⟩, ?_⟩
    · rw [ht2, ht1, ht0]
      exact .seq (exec_set r _ _ hb1 (hTB r hr)) (exec_set w _ _ hc1' (hTB w hw))
    · rw [jmp_regs _ _ hr, f2' r (hTB r hr) hrw, v1']
      simp only [b1, ev_div, ev_r, ev_c, r0]
      rw [zpow_div_two_pow]; congr 1; push_cast; ring
    · rw [jmp_regs _ _ hw, v2']
      simp only [c1, ev_div, ev_r, ev_c, w1]
      rw [zpow_div_two_pow]; congr 1; push_cast; ring
    · have hkB := hk_B k hk
      have sR := szP d (-(k : ℤ)) hdB (by omega)
      have sWv := szP a (-(k : ℤ)) haB (by omega)
      have sD : ratSize ((2 : ℚ) ^ ((d : ℤ) * (-(k : ℤ))) - q) ≤ W := by
        have := ratSize_sub_le ((2 : ℚ) ^ ((d : ℤ) * (-(k : ℤ)))) q; omega
      have hz1 : e1.SzLe t W := by
        simp only [e1, SzLe_sub, SzLe_r, ev_r, hR, hqx]
        refine ⟨by omega, by omega, by omega, by omega⟩
      have hz2 : b1.SzLe t0 W := by
        simp only [b1, SzLe_div, SzLe_r, SzLe_c, ev_r, ev_c, r0]
        refine ⟨by omega, by omega, by omega, by omega⟩
      have hz3 : c1.SzLe t1 W := by
        simp only [c1, SzLe_div, SzLe_r, SzLe_c, ev_r, ev_c, w1]
        refine ⟨by omega, by omega, by omega, by omega⟩
      have hc0 := Ex.condCost_le e1 t W hz1 (by simp only [e1, ev_sub, ev_r, hR, hqx]; exact sD)
      have hcb := Ex.cost_le b1 t0 W hz2
      have hcc := Ex.cost_le c1 t1 W hz3
      have n1 : e1.nodes = 4 := rfl
      have n2 : b1.nodes = 4 := rfl
      have n3 : c1.nodes = 4 := rfl
      rw [n1] at hc0; rw [n2] at hcb; rw [n3] at hcc
      rw [jmp_cost', c2'', c1'', c0]
      omega
  have hfin1 : ∀ k t, I1 k t → (condS inp ω e1 t).cost ≤ t.cost + Bd := by
    intro k t ⟨hF, hR, _, hk⟩
    have hqx := hxval t hF
    obtain ⟨_, _, _, c0⟩ := condS_spec inp ω e1 t he1
    have hkB := hk_B k hk
    have sR := szP d (-(k : ℤ)) hdB (by omega)
    have sD : ratSize ((2 : ℚ) ^ ((d : ℤ) * (-(k : ℤ))) - q) ≤ W := by
      have := ratSize_sub_le ((2 : ℚ) ^ ((d : ℤ) * (-(k : ℤ)))) q; omega
    have hz1 : e1.SzLe t W := by
      simp only [e1, SzLe_sub, SzLe_r, ev_r, hR, hqx]
      refine ⟨by omega, by omega, by omega, by omega⟩
    have hc0 := Ex.condCost_le e1 t W hz1 (by simp only [e1, ev_sub, ev_r, hR, hqx]; exact sD)
    have n1 : e1.nodes = 4 := rfl
    rw [n1] at hc0; rw [c0]; omega
  have hI10 : I1 0 s2 := ⟨hF2, by rw [hR2]; simp, by rw [hW2]; simp, by simp⟩
  obtain ⟨k1, u, hk1, exL1, ⟨hFu, hRu, hWu, hku⟩, hle1, hcu⟩ :=
    while_cnt I1 e1 he1 _ Bd _ hstep1 hfin1 s2 hI10 hF2.2.2.2.2.2
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = condS inp ω e1 u := ⟨_, rfl⟩
  obtain ⟨_, _, sau, _⟩ := condS_spec inp ω e1 u he1
  rw [← hu1] at sau exL1 hcu
  have hFu1 : FrR2 r w s u1 := hu1 ▸ FrR2_cond r w _ he1 inp ω s u hFu
  have hRu1 : u1.regs r = (2 : ℚ) ^ ((d : ℤ) * (-(k1 : ℤ))) := (sau.regs r (hTB r hr)).trans hRu
  have hWu1 : u1.regs w = (2 : ℚ) ^ ((a : ℤ) * (-(k1 : ℤ))) := (sau.regs w (hTB w hw)).trans hWu
  have hRle : (2 : ℚ) ^ ((d : ℤ) * (-(k1 : ℤ))) ≤ q := by
    simp only [e1, ev_sub, ev_r, hRu, hxval u hFu, sub_nonpos] at hle1; exact hle1
  have hy0L : (d : ℤ) * (-(k1 : ℤ)) ≤ L := by
    by_contra hc; push_neg at hc
    have : (2 : ℚ) ^ (L + 1) ≤ (2 : ℚ) ^ ((d : ℤ) * (-(k1 : ℤ))) :=
      (zpow_two_le_iff _ _).mpr (by omega)
    linarith
  have hk1B := hk_B k1 hku
  -- loop 2
  let e2 : Ex := .fl (.div (.r x) (.mul (.c ((2 : ℚ) ^ d)) (.r r)))
  have he2 : e2.wf TB := by simp (maxDischargeDepth := 8) [e2, hTB, hr, hx]
  let b2 : Ex := .mul (.c ((2 : ℚ) ^ d)) (.r r)
  have hb2 : b2.wf TB := by simp (maxDischargeDepth := 8) [b2, hTB, hr]
  let c2 : Ex := .mul (.c ((2 : ℚ) ^ a)) (.r w)
  have hc2 : c2.wf TB := by simp (maxDischargeDepth := 8) [c2, hTB, hw]
  obtain ⟨y0, hy0⟩ : ∃ y0 : ℤ, y0 = -(k1 : ℤ) := ⟨_, rfl⟩
  let I2 : ℕ → State → Prop := fun k t => FrR2 r w s t ∧
    t.regs r = (2 : ℚ) ^ ((d : ℤ) * (y0 + k)) ∧ t.regs w = (2 : ℚ) ^ ((a : ℤ) * (y0 + k)) ∧
    (d : ℤ) * (y0 + k) ≤ L
  have hyb : ∀ k : ℕ, (d : ℤ) * (y0 + k) ≤ L →
      (y0 + k).natAbs ≤ B + 1 ∧ (y0 + k + 1).natAbs ≤ B + 1 := by
    intro k hk; have := exp_le_max d hd _ L hk; exact ⟨by omega, by omega⟩
  have sz2 : ∀ k : ℕ, (d : ℤ) * (y0 + k) ≤ L →
      ratSize ((2 : ℚ) ^ ((d : ℤ) * (y0 + k))) ≤ P + 3 ∧
      ratSize ((2 : ℚ) ^ ((a : ℤ) * (y0 + k))) ≤ P + 3 ∧
      ratSize ((2 : ℚ) ^ ((d : ℤ) * (y0 + k + 1))) ≤ P + 3 ∧
      ratSize (q / (2 : ℚ) ^ ((d : ℤ) * (y0 + k + 1))) ≤ B + P + 3 ∧
      ratSize ((⌊q / (2 : ℚ) ^ ((d : ℤ) * (y0 + k + 1))⌋ : ℚ)) ≤ B + P + 4 := by
    intro k hk
    obtain ⟨a1, a2⟩ := hyb k hk
    have z1 := szP d _ hdB a1
    have z2 := szP a _ haB a1
    have z3 := szP d _ hdB a2
    have z4 : ratSize (q / (2 : ℚ) ^ ((d : ℤ) * (y0 + k + 1))) ≤ B + P + 3 := by
      have := ratSize_div_le q ((2 : ℚ) ^ ((d : ℤ) * (y0 + k + 1))); omega
    exact ⟨z1, z2, z3, z4, (ratSize_floor_le _).trans (by omega)⟩
  have hstep2 : ∀ k t, I2 k t → t.halted = false → 0 < e2.ev t → k < (max 0 L - y0).toNat ∧
      ∃ t', Exec inp ω (.seq (sSet r b2) (sSet w c2)) (condS inp ω e2 t) t' ∧
        I2 (k + 1) (jmp t') ∧ (jmp t').cost ≤ t.cost + Bd := by
    intro k t ⟨hF, hR, hWr, hk⟩ _ hpos
    have hqx := hxval t hF
    simp only [e2, ev_fl, ev_div, ev_mul, ev_c, ev_r, hR, hqx, two_pow_mul_zpow] at hpos
    have hge : (2 : ℚ) ^ ((d : ℤ) * (y0 + k + 1)) ≤ q := by
      have h1 : (1 : ℤ) ≤ ⌊q / (2 : ℚ) ^ ((d : ℤ) * (y0 + k + 1))⌋ := by exact_mod_cast hpos
      have h2 := Int.floor_le (q / (2 : ℚ) ^ ((d : ℤ) * (y0 + k + 1)))
      have h3 : (1 : ℚ) ≤ q / (2 : ℚ) ^ ((d : ℤ) * (y0 + k + 1)) := by
        have : ((1 : ℤ) : ℚ) ≤ (⌊q / (2 : ℚ) ^ ((d : ℤ) * (y0 + k + 1))⌋ : ℚ) := by
          exact_mod_cast h1
        push_cast at this; linarith
      rw [le_div_iff₀ (by positivity), one_mul] at h3
      exact h3
    have hlt : (d : ℤ) * (y0 + k + 1) ≤ L := by
      by_contra hc; push_neg at hc
      have : (2 : ℚ) ^ (L + 1) ≤ (2 : ℚ) ^ ((d : ℤ) * (y0 + k + 1)) :=
        (zpow_two_le_iff _ _).mpr (by omega)
      linarith
    have hmx := exp_le_max d hd _ L hlt
    have hcast : y0 + ((k + 1 : ℕ) : ℤ) = y0 + k + 1 := by push_cast; ring
    refine ⟨by omega, ?_⟩
    obtain ⟨t0, ht0⟩ : ∃ t0, t0 = condS inp ω e2 t := ⟨_, rfl⟩
    obtain ⟨_, _, sa, c0⟩ := condS_spec inp ω e2 t he2
    rw [← ht0] at sa c0
    have r0 : t0.regs r = (2 : ℚ) ^ ((d : ℤ) * (y0 + k)) := (sa.regs r (hTB r hr)).trans hR
    have w0 : t0.regs w = (2 : ℚ) ^ ((a : ℤ) * (y0 + k)) := (sa.regs w (hTB w hw)).trans hWr
    obtain ⟨t1, ht1⟩ : ∃ t1, t1 = setS inp ω r b2 t0 := ⟨_, rfl⟩
    obtain ⟨_, v1', f1', _, _, _, _, _, c1''⟩ := setS_spec inp ω r b2 t0 hb2 (hTB r hr)
    rw [← ht1] at v1' f1' c1''
    obtain ⟨t2, ht2⟩ : ∃ t2, t2 = setS inp ω w c2 t1 := ⟨_, rfl⟩
    obtain ⟨_, v2', f2', _, _, _, _, _, c2''⟩ := setS_spec inp ω w c2 t1 hc2 (hTB w hw)
    rw [← ht2] at v2' f2' c2''
    have w1 : t1.regs w = (2 : ℚ) ^ ((a : ℤ) * (y0 + k)) :=
      (f1' w (hTB w hw) (Ne.symm hrw)).trans w0
    have hFt2 : FrR2 r w s t2 := ht2 ▸ FrR2_set r w w (Or.inr rfl) hw _ hc2 inp ω s t1
      (ht1 ▸ FrR2_set r w r (Or.inl rfl) hr _ hb2 inp ω s t0
        (ht0 ▸ FrR2_cond r w _ he2 inp ω s t hF))
    refine ⟨t2, ?_, ⟨FrR2_jmp r w s t2 hFt2, ?_, ?_, by rw [hcast]; exact hlt⟩, ?_⟩
    · rw [ht2, ht1, ht0]
      exact .seq (exec_set r _ _ hb2 (hTB r hr)) (exec_set w _ _ hc2 (hTB w hw))
    · rw [jmp_regs _ _ hr, f2' r (hTB r hr) hrw, v1']
      simp only [b2, ev_mul, ev_r, ev_c, r0]
      rw [two_pow_mul_zpow, hcast]
    · rw [jmp_regs _ _ hw, v2']
      simp only [c2, ev_mul, ev_r, ev_c, w1]
      rw [two_pow_mul_zpow, hcast]
    · obtain ⟨z1, z2, z3, z4, z5⟩ := sz2 k hk
      have hz1 : e2.SzLe t W := by
        simp only [e2, SzLe_fl, SzLe_div, SzLe_mul, SzLe_r, SzLe_c, ev_div, ev_mul, ev_c, ev_r,
          hR, hqx, two_pow_mul_zpow]
        refine ⟨⟨by omega, ⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩,
          by omega⟩
      have hz2 : b2.SzLe t0 W := by
        simp only [b2, SzLe_mul, SzLe_r, SzLe_c, ev_r, ev_c, r0]
        refine ⟨by omega, by omega, by omega, by omega⟩
      have hz3 : c2.SzLe t1 W := by
        simp only [c2, SzLe_mul, SzLe_r, SzLe_c, ev_r, ev_c, w1]
        refine ⟨by omega, by omega, by omega, by omega⟩
      have hc0 := Ex.condCost_le e2 t W hz1 (by
        simp only [e2, ev_fl, ev_div, ev_mul, ev_c, ev_r, hR, hqx, two_pow_mul_zpow]; omega)
      have hcb := Ex.cost_le b2 t0 W hz2
      have hcc := Ex.cost_le c2 t1 W hz3
      have n1 : e2.nodes = 8 := rfl
      have n2 : b2.nodes = 4 := rfl
      have n3 : c2.nodes = 4 := rfl
      rw [n1] at hc0; rw [n2] at hcb; rw [n3] at hcc
      rw [jmp_cost', c2'', c1'', c0]
      omega
  have hfin2 : ∀ k t, I2 k t → (condS inp ω e2 t).cost ≤ t.cost + Bd := by
    intro k t ⟨hF, hR, _, hk⟩
    have hqx := hxval t hF
    obtain ⟨_, _, _, c0⟩ := condS_spec inp ω e2 t he2
    obtain ⟨z1, z2, z3, z4, z5⟩ := sz2 k hk
    have hz1 : e2.SzLe t W := by
      simp only [e2, SzLe_fl, SzLe_div, SzLe_mul, SzLe_r, SzLe_c, ev_div, ev_mul, ev_c, ev_r,
        hR, hqx, two_pow_mul_zpow]
      refine ⟨⟨by omega, ⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩,
        by omega⟩
    have hc0 := Ex.condCost_le e2 t W hz1 (by
      simp only [e2, ev_fl, ev_div, ev_mul, ev_c, ev_r, hR, hqx, two_pow_mul_zpow]; omega)
    have n1 : e2.nodes = 8 := rfl
    rw [n1] at hc0; rw [c0]; omega
  have hI20 : I2 0 u1 := ⟨hFu1, by rw [hRu1, hy0, Nat.cast_zero, add_zero],
    by rw [hWu1, hy0, Nat.cast_zero, add_zero], by rw [hy0, Nat.cast_zero, add_zero]; exact hy0L⟩
  obtain ⟨k2, v, hk2, exL2, ⟨hFv, hRv, hWv, hkv⟩, hle2, hcv⟩ :=
    while_cnt I2 e2 he2 _ Bd _ hstep2 hfin2 u1 hI20 hFu1.2.2.2.2.2
  obtain ⟨v1, hv1⟩ : ∃ v1, v1 = condS inp ω e2 v := ⟨_, rfl⟩
  obtain ⟨_, _, sav, _⟩ := condS_spec inp ω e2 v he2
  rw [← hv1] at sav exL2 hcv
  have hRv1 : v1.regs r = (2 : ℚ) ^ ((d : ℤ) * (y0 + k2)) := (sav.regs r (hTB r hr)).trans hRv
  have hWv1 : v1.regs w = (2 : ℚ) ^ ((a : ℤ) * (y0 + k2)) := (sav.regs w (hTB w hw)).trans hWv
  have hfinal : L / (d : ℤ) = y0 + k2 := by
    have hqx := hxval v hFv
    simp only [e2, ev_fl, ev_div, ev_mul, ev_c, ev_r, hRv, hqx, two_pow_mul_zpow] at hle2
    have h1 : ⌊q / (2 : ℚ) ^ ((d : ℤ) * (y0 + k2 + 1))⌋ ≤ 0 := by exact_mod_cast hle2
    have h2 : q / (2 : ℚ) ^ ((d : ℤ) * (y0 + k2 + 1)) < 1 := by
      have := Int.lt_floor_add_one (q / (2 : ℚ) ^ ((d : ℤ) * (y0 + k2 + 1)))
      have h3 : (⌊q / (2 : ℚ) ^ ((d : ℤ) * (y0 + k2 + 1))⌋ : ℚ) ≤ 0 := by exact_mod_cast h1
      linarith
    rw [div_lt_one (by positivity)] at h2
    have h4 : L < (d : ℤ) * (y0 + k2 + 1) := (zpow_two_lt_iff _ _).mp (lt_of_le_of_lt hlog1 h2)
    exact ediv_eq_of_bounds d hd _ L hkv h4
  refine ⟨v1, .seq ex1 (.seq ex2 (.seq exL1 exL2)), ?_, ?_,
    hv1 ▸ FrR2_cond r w _ he2 inp ω s v hFv, ?_⟩
  · rw [hRv1]; unfold dRoundQ; rw [← hL, hfinal]
  · rw [hWv1]; unfold wQ; rw [← hL, hfinal]
  · have hk2' : k2 ≤ 2 * B := by omega
    have := aux_dw B P k1 k2 Bd W hP (by omega) hk2' hW hBd
    omega

end RamKit

end

-- ===== Solutions.Work.RamRound2 =====
section
open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM CMProof LqProof

namespace RamKit

def rB2 (a d : ℕ) : St :=
  .seq (sSet 22 (.ld (addrE 8 0 20))) (.seq (rpowDW a d 22 23 24)
    (.seq (sStore (addrE 8 3 20) (.r 24)) (sStore (addrE 8 4 20) (.r 23))))

def roundAll2 (a d : ℕ) : St := sFor 20 10 (rB2 a d)

theorem rr2_absP (P L D : ℤ) (h1 : P ≤ L) (h2 : L < P + D) (hD : 0 ≤ D) :
    P.natAbs ≤ L.natAbs + D.natAbs := by
  omega

theorem ratSize_dRoundQ_le (d : ℕ) (hd : 1 ≤ d) (q : ℚ) (hq : 0 < q) :
    ratSize (dRoundQ d q) ≤ ratSize q + d + 3 := by
  unfold dRoundQ
  rw [ratSize_two_zpow]
  have hL := log_natAbs_le q hq
  obtain ⟨L, hLe⟩ : ∃ L, L = Int.log 2 q := ⟨_, rfl⟩
  rw [← hLe] at hL ⊢
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have h1 : (d : ℤ) * (L / d) ≤ L := Int.mul_ediv_self_le (by omega)
  have h2 : L < (d : ℤ) * (L / d) + d := by
    have := Int.emod_lt_of_pos L hd'
    have := Int.mul_ediv_add_emod L d
    linarith
  obtain ⟨P, hP⟩ : ∃ P, P = (d : ℤ) * (L / d) := ⟨_, rfl⟩
  rw [← hP] at h1 h2 ⊢
  have := rr2_absP P L d h1 h2 (by omega)
  rw [Int.natAbs_natCast] at this
  omega

theorem ratSize_wQ_le (a d : ℕ) (hd : 1 ≤ d) (q : ℚ) (hq : 0 < q) :
    ratSize (wQ a d q) ≤ a * (ratSize q + 1) + 3 := by
  unfold wQ
  rw [ratSize_two_zpow, Int.natAbs_mul, Int.natAbs_natCast]
  have hL := log_natAbs_le q hq
  have he := Int.natAbs_ediv_le_natAbs (Int.log 2 q) (d : ℤ)
  have : a * (Int.log 2 q / (d : ℤ)).natAbs ≤ a * (ratSize q + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

theorem roundAll2_cost_aux (B N c0 Bd W : ℕ) (hN : N ≤ B) (hW : W = 8 * (B + 1) ^ 2 + 20)
    (hBd : Bd = 100000 * (B + 1) ^ 3 + 100 * W + 200) :
    c0 + N * (Bd + 4 * Nat.size N + 26) + 3 * Nat.size N + 11 ≤ c0 + 200000 * (B + 1) ^ 4 := by
  have hs := size_le_self N
  obtain ⟨X, hX⟩ : ∃ X, X = B + 1 := ⟨_, rfl⟩
  rw [← hX] at hW hBd ⊢
  have hX1 : 1 ≤ X := by omega
  have hXX : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) _
  have hX23 : X ^ 2 ≤ X ^ 3 := Nat.pow_le_pow_right hX1 (by norm_num)
  have hX34 : X ^ 3 ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by norm_num)
  have hY : X ^ 4 = X * X ^ 3 := by ring
  have e2 : Bd + 4 * Nat.size N + 26 ≤ 104000 * X ^ 3 := by subst hBd hW; omega
  have e3 : N * (Bd + 4 * Nat.size N + 26) ≤ 104000 * (X * X ^ 3) :=
    (Nat.mul_le_mul (show N ≤ X by omega) e2).trans (le_of_eq (by ring))
  rw [hY] at hX34 ⊢
  omega

theorem rr2_sq_bound (a B : ℕ) (haB : a ≤ B) (r : ℕ) (hr : r ≤ B) :
    a * (r + 1) + 3 ≤ 8 * (B + 1) ^ 2 + 20 := by
  have := Nat.mul_le_mul haB (show r + 1 ≤ B + 1 by omega)
  have : B * (B + 1) ≤ (B + 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem rr2_lin_bound (B : ℕ) : 8 * B + 20 ≤ 8 * (B + 1) ^ 2 + 20 := by
  have : B ≤ (B + 1) ^ 2 := by
    rw [sq]; exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  omega

theorem roundAll2_spec (inp : List Bool) (ω : ℕ → Bool) (a d m B : ℕ) (hd : 1 ≤ d) (hda : d ≤ a)
    (haB : a ≤ B) (b : ℕ → ℚ) (s : State)
    (hm : s.regs 10 = m) (hmB : m ≤ B) (hb : ∀ i < m, s.mem ((8 * i : ℕ) : ℤ) = b i)
    (hbpos : ∀ i < m, 0 < b i) (hbB : ∀ i < m, ratSize (b i) ≤ B) (hh : s.halted = false) :
    ∃ s', Exec inp ω (roundAll2 a d) s s' ∧
      (∀ i < m, s'.mem ((8 * i + 3 : ℕ) : ℤ) = wQ a d (b i)) ∧
      (∀ i < m, s'.mem ((8 * i + 4 : ℕ) : ℤ) = dRoundQ d (b i)) ∧
      (∀ z : ℤ, (∀ i < m, z ≠ ((8 * i + 3 : ℕ) : ℤ) ∧ z ≠ ((8 * i + 4 : ℕ) : ℤ)) →
        s'.mem z = s.mem z) ∧
      (∀ r < 1000, r ≠ 20 → r ≠ 22 → r ≠ 23 → r ≠ 24 → s'.regs r = s.regs r) ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 200000 * (B + 1) ^ 4 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  obtain ⟨W, hW⟩ : ∃ W, W = 8 * (B + 1) ^ 2 + 20 := ⟨_, rfl⟩
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = 100000 * (B + 1) ^ 3 + 100 * W + 200 := ⟨_, rfl⟩
  have hWlin : 8 * B + 20 ≤ W := hW ▸ rr2_lin_bound B
  have hldwf : (Ex.ld (addrE 8 0 20)).wf TB := by simp (maxDischargeDepth := 8) [addrE, Ex.wf, hTB]
  have hawf : (addrE 8 3 20).wf TB := by simp (maxDischargeDepth := 8) [addrE, Ex.wf, hTB]
  have hawf4 : (addrE 8 4 20).wf TB := by simp (maxDischargeDepth := 8) [addrE, Ex.wf, hTB]
  have hvwf : (Ex.r 24).wf TB := by simp [Ex.wf, hTB]
  have hvwf4 : (Ex.r 23).wf TB := by simp [Ex.wf, hTB]
  have hcast : ∀ x y : ℕ, ((x : ℕ) : ℤ) = ((y : ℕ) : ℤ) → x = y := fun x y h => by exact_mod_cast h
  let J : ℕ → State → Prop := fun k t =>
    (∀ i < k, t.mem ((8 * i + 3 : ℕ) : ℤ) = wQ a d (b i)) ∧
    (∀ i < k, t.mem ((8 * i + 4 : ℕ) : ℤ) = dRoundQ d (b i)) ∧
    (∀ z : ℤ, (∀ i < k, z ≠ ((8 * i + 3 : ℕ) : ℤ) ∧ z ≠ ((8 * i + 4 : ℕ) : ℤ)) →
      t.mem z = s.mem z) ∧
    (∀ r < 1000, r ≠ 20 → r ≠ 22 → r ≠ 23 → r ≠ 24 → t.regs r = s.regs r) ∧
    t.inPos = s.inPos ∧ t.out = s.out ∧ t.coins = s.coins
  have hst : ∀ k, Stable 20 (J k) := by
    intro k t t' ⟨j1, j1', j2, j3, j4, j5, j6⟩ hr hm' hp ho hc
    exact ⟨fun i hi => hm' ▸ j1 i hi, fun i hi => hm' ▸ j1' i hi, fun z hz => hm' ▸ j2 z hz,
      fun r hr1 h20 h22 h23 h24 => (hr r hr1 h20).trans (j3 r hr1 h20 h22 h23 h24), hp.trans j4,
      ho.trans j5, hc.trans j6⟩
  have hbody : ∀ k < m, ∀ t, J k t → t.halted = false → t.regs 20 = k → t.regs 10 = m →
      ∃ t', Exec inp ω (rB2 a d) t t' ∧ J (k + 1) t' ∧ t'.regs 20 = k ∧ t'.regs 10 = m ∧
        t'.cost ≤ t.cost + Bd := by
    intro k hk t ⟨j1, j1', j2, j3, j4, j5, j6⟩ hht hik hmk
    have hbk := hbB k hk
    have hmem0 : t.mem ((8 * k + 0 : ℕ) : ℤ) = b k := by
      rw [j2 _ (fun i _ => ⟨fun h => by have := hcast _ _ h; omega,
        fun h => by have := hcast _ _ h; omega⟩)]
      exact hb k hk
    obtain ⟨lev, lsz⟩ := ld_addr t 8 0 20 k (b k) W hik (by norm_num) (by omega) hmem0 (by omega)
    -- step 1
    obtain ⟨_, v1, f1, m1, p1, o1, c1, l1, k1⟩ :=
      setS_spec inp ω 22 (.ld (addrE 8 0 20)) t hldwf (hTB 22 (by norm_num))
    obtain ⟨t1, ht1⟩ : ∃ t1, t1 = setS inp ω 22 (.ld (addrE 8 0 20)) t := ⟨_, rfl⟩
    rw [← ht1] at v1 f1 m1 p1 o1 c1 l1 k1
    have ex1 : Exec inp ω (sSet 22 (.ld (addrE 8 0 20))) t t1 :=
      ht1 ▸ exec_set 22 _ t hldwf (hTB 22 (by norm_num))
    -- step 2
    obtain ⟨t2, ex2, v2r, v2w, ⟨g2, m2, p2, o2, c2, l2⟩, k2⟩ :=
      rpowDW_spec inp ω a d 22 23 24 hd hda (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (b k) (hbpos k hk) B hbk haB t1
        (by rw [v1, lev]) (by rw [l1, hht])
    have i2 : t2.regs 20 = k := by
      rw [g2 20 (by norm_num) (by norm_num) (by norm_num),
        f1 20 (hTB 20 (by norm_num)) (by norm_num), hik]
    -- step 3
    obtain ⟨_, sr3, sm3, sp3, so3, sc3, sh3, scost3⟩ :=
      storeS_spec inp ω (addrE 8 3 20) (.r 24) t2 hawf hvwf
    obtain ⟨t3, ht3⟩ : ∃ t3, t3 = storeS inp ω (addrE 8 3 20) (.r 24) t2 := ⟨_, rfl⟩
    rw [← ht3] at sr3 sm3 sp3 so3 sc3 sh3 scost3
    have ex3 : Exec inp ω (sStore (addrE 8 3 20) (.r 24)) t2 t3 :=
      ht3 ▸ exec_store (inp := inp) (ω := ω) (addrE 8 3 20) (.r 24) t2 hawf hvwf
    have hav : (addrE 8 3 20).ev t2 = ((8 * k + 3 : ℕ) : ℚ) := addrE_ev _ _ _ _ k i2
    have i3 : t3.regs 20 = k := by rw [sr3 20 (hTB 20 (by norm_num)), i2]
    have r3 : t3.regs 23 = dRoundQ d (b k) := by rw [sr3 23 (hTB 23 (by norm_num)), v2r]
    -- step 4
    obtain ⟨_, sr4, sm4, sp4, so4, sc4, sh4, scost4⟩ :=
      storeS_spec inp ω (addrE 8 4 20) (.r 23) t3 hawf4 hvwf4
    obtain ⟨t4, ht4⟩ : ∃ t4, t4 = storeS inp ω (addrE 8 4 20) (.r 23) t3 := ⟨_, rfl⟩
    rw [← ht4] at sr4 sm4 sp4 so4 sc4 sh4 scost4
    have ex4 : Exec inp ω (sStore (addrE 8 4 20) (.r 23)) t3 t4 :=
      ht4 ▸ exec_store (inp := inp) (ω := ω) (addrE 8 4 20) (.r 23) t3 hawf4 hvwf4
    have hav4 : (addrE 8 4 20).ev t3 = ((8 * k + 4 : ℕ) : ℚ) := addrE_ev _ _ _ _ k i3
    have hmem4 : t4.mem = (t.mem.update ((8 * k + 3 : ℕ) : ℤ) (wQ a d (b k))).update
        ((8 * k + 4 : ℕ) : ℤ) (dRoundQ d (b k)) := by
      rw [sm4, hav4, floor_natCast_q, ev_r, r3, sm3, hav, floor_natCast_q, m2, m1, ev_r, v2w]
    have hregs : ∀ r < 1000, r ≠ 22 → r ≠ 23 → r ≠ 24 → t4.regs r = t.regs r := by
      intro r hr h22 h23 h24
      rw [sr4 r (hTB r hr), sr3 r (hTB r hr), g2 r hr h23 h24, f1 r (hTB r hr) h22]
    refine ⟨t4, .seq ex1 (.seq ex2 (.seq ex3 ex4)), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro i hi
      rw [hmem4, Finsupp.update_apply, if_neg (fun h => by have := hcast _ _ h; omega),
        Finsupp.update_apply]
      split_ifs with heq
      · rw [show i = k by have := hcast _ _ heq; omega]
      · exact j1 i (by
          rcases Nat.lt_or_ge i k with h | h
          · exact h
          · exfalso; have : i = k := by omega
            subst this; exact heq rfl)
    · intro i hi
      rw [hmem4, Finsupp.update_apply]
      split_ifs with heq
      · rw [show i = k by have := hcast _ _ heq; omega]
      · rw [Finsupp.update_apply, if_neg (fun h => by have := hcast _ _ h; omega)]
        exact j1' i (by
          rcases Nat.lt_or_ge i k with h | h
          · exact h
          · exfalso; have : i = k := by omega
            subst this; exact heq rfl)
    · intro z hz
      rw [hmem4, Finsupp.update_apply, if_neg (hz k (by omega)).2, Finsupp.update_apply,
        if_neg (hz k (by omega)).1]
      exact j2 z (fun i hi => hz i (by omega))
    · intro r hr h20 h22 h23 h24
      rw [hregs r hr h22 h23 h24]; exact j3 r hr h20 h22 h23 h24
    · rw [sp4, sp3, p2, p1, j4]
    · rw [so4, so3, o2, o1, j5]
    · rw [sc4, sc3, c2, c1, j6]
    · rw [hregs 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num), hik]
    · rw [hregs 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num), hmk]
    · -- cost
      have hc1 := Ex.cost_le _ t W lsz
      have hn1 : (Ex.ld (addrE 8 0 20)).nodes = 8 := rfl
      rw [hn1] at hc1
      obtain ⟨asz, aev⟩ := addr_sz t2 8 3 20 k W i2 (by norm_num) (by omega)
      have hc3 := Ex.cost_le _ t2 W asz
      have hn3 : (addrE 8 3 20).nodes = 7 := rfl
      rw [hn3] at hc3
      have hop := Ex.opCost_le (addrE 8 3 20) t2 ((addrE 8 3 20).cost t2)
      have hop24 : (Ex.r 24).opCost t2 ((Ex.r 24).cost t2) = 0 := rfl
      obtain ⟨asz4, aev4⟩ := addr_sz t3 8 4 20 k W i3 (by norm_num) (by omega)
      have hc4 := Ex.cost_le _ t3 W asz4
      have hn4 : (addrE 8 4 20).nodes = 7 := rfl
      rw [hn4] at hc4
      have hop4 := Ex.opCost_le (addrE 8 4 20) t3 ((addrE 8 4 20).cost t3)
      have hop23 : (Ex.r 23).opCost t3 ((Ex.r 23).cost t3) = 0 := rfl
      have hv24 : ratSize ((Ex.r 24).ev t2) ≤ W := by
        rw [ev_r, v2w]
        exact (ratSize_wQ_le a d hd (b k) (hbpos k hk)).trans (hW ▸ rr2_sq_bound a B haB _ hbk)
      have hv23 : ratSize ((Ex.r 23).ev t3) ≤ W := by
        rw [ev_r, r3]
        have := ratSize_dRoundQ_le d hd (b k) (hbpos k hk)
        omega
      rw [scost4, scost3]
      omega
  obtain ⟨s', ex, ⟨j1, j1', j2, j3, j4, j5, j6⟩, _, _, hcost⟩ :=
    for_spec 20 10 (by norm_num) (by norm_num) (by norm_num) m (rB2 a d) J Bd hst hbody s
      ⟨fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega), fun z _ => rfl,
        fun r _ _ _ _ _ => rfl, rfl, rfl, rfl⟩
      hh hm
  refine ⟨s', ex, j1, j1', j2, j3, j4, j5, j6, by rw [ex.halted, hh], ?_⟩
  exact hcost.trans (roundAll2_cost_aux B m s.cost Bd W hmB hW hBd)

end RamKit

end

-- ===== Solutions.Work.RamUpd2 =====
section
/-!
# Updating machine `i` and recomputing its expected load (`ℓq` version)

`updSt a d xr`: with `x = r[xr]`, writes `wQ a d x` to `8i+3` and `dRoundQ d x` to `8i+4`
(`i = r101`), using `r135`, `r136` as scratch. `qLUSt a d tp xr` then runs `qLLoop2`.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM CMProof OnlineSelfishLB LqProof

namespace RamKit

def updSt (a d xr : ℕ) : St :=
  .seq (rpowDW a d xr 135 136)
    (.seq (sStore (addrE 8 3 101) (.r 136)) (sStore (addrE 8 4 101) (.r 135)))

def qLUSt (a d : ℕ) (tp : Bool) (xr : ℕ) : St := .seq (updSt a d xr) (qLLoop2 a d tp)

/-- Memory after updating machine `i`. -/
def updMem (M : ℤ →₀ ℚ) (i : ℕ) (w r : ℚ) : ℤ → ℚ := fun z =>
  if z = ((8 * i + 4 : ℕ) : ℤ) then r else if z = ((8 * i + 3 : ℕ) : ℤ) then w else M z

theorem updSt_spec (inp : List Bool) (ω : ℕ → Bool) (a d xr : ℕ) (hd : 1 ≤ d) (hda : d ≤ a)
    (hxr : xr < 1000) (hx1 : xr ≠ 135) (hx2 : xr ≠ 136) (i : ℕ) (x : ℚ) (hx : 0 < x) (B : ℕ)
    (hxB : ratSize x ≤ B) (haB : a ≤ B) (hwB : ratSize (wQ a d x) ≤ B)
    (hrB : ratSize (dRoundQ d x) ≤ B) (hiB : i ≤ B) (t : State) (h101 : t.regs 101 = i)
    (hxv : t.regs xr = x) (hh : t.halted = false) :
    ∃ t', Exec inp ω (updSt a d xr) t t' ∧
      (∀ z, t'.mem z = updMem t.mem i (wQ a d x) (dRoundQ d x) z) ∧
      (∀ k < 1000, k ≠ 135 → k ≠ 136 → t'.regs k = t.regs k) ∧ t'.inPos = t.inPos ∧
      t'.out = t.out ∧ t'.coins = t.coins ∧ t'.halted = false ∧
      t'.cost ≤ t.cost + (100000 * (B + 1) ^ 3 + 2 * (18 * (8 * B + 20) + 49)) := by
  have hTB : ∀ y < 1000, y < TB := fun y hy => by unfold TB; omega
  obtain ⟨t1, e1, v135, v136, ⟨f1, m1, p1, o1, c1, h1⟩, cost1⟩ :=
    rpowDW_spec inp ω a d xr 135 136 hd hda hxr (by norm_num) (by norm_num) hx1 hx2 (by norm_num)
      x hx B hxB haB t hxv hh
  obtain ⟨W, hW⟩ : ∃ W, W = 8 * B + 20 := ⟨_, rfl⟩
  have t1_101 : t1.regs 101 = i := by rw [f1 101 (by norm_num) (by norm_num) (by norm_num), h101]
  have wa : (addrE 8 3 101).wf TB := by simp (maxDischargeDepth := 8) [addrE, Ex.wf, hTB]
  have wa4 : (addrE 8 4 101).wf TB := by simp (maxDischargeDepth := 8) [addrE, Ex.wf, hTB]
  have wv : (Ex.r 136).wf TB := by simp [Ex.wf, hTB]
  have wv4 : (Ex.r 135).wf TB := by simp [Ex.wf, hTB]
  -- store W
  obtain ⟨aSz, aev⟩ := addr_SzLe t1 8 3 101 i W t1_101 (by norm_num) (by omega)
  have hav := addrE_ev 8 3 101 t1 i t1_101
  have c2 := store_cost_le inp ω (addrE 8 3 101) (.r 136) t1 wa wv W aSz
    (by rw [SzLe_r, v136]; omega) aev (by rw [ev_r, v136]; omega)
  obtain ⟨_, sr2, sm2, sp2, so2, sc2, sh2, _⟩ := storeS_spec inp ω (addrE 8 3 101) (.r 136) t1 wa wv
  rw [hav, floor_natCast_q, ev_r, v136] at sm2
  set t2 := storeS inp ω (addrE 8 3 101) (.r 136) t1 with ht2
  have nA : (addrE 8 3 101).nodes + (Ex.r 136).nodes = 8 := rfl
  rw [nA] at c2
  -- store R
  have t2_101 : t2.regs 101 = i := by rw [sr2 101 (hTB 101 (by norm_num)), t1_101]
  have t2_135 : t2.regs 135 = dRoundQ d x := by rw [sr2 135 (hTB 135 (by norm_num)), v135]
  obtain ⟨aSz4, aev4⟩ := addr_SzLe t2 8 4 101 i W t2_101 (by norm_num) (by omega)
  have hav4 := addrE_ev 8 4 101 t2 i t2_101
  have c3 := store_cost_le inp ω (addrE 8 4 101) (.r 135) t2 wa4 wv4 W aSz4
    (by rw [SzLe_r, t2_135]; omega) aev4 (by rw [ev_r, t2_135]; omega)
  obtain ⟨_, sr3, sm3, sp3, so3, sc3, sh3, _⟩ := storeS_spec inp ω (addrE 8 4 101) (.r 135) t2 wa4 wv4
  rw [hav4, floor_natCast_q, ev_r, t2_135] at sm3
  set t3 := storeS inp ω (addrE 8 4 101) (.r 135) t2 with ht3
  have nA4 : (addrE 8 4 101).nodes + (Ex.r 135).nodes = 8 := rfl
  rw [nA4] at c3
  refine ⟨t3, Exec.seq e1 (Exec.seq (exec_store _ _ t1 wa wv) (exec_store _ _ t2 wa4 wv4)),
    fun z => ?_, fun k hk a1 a2 => ?_, by rw [sp3, sp2, p1], by rw [so3, so2, o1],
    by rw [sc3, sc2, c1], by rw [sh3, sh2, h1], ?_⟩
  · rw [sm3, sm2, m1]
    unfold updMem
    by_cases h4 : z = ((8 * i + 4 : ℕ) : ℤ)
    · rw [Finsupp.update_apply, if_pos h4, if_pos h4]
    · rw [Finsupp.update_apply, if_neg h4, if_neg h4, Finsupp.update_apply]
  · rw [sr3 k (hTB k hk), sr2 k (hTB k hk), f1 k hk a1 a2]
  · rw [← hW]; omega

/-- The rounded speed / weight vectors with machine `i` reporting `x`. -/
def bUpd {m : ℕ} (b : Fin m → ℚ) (i : ℕ) (x : ℚ) : Fin m → ℚ := fun k => if k.val = i then x else b k

theorem RN_bUpd {m : ℕ} (d : ℕ) (b : Fin m → ℚ) (i : ℕ) (hi : i < m) (x : ℚ) :
    LqProof.RN d (bUpd b i x) = sbUpd (LqProof.RN d b) i (dRoundQ d x) := by
  funext k
  unfold LqProof.RN sbUpd bUpd extN
  by_cases hk : k = i
  · subst hk; simp [hi]
  · rw [if_neg hk]
    by_cases hkm : k < m
    · simp [hkm, hk]
    · simp [hkm]

theorem WN_bUpd {m : ℕ} (a d : ℕ) (b : Fin m → ℚ) (i : ℕ) (hi : i < m) (x : ℚ) :
    WN a d (bUpd b i x) = sbUpd (WN a d b) i (wQ a d x) := by
  funext k
  unfold WN sbUpd bUpd extN
  by_cases hk : k = i
  · subst hk; simp [hi]
  · rw [if_neg hk]
    by_cases hkm : k < m
    · simp [hkm, hk]
    · simp [hkm]

theorem qLU_self {m : ℕ} (a d : ℕ) (top : Bool) (b : Fin m → ℚ) (P : ℕ → ℚ) (n i : ℕ) :
    qLU a d m top b P n i (extN b i) = qLL a d m top (LqProof.RN d b) (WN a d b) P n i := by
  unfold qLU
  have e1 : sbUpd (LqProof.RN d b) i (dRoundQ d (extN b i)) = LqProof.RN d b := by
    funext k; unfold sbUpd LqProof.RN; split_ifs with h
    · subst h; rfl
    · rfl
  have e2 : sbUpd (WN a d b) i (wQ a d (extN b i)) = WN a d b := by
    funext k; unfold sbUpd WN; split_ifs with h
    · subst h; rfl
    · rfl
  rw [e1, e2]

theorem wr_size (a d : ℕ) (hd : 1 ≤ d) (hda : d ≤ a) (x : ℚ) (hx : 0 < x) (S B : ℕ)
    (hxS : ratSize x + 4 ≤ S) (h : (a + 1) * S ≤ B) :
    ratSize (wQ a d x) ≤ B ∧ ratSize (dRoundQ d x) ≤ B := by
  have h1 := ratSize_wQ_le a d hd x hx
  have h2 := ratSize_dRoundQ_le d hd x hx
  have h3 : a * (ratSize x + 1) ≤ a * S := Nat.mul_le_mul_left a (by omega)
  have e : (a + 1) * S = a * S + S := by ring
  have h4 : a ≤ a * S := Nat.le_mul_of_pos_right a (by omega)
  omega

theorem qLU_cost_aux (B : ℕ) :
    10000000000 * (B + 3) ^ 9 + (100000 * (B + 1) ^ 3 + 2 * (18 * (8 * B + 20) + 49)) ≤
      20000000000 * (B + 3) ^ 9 := by
  obtain ⟨X, hX⟩ : ∃ X, X = B + 3 := ⟨_, rfl⟩
  have h1 : (B + 1) ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : X ^ 3 ≤ X ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : X ≤ X ^ 9 := Nat.le_self_pow (by norm_num) X
  rw [← hX]; omega

theorem qLUSt_spec (inp : List Bool) (ω : ℕ → Bool) (a d : ℕ) (tp : Bool) (xr : ℕ) (hd : 1 ≤ d)
    (hda : d ≤ a) (hxr : xr < 1000) (hx1 : xr ≠ 135) (hx2 : xr ≠ 136) (m n i B : ℕ)
    (b : Fin m → ℚ) (hb : ∀ k, 0 < b k) (p : Fin n → ℚ) (hp : ∀ l, 0 < p l) (x : ℚ) (hx : 0 < x)
    (t : State) (h10 : t.regs 10 = m) (hm1 : 1 ≤ m) (hmB : m ≤ B) (h100 : t.regs 100 = n)
    (hnB : n ≤ B) (h101 : t.regs 101 = i) (hi : i < m) (h14 : t.regs 14 = (numGroups m : ℚ))
    (hxv : t.regs xr = x)
    (hP : ∀ l < n, t.mem ((8 * l + 1 : ℕ) : ℤ) = seqN p l)
    (hWm : ∀ k < m, k ≠ i → t.mem ((8 * k + 3 : ℕ) : ℤ) = WN a d b k)
    (hRm : ∀ k < m, k ≠ i → t.mem ((8 * k + 4 : ℕ) : ℤ) = LqProof.RN d b k)
    (hWB : ∀ k < m, ratSize (WN a d b k) ≤ B) (hRB : ∀ k < m, ratSize (LqProof.RN d b k) ≤ B)
    (hxB : ratSize x ≤ B) (hwB : ratSize (wQ a d x) ≤ B) (hrB : ratSize (dRoundQ d x) ≤ B)
    (haB : a ≤ B) (hpB : ∀ l, ratSize (p l) ≤ B) (hh : t.halted = false) :
    ∃ t', Exec inp ω (qLUSt a d tp xr) t t' ∧ t'.regs 110 = qLU a d m tp b (seqN p) n i x ∧
      ratSize (qLU a d m tp b (seqN p) n i x) ≤ 2 * (B * (2 * (B * B) + 2 * B + 3)) + 3 ∧
      (∀ y < 1000, qlKeep y → y ≠ 135 → y ≠ 136 → t'.regs y = t.regs y) ∧
      (∀ z, t'.mem z = updMem t.mem i (wQ a d x) (dRoundQ d x) z) ∧
      t'.inPos = t.inPos ∧ t'.out = t.out ∧ t'.coins = t.coins ∧ t'.halted = false ∧
      t'.cost ≤ t.cost + 20000000000 * (B + 3) ^ 9 := by
  obtain ⟨t1, e1, m1, f1, p1, o1, c1, h1, cost1⟩ :=
    updSt_spec inp ω a d xr hd hda hxr hx1 hx2 i x hx B hxB haB hwB hrB (by omega) t h101 hxv hh
  obtain ⟨hK1, hKm⟩ := numGroups_le m hm1
  set b' := bUpd b i x with hb'
  have hb'pos : ∀ k, 0 < b' k := by
    intro k; simp only [hb', bUpd]; split_ifs
    · exact hx
    · exact hb k
  have eR := RN_bUpd d b i hi x
  have eW := WN_bUpd a d b i hi x
  have hPpos : ∀ l < n, 0 < seqN p l := by
    intro l hl; simp only [seqN, dif_pos hl]; exact hp _
  have hRpos : ∀ k < m, 0 < LqProof.RN d b' k := fun k _ => RN_pos d b' k
  have htop : 0 < pmax (LqProof.RN d b') m := by
    have := le_pmax (LqProof.RN d b') m 0 (by omega); linarith [RN_pos d b' 0]
  have hmem : ∀ k < m, t1.mem ((8 * k + 3 : ℕ) : ℤ) = WN a d b' k ∧
      t1.mem ((8 * k + 4 : ℕ) : ℤ) = LqProof.RN d b' k := by
    intro k hk
    rw [m1, m1, eW, eR]
    unfold updMem sbUpd
    by_cases hki : k = i
    · subst hki; simp
    · have n1 : ((8 * k + 3 : ℕ) : ℤ) ≠ ((8 * i + 4 : ℕ) : ℤ) := by omega
      have n2 : ((8 * k + 3 : ℕ) : ℤ) ≠ ((8 * i + 3 : ℕ) : ℤ) := by omega
      have n3 : ((8 * k + 4 : ℕ) : ℤ) ≠ ((8 * i + 4 : ℕ) : ℤ) := by omega
      have n4 : ((8 * k + 4 : ℕ) : ℤ) ≠ ((8 * i + 3 : ℕ) : ℤ) := by omega
      rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg hki, if_neg hki]
      exact ⟨hWm k hk hki, hRm k hk hki⟩
  obtain ⟨t2, e2, v2, sz2, f2, m2, p2, o2, co2, hh2, cost2⟩ :=
    qLLoop2_spec inp ω a d tp m n i (numGroups m) B (LqProof.RN d b') (WN a d b') (seqN p) t1
      (by rw [f1 10 (by norm_num) (by norm_num) (by norm_num), h10]) hm1 hmB
      (by rw [f1 100 (by norm_num) (by norm_num) (by norm_num), h100]) hnB
      (by rw [f1 101 (by norm_num) (by norm_num) (by norm_num), h101]) hi
      (by rw [f1 14 (by norm_num) (by norm_num) (by norm_num), h14]) rfl hK1 (by omega) haB
      (by omega)
      (fun l hl => by
        rw [m1]; unfold updMem
        rw [if_neg (by omega), if_neg (by omega)]; exact hP l hl)
      hPpos (fun l hl => by simp only [seqN, dif_pos hl]; exact hpB _)
      (fun k hk => (hmem k hk).1)
      (fun k hk => by rw [eW]; unfold sbUpd; split_ifs; exacts [hwB, hWB k hk])
      (fun k hk => (hmem k hk).2) hRpos
      (fun k hk => by rw [eR]; unfold sbUpd; split_ifs; exacts [hrB, hRB k hk])
      (fun j _ hj => hZL (by omega) a d hd hda _ (LqProof.RN d b') (WN a d b') (seqN p) (roundOf_d d b' hb'pos)
        (wOf_d a d hd b' hb'pos) (fun k _ => (WN_pos a d b' k).le) j
        (fun l hl => hPpos l (by omega)) htop hj)
      (by rw [h1])
  have hq : qLL a d m tp (LqProof.RN d b') (WN a d b') (seqN p) n i = qLU a d m tp b (seqN p) n i x := by
    unfold qLU; rw [eR, eW]
  rw [hq] at v2 sz2
  refine ⟨t2, Exec.seq e1 e2, v2, sz2, fun y hy hk a1 a2 => by rw [f2 y hy hk, f1 y hy a1 a2],
    fun z => by rw [m2, m1], by rw [p2, p1], by rw [o2, o1], by rw [co2, c1], hh2, ?_⟩
  have := qLU_cost_aux B
  omega

end RamKit

end

-- ===== Solutions.Work.RamPaySum2 =====
section
/-!
# The threshold sums of the `ℓq` payment formula

`sumA2` / `sumB2` accumulate in `r125` the sums `accA2` / `accB2` over `k < c` (`c = r122`): the
`k`-th term runs `qLUSt` with machine `i = r101` reporting `x = 2^{-(k+1)}` (resp. `2^k`), which
writes its weight and rounded speed into slots `8i+3`, `8i+4`. Scratch: `r124` (`2^k`), `r126`,
`r127` (loop index), `r129` (`x` in case A), `r135`, `r136`.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM CMProof OnlineSelfishLB LqProof

namespace RamKit

def psBodyA2 (a d : ℕ) (tp : Bool) : St :=
  .seq (sSet 129 (.div (.c 1) (.add (.r 124) (.r 124))))
  (.seq (qLUSt a d tp 129)
  (.seq (sSet 126 (.add (.r 124) (.r 124)))
  (.seq (sIf (.sub xE (.add (.r 124) (.r 124))) (sSet 126 xE) (.code []))
  (.seq (sSet 125 (.add (.r 125) (.mul (.r 110) (.sub (.r 126) (.r 124)))))
  (sSet 124 (.add (.r 124) (.r 124)))))))
def sumA2 (a d : ℕ) (tp : Bool) : St :=
  .seq (sSet 125 (.c 0)) (.seq (sSet 124 (.c 1)) (sFor 127 122 (psBodyA2 a d tp)))
def psBodyB2 (a d : ℕ) (tp : Bool) : St :=
  .seq (qLUSt a d tp 124)
  (.seq (sSet 126 xE)
  (.seq (sIf (.sub xE (.div (.c 1) (.add (.r 124) (.r 124))))
      (sSet 126 (.div (.c 1) (.add (.r 124) (.r 124)))) (.code []))
  (.seq (sSet 125 (.add (.r 125) (.mul (.r 110) (.sub (.div (.c 1) (.r 124)) (.r 126)))))
  (sSet 124 (.add (.r 124) (.r 124))))))
def sumB2 (a d : ℕ) (tp : Bool) : St :=
  .seq (sSet 125 (.c 0)) (.seq (sSet 124 (.c 1)) (sFor 127 122 (psBodyB2 a d tp)))
def psKeep2 (x : ℕ) : Prop := qlKeep x ∧ (x < 124 ∨ 127 < x) ∧ x ≠ 129 ∧ x ≠ 135 ∧ x ≠ 136

noncomputable def accA2 (a d : ℕ) (tp : Bool) (m n : ℕ) (b : Fin m → ℚ) (p : Fin n → ℚ) (i c : ℕ) : ℚ :=
  ∑ k ∈ Finset.range c, qLU a d m tp b (seqN p) n i (1 / (2 * 2 ^ k)) *
    ((if 1 / extN b i ≤ 2 * 2 ^ k then 1 / extN b i else 2 * 2 ^ k) - 2 ^ k)
noncomputable def accB2 (a d : ℕ) (tp : Bool) (m n : ℕ) (b : Fin m → ℚ) (p : Fin n → ℚ) (i c : ℕ) : ℚ :=
  ∑ k ∈ Finset.range c, qLU a d m tp b (seqN p) n i (2 ^ k) *
    (1 / 2 ^ k - (if 1 / extN b i ≤ 1 / (2 * 2 ^ k) then 1 / (2 * 2 ^ k) else 1 / extN b i))

theorem xA_size (k c : ℕ) (hk : k < c) : ratSize ((1 : ℚ) / (2 * 2 ^ k)) + 4 ≤ c + 8 := by
  rw [← PayMath.zpow_neg_succ, ratSize_two_zpow]; omega

theorem xB_size (k c : ℕ) (hk : k < c) : ratSize ((2 : ℚ) ^ k) + 4 ≤ c + 8 := by
  rw [ratSize_two_pow]; omega

theorem ps2_cost_aux (B c W Bd : ℕ) (hcB : c + 6 ≤ B)
    (hW : W = 2 * (psAcc B + (2 * (B * (2 * (B * B) + 2 * B + 3)) + 3 + 4 * B + 12)) + 10 * B + 20)
    (hBd : Bd = 20000000000 * (B + 3) ^ 9 + 66 * (2 * W + 6)) :
    2 * (2 * W + 6) + (c * (Bd + 4 * Nat.size c + 26) + 3 * Nat.size c + 11) ≤
      30000000000 * (B + 3) ^ 10 := by
  have hs : Nat.size c ≤ c := size_le_self c
  obtain ⟨X, hX⟩ : ∃ X, X = B + 3 := ⟨_, rfl⟩
  have hW16 : W ≤ 16 * X ^ 4 := by
    have e : W = 16 * (B * B * B * B) + 24 * (B * B * B) + 48 * (B * B) + 90 * B + 56 := by
      rw [hW]; unfold psAcc; ring
    have e4 : X ^ 4 = B * B * B * B + 12 * (B * B * B) + 54 * (B * B) + 108 * B + 81 := by
      rw [hX]; ring
    omega
  obtain ⟨Y4, hY4⟩ : ∃ Y, Y = X ^ 4 := ⟨_, rfl⟩
  obtain ⟨Y9, hY9⟩ : ∃ Y, Y = X ^ 9 := ⟨_, rfl⟩
  obtain ⟨Y10, hY10⟩ : ∃ Y, Y = X ^ 10 := ⟨_, rfl⟩
  have hX1 : 3 ≤ X := by omega
  have h81 : 81 ≤ Y4 := by
    rw [hY4]; have := Nat.pow_le_pow_left hX1 4; norm_num at this; exact this
  have h49 : Y4 ≤ Y9 := by rw [hY4, hY9]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have hXY9 : X ≤ Y9 := by rw [hY9]; exact Nat.le_self_pow (by norm_num) X
  have hXY10 : X ≤ Y10 := by rw [hY10]; exact Nat.le_self_pow (by norm_num) X
  have h910 : Y9 ≤ Y10 := by rw [hY9, hY10]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have hBd' : Bd + 4 * Nat.size c + 26 ≤ 20000002300 * Y9 := by
    rw [hBd, ← hX, ← hY9]; omega
  have e1 : c * (Bd + 4 * Nat.size c + 26) ≤ X * (20000002300 * Y9) := Nat.mul_le_mul (by omega) hBd'
  have e2 : X * (20000002300 * Y9) = 20000002300 * Y10 := by rw [hY9, hY10]; ring
  have hgoal : 30000000000 * (B + 3) ^ 10 = 30000000000 * Y10 := by rw [hY10, hX]
  rw [hgoal]
  omega

theorem sumA2_spec (inp : List Bool) (ω : ℕ → Bool) (a d : ℕ) (tp : Bool) (hd : 1 ≤ d) (hda : d ≤ a)
    (m n i c B : ℕ) (b : Fin m → ℚ)
    (hb : ∀ k, 0 < b k) (p : Fin n → ℚ) (hp : ∀ l, 0 < p l) (s : State)
    (h10 : s.regs 10 = m) (hm1 : 1 ≤ m) (h100 : s.regs 100 = n) (h101 : s.regs 101 = i)
    (hi : i < m) (h14 : s.regs 14 = (numGroups m : ℚ)) (h122 : s.regs 122 = c)
    (hP : ∀ l < n, s.mem ((8 * l + 1 : ℕ) : ℤ) = seqN p l)
    (hWm : ∀ k < m, k ≠ i → s.mem ((8 * k + 3 : ℕ) : ℤ) = WN a d b k)
    (hRm : ∀ k < m, k ≠ i → s.mem ((8 * k + 4 : ℕ) : ℤ) = LqProof.RN d b k)
    (hbm : s.mem ((8 * i : ℕ) : ℤ) = extN b i)
    (hmB : m ≤ B) (hnB : n ≤ B) (hcB : c + 6 ≤ B) (hacB : (a + 1) * (c + 8) ≤ B)
    (hWB : ∀ k < m, ratSize (WN a d b k) ≤ B) (hRB : ∀ k < m, ratSize (LqProof.RN d b k) ≤ B)
    (hpB : ∀ l, ratSize (p l) ≤ B) (hbB : ratSize (extN b i) ≤ B) (hh : s.halted = false) :
    ∃ s', Exec inp ω (sumA2 a d tp) s s' ∧ s'.regs 125 = accA2 a d tp m n b p i c ∧
      ratSize (accA2 a d tp m n b p i c) ≤ psAcc B ∧
      (∀ x < 1000, psKeep2 x → s'.regs x = s.regs x) ∧
      (∀ z : ℤ, z ≠ ((8 * i + 3 : ℕ) : ℤ) → z ≠ ((8 * i + 4 : ℕ) : ℤ) → s'.mem z = s.mem z) ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 30000000000 * (B + 3) ^ 10 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  obtain ⟨QL, hQL⟩ : ∃ Q, Q = 2 * (B * (2 * (B * B) + 2 * B + 3)) + 3 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = QL + 4 * B + 12 := ⟨_, rfl⟩
  have hAC : psAcc B = 2 * (B * T) + 3 := by
    unfold psAcc; rw [hT, hQL]; ring
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * (psAcc B + T) + 10 * B + 20 := ⟨_, rfl⟩
  have hx : ratSize (1 / extN b i) ≤ B + 3 := by
    have := ratSize_div_le 1 (extN b i); rw [ratSize_one'] at this; omega
  have hpw : ∀ k, k < c → ratSize ((2 : ℚ) ^ k) ≤ B ∧ ratSize ((2 : ℚ) ^ k + 2 ^ k) ≤ B ∧
      ratSize ((2 : ℚ) * 2 ^ k) ≤ B := by
    intro k hk
    have e : (2 : ℚ) ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
    have e2 : (2 : ℚ) * 2 ^ k = 2 ^ (k + 1) := by ring
    rw [e, e2, ratSize_two_pow, ratSize_two_pow]; omega
  have haB : a ≤ B := by
    have : a + 1 ≤ (a + 1) * (c + 8) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hqL : ∀ v : ℚ, ratSize (wQ a d v) ≤ B → ratSize (qLU a d m tp b (seqN p) n i v) ≤ QL := by
    intro v hv
    rw [hQL]
    exact qLL_size a d m n B tp _ _ _ i hmB hnB
      (fun l hl => by simp only [seqN, dif_pos hl]; exact hpB _)
      (fun k hk => by unfold sbUpd; split_ifs; exacts [hv, hWB k hk]) hi n le_rfl
  have hterm : ∀ k < c, ratSize (qLU a d m tp b (seqN p) n i (1 / (2 * 2 ^ k)) *
      ((if 1 / extN b i ≤ 2 * 2 ^ k then 1 / extN b i else 2 * 2 ^ k) - 2 ^ k)) ≤ T := by
    intro k hk
    obtain ⟨h1, -, h3⟩ := hpw k hk
    have hv : ratSize ((1 : ℚ) / (2 * 2 ^ k)) ≤ B := by
      have e2 : (2 : ℚ) * 2 ^ k = 2 ^ (k + 1) := by ring
      have := ratSize_div_le 1 ((2 : ℚ) ^ (k + 1))
      rw [ratSize_one', ratSize_two_pow] at this; rw [e2]; omega
    have hq := hqL _ (wr_size a d hd hda _ (by positivity) (c + 8) B (xA_size k c hk) hacB).1
    have hM : ratSize (if 1 / extN b i ≤ 2 * 2 ^ k then 1 / extN b i else (2 : ℚ) * 2 ^ k) ≤ B + 3 := by
      split_ifs <;> omega
    have := ratSize_sub_le (if 1 / extN b i ≤ 2 * 2 ^ k then 1 / extN b i else (2 : ℚ) * 2 ^ k) (2 ^ k)
    have := ratSize_mul_le (qLU a d m tp b (seqN p) n i (1 / (2 * 2 ^ k)))
      ((if 1 / extN b i ≤ 2 * 2 ^ k then 1 / extN b i else 2 * 2 ^ k) - 2 ^ k)
    omega
  have hacc : ∀ k ≤ c, ratSize (accA2 a d tp m n b p i k) ≤ psAcc B := by
    intro k hk
    have := psum_size _ k T (fun j hj => hterm j (by omega))
    have : k * T ≤ B * T := Nat.mul_le_mul_right _ (by omega)
    unfold accA2; omega
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = 20000000000 * (B + 3) ^ 9 + 66 * (2 * W + 6) := ⟨_, rfl⟩
  let J : ℕ → State → Prop := fun k t =>
    t.regs 124 = (2 : ℚ) ^ k ∧ t.regs 125 = accA2 a d tp m n b p i k ∧
    (∀ x < 1000, psKeep2 x → t.regs x = s.regs x) ∧
    (∀ z : ℤ, z ≠ ((8 * i + 3 : ℕ) : ℤ) → z ≠ ((8 * i + 4 : ℕ) : ℤ) → t.mem z = s.mem z) ∧
    t.inPos = s.inPos ∧ t.out = s.out ∧ t.coins = s.coins
  have hst : ∀ k, Stable 127 (J k) := by
    intro k a a' ⟨j1, j2, j3, j4, j5, j6, j7⟩ hr hm' hp' ho hc
    refine ⟨by rw [hr 124 (by norm_num) (by norm_num), j1],
      by rw [hr 125 (by norm_num) (by norm_num), j2], fun x hx hk => ?_,
      fun z hz hz4 => by rw [hm', j4 z hz hz4], by rw [hp', j5], by rw [ho, j6], by rw [hc, j7]⟩
    have : x ≠ 127 := by rintro rfl; exact absurd hk.2.1 (by norm_num)
    rw [hr x hx this, j3 x hx hk]
  have hbody : ∀ k < c, ∀ t, J k t → t.halted = false → t.regs 127 = k → t.regs 122 = c →
      ∃ t', Exec inp ω (psBodyA2 a d tp) t t' ∧ J (k + 1) t' ∧ t'.regs 127 = k ∧ t'.regs 122 = c ∧
        t'.cost ≤ t.cost + Bd := by
    intro k hk t ⟨j1, j2, j3, j4, j5, j6, j7⟩ hth h127 h122'
    have t10 : t.regs 10 = m := by
      rw [j3 10 (by norm_num) (by simp [psKeep2, qlKeep, jcKeep]), h10]
    have t14 : t.regs 14 = (numGroups m : ℚ) := by
      rw [j3 14 (by norm_num) (by simp [psKeep2, qlKeep, jcKeep]), h14]
    have t100 : t.regs 100 = n := by
      rw [j3 100 (by norm_num) (by simp [psKeep2, qlKeep, jcKeep]), h100]
    have t101 : t.regs 101 = i := by
      rw [j3 101 (by norm_num) (by simp [psKeep2, qlKeep, jcKeep]), h101]
    obtain ⟨hpk, hpp, h2p⟩ := hpw k hk
    have hiW : 8 * i + 3 + 8 + 2 ≤ W := by
      have : 0 ≤ psAcc B := Nat.zero_le _
      omega
    -- step 1: r129 := x
    have wv : (Ex.div (.c 1) (.add (.r 124) (.r 124))).wf TB := by
      simp (maxDischargeDepth := 8) [Ex.wf, hTB]
    have hvv : (Ex.div (.c 1) (.add (.r 124) (.r 124))).ev t = 1 / (2 * 2 ^ k) := by
      simp only [ev_div, ev_c, ev_add, ev_r, j1]
      rw [← two_mul]
    have hxs := xA_size k c hk
    have c1 := setS_cost_le inp ω 129 _ t wv (hTB 129 (by norm_num)) W
      (by simp only [SzLe_div, SzLe_add, SzLe_c, SzLe_r, ev_c, ev_add, ev_r, j1, ratSize_one']
          exact ⟨by omega, ⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩)
    obtain ⟨_, v1, sr1, sm1, sp1, so1, sc1, sh1, _⟩ :=
      setS_spec inp ω 129 _ t wv (hTB 129 (by norm_num))
    set t1 := setS inp ω 129 (.div (.c 1) (.add (.r 124) (.r 124))) t with ht1
    have nA : (Ex.div (.c 1) (.add (.r 124) (.r 124))).nodes = 7 := rfl
    rw [nA] at c1
    have t1r : ∀ x < 1000, x ≠ 129 → t1.regs x = t.regs x := fun x hx a => sr1 x (hTB x hx) a
    -- step 2: qLUSt
    obtain ⟨hwx, hrx⟩ := wr_size a d hd hda ((1 : ℚ) / (2 * 2 ^ k)) (by positivity) (c + 8) B hxs hacB
    obtain ⟨t2, e2, v110, hqsz, k2, m2, p2, o2, co2, hh2, c2⟩ :=
      qLUSt_spec inp ω a d tp 129 hd hda (by norm_num) (by norm_num) (by norm_num) m n i B b hb p hp
        ((1 : ℚ) / (2 * 2 ^ k)) (by positivity) t1
        (by rw [t1r 10 (by norm_num) (by norm_num), t10]) hm1 hmB
        (by rw [t1r 100 (by norm_num) (by norm_num), t100]) hnB
        (by rw [t1r 101 (by norm_num) (by norm_num), t101]) hi
        (by rw [t1r 14 (by norm_num) (by norm_num), t14]) (by rw [v1, hvv])
        (fun l hl => by rw [sm1, j4 _ (by omega) (by omega)]; exact hP l hl)
        (fun k' hk' hki => by rw [sm1, j4 _ (by omega) (by omega)]; exact hWm k' hk' hki)
        (fun k' hk' hki => by rw [sm1, j4 _ (by omega) (by omega)]; exact hRm k' hk' hki)
        hWB hRB (by omega) hwx hrx haB hpB (by rw [sh1, hth])
    rw [← hQL] at hqsz
    have mem2 : ∀ z : ℤ, z ≠ ((8 * i + 3 : ℕ) : ℤ) → z ≠ ((8 * i + 4 : ℕ) : ℤ) →
        t2.mem z = s.mem z := by
      intro z h3 h4; rw [m2 z]; unfold updMem; rw [if_neg h4, if_neg h3, sm1, j4 z h3 h4]
    have k2' : ∀ x < 1000, qlKeep x → x ≠ 129 → x ≠ 135 → x ≠ 136 → t2.regs x = t.regs x :=
      fun x hx hk a1 a2 a3 => by rw [k2 x hx hk a2 a3, t1r x hx a1]
    have t2_124 : t2.regs 124 = (2 : ℚ) ^ k := by
      rw [k2' 124 (by norm_num) (by simp [qlKeep, jcKeep]) (by norm_num) (by norm_num) (by norm_num), j1]
    have t2_125 : t2.regs 125 = accA2 a d tp m n b p i k := by
      rw [k2' 125 (by norm_num) (by simp [qlKeep, jcKeep]) (by norm_num) (by norm_num) (by norm_num), j2]
    have t2_101 : t2.regs 101 = i := by
      rw [k2' 101 (by norm_num) (by simp [qlKeep, jcKeep]) (by norm_num) (by norm_num) (by norm_num), t101]
    -- step 3
    have w3 : (Ex.add (.r 124) (.r 124)).wf TB := by simp (maxDischargeDepth := 8) [Ex.wf, hTB]
    obtain ⟨_, v3, r3, m3, p3, o3, co3, hh3, _⟩ := setS_spec inp ω 126 _ t2 w3 (hTB 126 (by norm_num))
    have c3 := setS_cost_le inp ω 126 _ t2 w3 (hTB 126 (by norm_num)) W
      (by simp only [SzLe_add, SzLe_r, ev_r, t2_124]; exact ⟨by omega, by omega, by omega, by omega⟩)
    set t3 := setS inp ω 126 (.add (.r 124) (.r 124)) t2 with ht3
    have nB : (Ex.add (.r 124) (.r 124)).nodes = 4 := rfl
    rw [nB] at c3
    have t3r : ∀ x < 1000, x ≠ 126 → t3.regs x = t2.regs x := fun x hx a => r3 x (hTB x hx) a
    -- step 4: r126 := min
    have wx : xE.wf TB := by simp (maxDischargeDepth := 8) [xE, addrE, Ex.wf, hTB]
    have we : (Ex.sub xE (.add (.r 124) (.r 124))).wf TB := by
      simp (maxDischargeDepth := 8) [xE, addrE, Ex.wf, hTB]
    obtain ⟨lb, lbz⟩ := ld_addr t3 8 0 101 i (extN b i) W
      (by rw [t3r 101 (by norm_num) (by norm_num), t2_101]) (by norm_num) (by omega)
      (by rw [m3, mem2 _ (by omega) (by omega)]; simpa using hbm) (by omega)
    have xev : xE.ev t3 = 1 / extN b i := by rw [xE, ev_div, ev_c, lb]
    have xsz : xE.SzLe t3 W := by
      rw [xE, SzLe_div]; exact ⟨by rw [SzLe_c, ratSize_one']; omega, lbz, by rw [ev_c, ratSize_one']; omega, by rw [lb]; omega⟩
    have t3_124 : t3.regs 124 = (2 : ℚ) ^ k := by rw [t3r 124 (by norm_num) (by norm_num), t2_124]
    have eev : (Ex.sub xE (.add (.r 124) (.r 124))).ev t3 = 1 / extN b i - (2 ^ k + 2 ^ k) := by
      rw [ev_sub, xev, ev_add, ev_r, t3_124]
    obtain ⟨t4, e4, v4, f4, m4, p4, o4, co4, hh4, c4⟩ := ifSet_spec inp ω
      (.sub xE (.add (.r 124) (.r 124))) xE 126 we wx (by norm_num) t3 (by rw [hh3, hh2]) W
      (by rw [SzLe_sub]
          exact ⟨xsz, by rw [SzLe_add, SzLe_r, ev_r, t3_124]; exact ⟨by omega, by omega, by omega, by omega⟩,
            by rw [xev]; omega, by rw [ev_add, ev_r, t3_124]; omega⟩)
      (by rw [eev]; have := ratSize_sub_le (1 / extN b i) (2 ^ k + 2 ^ k); omega) xsz
    have nC : (Ex.sub xE (.add (.r 124) (.r 124))).nodes + xE.nodes = 28 := rfl
    rw [nC] at c4
    have hM : t4.regs 126 = if 1 / extN b i ≤ 2 * 2 ^ k then 1 / extN b i else 2 * 2 ^ k := by
      rw [v4, eev, xev, ht3, v3, ev_add, ev_r, t2_124]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; linarith
      · exfalso; apply h1; linarith
      · ring
    have t4_124 : t4.regs 124 = (2 : ℚ) ^ k := by rw [f4 124 (by norm_num) (by norm_num), t3_124]
    have t4_125 : t4.regs 125 = accA2 a d tp m n b p i k := by
      rw [f4 125 (by norm_num) (by norm_num), t3r 125 (by norm_num) (by norm_num), t2_125]
    have t4_110 : t4.regs 110 = qLU a d m tp b (seqN p) n i (1 / (2 * 2 ^ k)) := by
      rw [f4 110 (by norm_num) (by norm_num), t3r 110 (by norm_num) (by norm_num), v110]
    -- step 5
    have w5 : (Ex.add (.r 125) (.mul (.r 110) (.sub (.r 126) (.r 124)))).wf TB := by
      simp (maxDischargeDepth := 8) [Ex.wf, hTB]
    have hMsz : ratSize (if 1 / extN b i ≤ 2 * 2 ^ k then 1 / extN b i else (2 : ℚ) * 2 ^ k) ≤ B + 3 := by
      split_ifs <;> omega
    have htk := hterm k hk
    have hak := hacc k hk.le
    have hsub := ratSize_sub_le (if 1 / extN b i ≤ 2 * 2 ^ k then 1 / extN b i else (2 : ℚ) * 2 ^ k)
      (2 ^ k)
    obtain ⟨_, v5, r5, m5, p5, o5, co5, hh5, _⟩ := setS_spec inp ω 125 _ t4 w5 (hTB 125 (by norm_num))
    have c5 := setS_cost_le inp ω 125 _ t4 w5 (hTB 125 (by norm_num)) W
      (by simp only [SzLe_add, SzLe_mul, SzLe_sub, SzLe_r, ev_r, ev_mul, ev_sub, t4_124, t4_125,
            t4_110, hM]
          refine ⟨by omega, ⟨by omega, ⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩,
            by omega, by omega⟩)
    set t5 := setS inp ω 125 (.add (.r 125) (.mul (.r 110) (.sub (.r 126) (.r 124)))) t4 with ht5
    have nD : (Ex.add (.r 125) (.mul (.r 110) (.sub (.r 126) (.r 124)))).nodes = 10 := rfl
    rw [nD] at c5
    have t5r : ∀ x < 1000, x ≠ 125 → t5.regs x = t4.regs x := fun x hx a => r5 x (hTB x hx) a
    have t5_124 : t5.regs 124 = (2 : ℚ) ^ k := by rw [t5r 124 (by norm_num) (by norm_num), t4_124]
    -- step 6
    obtain ⟨_, v6, r6, m6, p6, o6, co6, hh6, _⟩ := setS_spec inp ω 124 _ t5 w3 (hTB 124 (by norm_num))
    have c6 := setS_cost_le inp ω 124 _ t5 w3 (hTB 124 (by norm_num)) W
      (by simp only [SzLe_add, SzLe_r, ev_r, t5_124]; exact ⟨by omega, by omega, by omega, by omega⟩)
    set t6 := setS inp ω 124 (.add (.r 124) (.r 124)) t5 with ht6
    rw [nB] at c6
    have t6r : ∀ x < 1000, x ≠ 124 → t6.regs x = t5.regs x := fun x hx a => r6 x (hTB x hx) a
    have kept : ∀ x < 1000, qlKeep x → x ≠ 129 → x ≠ 135 → x ≠ 136 → x ≠ 124 → x ≠ 125 → x ≠ 126 →
        t6.regs x = t.regs x := by
      intro x hx hk b1 b2 b3 a1 a2 a3
      rw [t6r x hx a1, t5r x hx a2, f4 x hx a3, t3r x hx a3, k2' x hx hk b1 b2 b3]
    refine ⟨t6, Exec.seq (exec_set 129 _ t wv (hTB 129 (by norm_num))) (Exec.seq e2 (Exec.seq (exec_set 126 _ t2 w3
      (hTB 126 (by norm_num))) (Exec.seq e4 (Exec.seq (exec_set 125 _ t4 w5 (hTB 125 (by norm_num)))
      (exec_set 124 _ t5 w3 (hTB 124 (by norm_num))))))), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [ht6, v6, ev_add, ev_r, t5_124]; ring
    · rw [t6r 125 (by norm_num) (by norm_num), ht5, v5, ev_add, ev_mul, ev_sub, ev_r, ev_r, ev_r,
        ev_r, t4_125, t4_110, hM, t4_124]
      unfold accA2; rw [Finset.sum_range_succ]
    · intro x hx hk
      rw [kept x hx hk.1 hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2 (by rintro rfl; exact absurd hk.2.1 (by norm_num))
        (by rintro rfl; exact absurd hk.2.1 (by norm_num)) (by rintro rfl; exact absurd hk.2.1 (by norm_num)),
        j3 x hx hk]
    · intro z hz hz4; rw [ht6, m6, ht5, m5, m4, m3, mem2 z hz hz4]
    · rw [ht6, p6, ht5, p5, p4, p3, p2, sp1, j5]
    · rw [ht6, o6, ht5, o5, o4, o3, o2, so1, j6]
    · rw [ht6, co6, ht5, co5, co4, co3, co2, sc1, j7]
    · rw [kept 127 (by norm_num) (by simp [qlKeep, jcKeep]) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num), h127]
    · rw [kept 122 (by norm_num) (by simp [qlKeep, jcKeep]) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num), h122']
    · rw [hBd]; omega
  -- initial sets and the loop
  obtain ⟨_, u1, ur1, um1, up1, uo1, uc1, uh1, ucost1⟩ :=
    setS_spec inp ω 125 (.c 0) s (by simp [Ex.wf]) (hTB 125 (by norm_num))
  set s1 := setS inp ω 125 (.c 0) s with hs1
  obtain ⟨_, u2, ur2, um2, up2, uo2, uc2, uh2, ucost2⟩ :=
    setS_spec inp ω 124 (.c 1) s1 (by simp [Ex.wf]) (hTB 124 (by norm_num))
  set s2 := setS inp ω 124 (.c 1) s1 with hs2
  have a1 : (Ex.c 0).cost s ≤ 1 * (2 * W + 6) :=
    Ex.cost_le (Ex.c 0) s W (by simp [ratSize_zero']; omega)
  have a2 : (Ex.c 1).cost s1 ≤ 1 * (2 * W + 6) :=
    Ex.cost_le (Ex.c 1) s1 W (by simp [ratSize_one']; omega)
  have hJ0 : J 0 s2 := by
    refine ⟨by rw [u2]; simp, ?_, fun x hx hk => ?_, fun z _ _ => by rw [um2, um1], by rw [up2, up1],
      by rw [uo2, uo1], by rw [uc2, uc1]⟩
    · rw [ur2 125 (hTB 125 (by norm_num)) (by norm_num), u1]; simp [accA2]
    · have a : x ≠ 124 := by rintro rfl; exact absurd hk.2.1 (by norm_num)
      have b' : x ≠ 125 := by rintro rfl; exact absurd hk.2.1 (by norm_num)
      rw [ur2 x (hTB x hx) a, ur1 x (hTB x hx) b']
  obtain ⟨s', ex, ⟨j1, j2, j3, j4, j5, j6, j7⟩, -, -, hc⟩ :=
    for_spec (inp := inp) (ω := ω) 127 122 (by norm_num) (by norm_num) (by norm_num) c (psBodyA2 a d tp) J Bd
      hst hbody s2 hJ0 (by rw [uh2, uh1, hh])
      (by rw [ur2 122 (hTB 122 (by norm_num)) (by norm_num),
            ur1 122 (hTB 122 (by norm_num)) (by norm_num), h122])
  have hh' : s'.halted = false := by rw [ex.halted, uh2, uh1, hh]
  refine ⟨s', .seq (exec_set 125 _ s (by simp [Ex.wf]) (hTB 125 (by norm_num)))
    (.seq (exec_set 124 _ s1 (by simp [Ex.wf]) (hTB 124 (by norm_num))) ex), j2, hacc c le_rfl, j3,
    j4, j5, j6, j7, hh', ?_⟩
  have := ps2_cost_aux B c W Bd hcB (by rw [hW, hT, hQL]) hBd
  omega

theorem sumB2_spec (inp : List Bool) (ω : ℕ → Bool) (a d : ℕ) (tp : Bool) (hd : 1 ≤ d) (hda : d ≤ a)
    (m n i c B : ℕ) (b : Fin m → ℚ)
    (hb : ∀ k, 0 < b k) (p : Fin n → ℚ) (hp : ∀ l, 0 < p l) (s : State)
    (h10 : s.regs 10 = m) (hm1 : 1 ≤ m) (h100 : s.regs 100 = n) (h101 : s.regs 101 = i)
    (hi : i < m) (h14 : s.regs 14 = (numGroups m : ℚ)) (h122 : s.regs 122 = c)
    (hP : ∀ l < n, s.mem ((8 * l + 1 : ℕ) : ℤ) = seqN p l)
    (hWm : ∀ k < m, k ≠ i → s.mem ((8 * k + 3 : ℕ) : ℤ) = WN a d b k)
    (hRm : ∀ k < m, k ≠ i → s.mem ((8 * k + 4 : ℕ) : ℤ) = LqProof.RN d b k)
    (hbm : s.mem ((8 * i : ℕ) : ℤ) = extN b i)
    (hmB : m ≤ B) (hnB : n ≤ B) (hcB : c + 6 ≤ B) (hacB : (a + 1) * (c + 8) ≤ B)
    (hWB : ∀ k < m, ratSize (WN a d b k) ≤ B) (hRB : ∀ k < m, ratSize (LqProof.RN d b k) ≤ B)
    (hpB : ∀ l, ratSize (p l) ≤ B) (hbB : ratSize (extN b i) ≤ B) (hh : s.halted = false) :
    ∃ s', Exec inp ω (sumB2 a d tp) s s' ∧ s'.regs 125 = accB2 a d tp m n b p i c ∧
      ratSize (accB2 a d tp m n b p i c) ≤ psAcc B ∧
      (∀ x < 1000, psKeep2 x → s'.regs x = s.regs x) ∧
      (∀ z : ℤ, z ≠ ((8 * i + 3 : ℕ) : ℤ) → z ≠ ((8 * i + 4 : ℕ) : ℤ) → s'.mem z = s.mem z) ∧
      s'.inPos = s.inPos ∧ s'.out = s.out ∧ s'.coins = s.coins ∧ s'.halted = false ∧
      s'.cost ≤ s.cost + 30000000000 * (B + 3) ^ 10 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  obtain ⟨QL, hQL⟩ : ∃ Q, Q = 2 * (B * (2 * (B * B) + 2 * B + 3)) + 3 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = QL + 4 * B + 12 := ⟨_, rfl⟩
  have hAC : psAcc B = 2 * (B * T) + 3 := by
    unfold psAcc; rw [hT, hQL]; ring
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * (psAcc B + T) + 10 * B + 20 := ⟨_, rfl⟩
  have hx : ratSize (1 / extN b i) ≤ B + 3 := by
    have := ratSize_div_le 1 (extN b i); rw [ratSize_one'] at this; omega
  have hpw : ∀ k, k < c → ratSize ((2 : ℚ) ^ k) ≤ B ∧ ratSize ((2 : ℚ) ^ k + 2 ^ k) ≤ B ∧
      ratSize ((2 : ℚ) * 2 ^ k) ≤ B := by
    intro k hk
    have e : (2 : ℚ) ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
    have e2 : (2 : ℚ) * 2 ^ k = 2 ^ (k + 1) := by ring
    rw [e, e2, ratSize_two_pow, ratSize_two_pow]; omega
  have haB : a ≤ B := by
    have : a + 1 ≤ (a + 1) * (c + 8) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hqL : ∀ v : ℚ, ratSize (wQ a d v) ≤ B → ratSize (qLU a d m tp b (seqN p) n i v) ≤ QL := by
    intro v hv
    rw [hQL]
    exact qLL_size a d m n B tp _ _ _ i hmB hnB
      (fun l hl => by simp only [seqN, dif_pos hl]; exact hpB _)
      (fun k hk => by unfold sbUpd; split_ifs; exacts [hv, hWB k hk]) hi n le_rfl
  have hinv : ∀ k, k < c → ratSize ((1 : ℚ) / (2 * 2 ^ k)) ≤ B ∧ ratSize ((1 : ℚ) / 2 ^ k) ≤ B := by
    intro k hk
    have e2 : (2 : ℚ) * 2 ^ k = 2 ^ (k + 1) := by ring
    have h1 := ratSize_div_le 1 ((2 : ℚ) ^ (k + 1))
    have h2 := ratSize_div_le 1 ((2 : ℚ) ^ k)
    rw [ratSize_one', ratSize_two_pow] at h1 h2
    rw [e2]; omega
  have hterm : ∀ k < c, ratSize (qLU a d m tp b (seqN p) n i (2 ^ k) *
      (1 / 2 ^ k - (if 1 / extN b i ≤ 1 / (2 * 2 ^ k) then 1 / (2 * 2 ^ k) else 1 / extN b i))) ≤ T := by
    intro k hk
    obtain ⟨h1, -, h3⟩ := hpw k hk
    obtain ⟨i1, i2⟩ := hinv k hk
    have hq := hqL _ (wr_size a d hd hda _ (by positivity) (c + 8) B (xB_size k c hk) hacB).1
    have hM : ratSize (if 1 / extN b i ≤ 1 / (2 * 2 ^ k) then 1 / (2 * 2 ^ k) else (1 : ℚ) / extN b i)
        ≤ B + 3 := by
      split_ifs <;> omega
    have := ratSize_sub_le ((1 : ℚ) / 2 ^ k)
      (if 1 / extN b i ≤ 1 / (2 * 2 ^ k) then 1 / (2 * 2 ^ k) else (1 : ℚ) / extN b i)
    have := ratSize_mul_le (qLU a d m tp b (seqN p) n i (2 ^ k))
      (1 / 2 ^ k - (if 1 / extN b i ≤ 1 / (2 * 2 ^ k) then 1 / (2 * 2 ^ k) else 1 / extN b i))
    omega
  have hacc : ∀ k ≤ c, ratSize (accB2 a d tp m n b p i k) ≤ psAcc B := by
    intro k hk
    have := psum_size _ k T (fun j hj => hterm j (by omega))
    have : k * T ≤ B * T := Nat.mul_le_mul_right _ (by omega)
    unfold accB2; omega
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = 20000000000 * (B + 3) ^ 9 + 66 * (2 * W + 6) := ⟨_, rfl⟩
  let J : ℕ → State → Prop := fun k t =>
    t.regs 124 = (2 : ℚ) ^ k ∧ t.regs 125 = accB2 a d tp m n b p i k ∧
    (∀ x < 1000, psKeep2 x → t.regs x = s.regs x) ∧
    (∀ z : ℤ, z ≠ ((8 * i + 3 : ℕ) : ℤ) → z ≠ ((8 * i + 4 : ℕ) : ℤ) → t.mem z = s.mem z) ∧
    t.inPos = s.inPos ∧ t.out = s.out ∧ t.coins = s.coins
  have hst : ∀ k, Stable 127 (J k) := by
    intro k a a' ⟨j1, j2, j3, j4, j5, j6, j7⟩ hr hm' hp' ho hc
    refine ⟨by rw [hr 124 (by norm_num) (by norm_num), j1],
      by rw [hr 125 (by norm_num) (by norm_num), j2], fun x hx hk => ?_,
      fun z hz hz4 => by rw [hm', j4 z hz hz4], by rw [hp', j5], by rw [ho, j6], by rw [hc, j7]⟩
    have : x ≠ 127 := by rintro rfl; exact absurd hk.2.1 (by norm_num)
    rw [hr x hx this, j3 x hx hk]
  have hbody : ∀ k < c, ∀ t, J k t → t.halted = false → t.regs 127 = k → t.regs 122 = c →
      ∃ t', Exec inp ω (psBodyB2 a d tp) t t' ∧ J (k + 1) t' ∧ t'.regs 127 = k ∧ t'.regs 122 = c ∧
        t'.cost ≤ t.cost + Bd := by
    intro k hk t ⟨j1, j2, j3, j4, j5, j6, j7⟩ hth h127 h122'
    have t10 : t.regs 10 = m := by
      rw [j3 10 (by norm_num) (by simp [psKeep2, qlKeep, jcKeep]), h10]
    have t14 : t.regs 14 = (numGroups m : ℚ) := by
      rw [j3 14 (by norm_num) (by simp [psKeep2, qlKeep, jcKeep]), h14]
    have t100 : t.regs 100 = n := by
      rw [j3 100 (by norm_num) (by simp [psKeep2, qlKeep, jcKeep]), h100]
    have t101 : t.regs 101 = i := by
      rw [j3 101 (by norm_num) (by simp [psKeep2, qlKeep, jcKeep]), h101]
    obtain ⟨hpk, hpp, h2p⟩ := hpw k hk
    have hiW : 8 * i + 3 + 8 + 2 ≤ W := by
      have : 0 ≤ psAcc B := Nat.zero_le _
      omega
    -- step 1-2: qLUSt
    obtain ⟨i1, i2⟩ := hinv k hk
    have hxs := xB_size k c hk
    obtain ⟨hwx, hrx⟩ := wr_size a d hd hda ((2 : ℚ) ^ k) (by positivity) (c + 8) B hxs hacB
    obtain ⟨t2, e2, v110, hqsz, k2, m2, p2, o2, co2, hh2, c2⟩ :=
      qLUSt_spec inp ω a d tp 124 hd hda (by norm_num) (by norm_num) (by norm_num) m n i B b hb p hp
        ((2 : ℚ) ^ k) (by positivity) t t10 hm1 hmB t100 hnB t101 hi t14 j1
        (fun l hl => by rw [j4 _ (by omega) (by omega)]; exact hP l hl)
        (fun k' hk' hki => by rw [j4 _ (by omega) (by omega)]; exact hWm k' hk' hki)
        (fun k' hk' hki => by rw [j4 _ (by omega) (by omega)]; exact hRm k' hk' hki)
        hWB hRB (by omega) hwx hrx haB hpB hth
    rw [← hQL] at hqsz
    have mem2 : ∀ z : ℤ, z ≠ ((8 * i + 3 : ℕ) : ℤ) → z ≠ ((8 * i + 4 : ℕ) : ℤ) →
        t2.mem z = s.mem z := by
      intro z h3 h4; rw [m2 z]; unfold updMem; rw [if_neg h4, if_neg h3, j4 z h3 h4]
    have k2' : ∀ x < 1000, qlKeep x → x ≠ 129 → x ≠ 135 → x ≠ 136 → t2.regs x = t.regs x :=
      fun x hx hk _ a2 a3 => k2 x hx hk a2 a3
    have t2_124 : t2.regs 124 = (2 : ℚ) ^ k := by
      rw [k2' 124 (by norm_num) (by simp [qlKeep, jcKeep]) (by norm_num) (by norm_num) (by norm_num), j1]
    have t2_125 : t2.regs 125 = accB2 a d tp m n b p i k := by
      rw [k2' 125 (by norm_num) (by simp [qlKeep, jcKeep]) (by norm_num) (by norm_num) (by norm_num), j2]
    have t2_101 : t2.regs 101 = i := by
      rw [k2' 101 (by norm_num) (by simp [qlKeep, jcKeep]) (by norm_num) (by norm_num) (by norm_num), t101]
    -- step 3: r126 := x
    have wx : xE.wf TB := by simp (maxDischargeDepth := 8) [xE, addrE, Ex.wf, hTB]
    have w3 : (Ex.add (.r 124) (.r 124)).wf TB := by simp (maxDischargeDepth := 8) [Ex.wf, hTB]
    have nB : (Ex.add (.r 124) (.r 124)).nodes = 4 := rfl
    have hmem2 : t2.mem ((8 * i + 0 : ℕ) : ℤ) = extN b i := by
      rw [mem2 _ (by omega) (by omega)]; simpa using hbm
    obtain ⟨lb2, lbz2⟩ := ld_addr t2 8 0 101 i (extN b i) W t2_101 (by norm_num) (by omega) hmem2
      (by omega)
    have xev2 : xE.ev t2 = 1 / extN b i := by rw [xE, ev_div, ev_c, lb2]
    have xsz2 : xE.SzLe t2 W := by
      rw [xE, SzLe_div]
      exact ⟨by rw [SzLe_c, ratSize_one']; omega, lbz2, by rw [ev_c, ratSize_one']; omega,
        by rw [lb2]; omega⟩
    obtain ⟨_, v3, r3, m3, p3, o3, co3, hh3, _⟩ := setS_spec inp ω 126 _ t2 wx (hTB 126 (by norm_num))
    have c3 := setS_cost_le inp ω 126 _ t2 wx (hTB 126 (by norm_num)) W xsz2
    set t3 := setS inp ω 126 xE t2 with ht3
    have nX : xE.nodes = 11 := rfl
    rw [nX] at c3
    have t3r : ∀ x < 1000, x ≠ 126 → t3.regs x = t2.regs x := fun x hx a => r3 x (hTB x hx) a
    -- step 4: r126 := max
    have wf4 : (Ex.div (.c 1) (.add (.r 124) (.r 124))).wf TB := by
      simp (maxDischargeDepth := 8) [Ex.wf, hTB]
    have we : (Ex.sub xE (.div (.c 1) (.add (.r 124) (.r 124)))).wf TB := by
      simp (maxDischargeDepth := 8) [xE, addrE, Ex.wf, hTB]
    obtain ⟨lb, lbz⟩ := ld_addr t3 8 0 101 i (extN b i) W
      (by rw [t3r 101 (by norm_num) (by norm_num), t2_101]) (by norm_num) (by omega)
      (by rw [m3]; exact hmem2) (by omega)
    have xev : xE.ev t3 = 1 / extN b i := by rw [xE, ev_div, ev_c, lb]
    have xsz : xE.SzLe t3 W := by
      rw [xE, SzLe_div]; exact ⟨by rw [SzLe_c, ratSize_one']; omega, lbz, by rw [ev_c, ratSize_one']; omega, by rw [lb]; omega⟩
    have t3_124 : t3.regs 124 = (2 : ℚ) ^ k := by rw [t3r 124 (by norm_num) (by norm_num), t2_124]
    have fev : (Ex.div (.c 1) (.add (.r 124) (.r 124))).ev t3 = 1 / (2 * 2 ^ k) := by
      rw [ev_div, ev_c, ev_add, ev_r, t3_124, ← two_mul]
    have fsz : (Ex.div (.c 1) (.add (.r 124) (.r 124))).SzLe t3 W := by
      simp only [SzLe_div, SzLe_add, SzLe_c, SzLe_r, ev_c, ev_add, ev_r, t3_124, ratSize_one']
      exact ⟨by omega, ⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩
    have eev : (Ex.sub xE (.div (.c 1) (.add (.r 124) (.r 124)))).ev t3 =
        1 / extN b i - 1 / (2 * 2 ^ k) := by
      rw [ev_sub, xev, fev]
    obtain ⟨t4, e4, v4, f4, m4, p4, o4, co4, hh4, c4⟩ := ifSet_spec inp ω
      (.sub xE (.div (.c 1) (.add (.r 124) (.r 124)))) (.div (.c 1) (.add (.r 124) (.r 124))) 126
      we wf4 (by norm_num) t3 (by rw [hh3, hh2]) W
      (by rw [SzLe_sub]; exact ⟨xsz, fsz, by rw [xev]; omega, by rw [fev]; omega⟩)
      (by rw [eev]; have := ratSize_sub_le (1 / extN b i) (1 / (2 * 2 ^ k)); omega) fsz
    have nC : (Ex.sub xE (.div (.c 1) (.add (.r 124) (.r 124)))).nodes +
        (Ex.div (.c 1) (.add (.r 124) (.r 124))).nodes = 27 := rfl
    rw [nC] at c4
    have hM : t4.regs 126 =
        if 1 / extN b i ≤ 1 / (2 * 2 ^ k) then 1 / (2 * 2 ^ k) else 1 / extN b i := by
      rw [v4, eev, fev, ht3, v3, xev2]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; linarith
      · exfalso; apply h1; linarith
      · rfl
    have t4_124 : t4.regs 124 = (2 : ℚ) ^ k := by rw [f4 124 (by norm_num) (by norm_num), t3_124]
    have t4_125 : t4.regs 125 = accB2 a d tp m n b p i k := by
      rw [f4 125 (by norm_num) (by norm_num), t3r 125 (by norm_num) (by norm_num), t2_125]
    have t4_110 : t4.regs 110 = qLU a d m tp b (seqN p) n i (2 ^ k) := by
      rw [f4 110 (by norm_num) (by norm_num), t3r 110 (by norm_num) (by norm_num), v110]
    -- step 5
    have w5 : (Ex.add (.r 125) (.mul (.r 110) (.sub (.div (.c 1) (.r 124)) (.r 126)))).wf TB := by
      simp (maxDischargeDepth := 8) [Ex.wf, hTB]
    have hMsz : ratSize (if 1 / extN b i ≤ 1 / (2 * 2 ^ k) then 1 / (2 * 2 ^ k) else (1 : ℚ) / extN b i)
        ≤ B + 3 := by
      split_ifs <;> omega
    have htk := hterm k hk
    have hak := hacc k hk.le
    have hsub := ratSize_sub_le ((1 : ℚ) / 2 ^ k)
      (if 1 / extN b i ≤ 1 / (2 * 2 ^ k) then 1 / (2 * 2 ^ k) else (1 : ℚ) / extN b i)
    obtain ⟨_, v5, r5, m5, p5, o5, co5, hh5, _⟩ := setS_spec inp ω 125 _ t4 w5 (hTB 125 (by norm_num))
    have c5 := setS_cost_le inp ω 125 _ t4 w5 (hTB 125 (by norm_num)) W
      (by simp only [SzLe_add, SzLe_mul, SzLe_sub, SzLe_div, SzLe_c, SzLe_r, ev_r, ev_c, ev_div,
            ev_mul, ev_sub, t4_124, t4_125, t4_110, hM, ratSize_one']
          refine ⟨by omega, ⟨by omega, ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega,
            by omega⟩, by omega, by omega⟩, by omega, by omega⟩)
    set t5 := setS inp ω 125 (.add (.r 125) (.mul (.r 110) (.sub (.div (.c 1) (.r 124)) (.r 126)))) t4
      with ht5
    have nD : (Ex.add (.r 125) (.mul (.r 110) (.sub (.div (.c 1) (.r 124)) (.r 126)))).nodes = 13 :=
      rfl
    rw [nD] at c5
    have t5r : ∀ x < 1000, x ≠ 125 → t5.regs x = t4.regs x := fun x hx a => r5 x (hTB x hx) a
    have t5_124 : t5.regs 124 = (2 : ℚ) ^ k := by rw [t5r 124 (by norm_num) (by norm_num), t4_124]
    -- step 6
    obtain ⟨_, v6, r6, m6, p6, o6, co6, hh6, _⟩ := setS_spec inp ω 124 _ t5 w3 (hTB 124 (by norm_num))
    have c6 := setS_cost_le inp ω 124 _ t5 w3 (hTB 124 (by norm_num)) W
      (by simp only [SzLe_add, SzLe_r, ev_r, t5_124]; exact ⟨by omega, by omega, by omega, by omega⟩)
    set t6 := setS inp ω 124 (.add (.r 124) (.r 124)) t5 with ht6
    rw [nB] at c6
    have t6r : ∀ x < 1000, x ≠ 124 → t6.regs x = t5.regs x := fun x hx a => r6 x (hTB x hx) a
    have kept : ∀ x < 1000, qlKeep x → x ≠ 129 → x ≠ 135 → x ≠ 136 → x ≠ 124 → x ≠ 125 → x ≠ 126 →
        t6.regs x = t.regs x := by
      intro x hx hk b1 b2 b3 a1 a2 a3
      rw [t6r x hx a1, t5r x hx a2, f4 x hx a3, t3r x hx a3, k2' x hx hk b1 b2 b3]
    refine ⟨t6, Exec.seq e2 (Exec.seq (exec_set 126 _ t2 wx
      (hTB 126 (by norm_num))) (Exec.seq e4 (Exec.seq (exec_set 125 _ t4 w5 (hTB 125 (by norm_num)))
      (exec_set 124 _ t5 w3 (hTB 124 (by norm_num)))))), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [ht6, v6, ev_add, ev_r, t5_124]; ring
    · rw [t6r 125 (by norm_num) (by norm_num), ht5, v5, ev_add, ev_mul, ev_sub, ev_div, ev_c, ev_r,
        ev_r, ev_r, ev_r, t4_125, t4_110, hM, t4_124]
      unfold accB2; rw [Finset.sum_range_succ]
    · intro x hx hk
      rw [kept x hx hk.1 hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2 (by rintro rfl; exact absurd hk.2.1 (by norm_num))
        (by rintro rfl; exact absurd hk.2.1 (by norm_num)) (by rintro rfl; exact absurd hk.2.1 (by norm_num)),
        j3 x hx hk]
    · intro z hz hz4; rw [ht6, m6, ht5, m5, m4, m3, mem2 z hz hz4]
    · rw [ht6, p6, ht5, p5, p4, p3, p2, j5]
    · rw [ht6, o6, ht5, o5, o4, o3, o2, j6]
    · rw [ht6, co6, ht5, co5, co4, co3, co2, j7]
    · rw [kept 127 (by norm_num) (by simp [qlKeep, jcKeep]) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num), h127]
    · rw [kept 122 (by norm_num) (by simp [qlKeep, jcKeep]) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num), h122']
    · rw [hBd]; omega
  -- initial sets and the loop
  obtain ⟨_, u1, ur1, um1, up1, uo1, uc1, uh1, ucost1⟩ :=
    setS_spec inp ω 125 (.c 0) s (by simp [Ex.wf]) (hTB 125 (by norm_num))
  set s1 := setS inp ω 125 (.c 0) s with hs1
  obtain ⟨_, u2, ur2, um2, up2, uo2, uc2, uh2, ucost2⟩ :=
    setS_spec inp ω 124 (.c 1) s1 (by simp [Ex.wf]) (hTB 124 (by norm_num))
  set s2 := setS inp ω 124 (.c 1) s1 with hs2
  have a1 : (Ex.c 0).cost s ≤ 1 * (2 * W + 6) :=
    Ex.cost_le (Ex.c 0) s W (by simp [ratSize_zero']; omega)
  have a2 : (Ex.c 1).cost s1 ≤ 1 * (2 * W + 6) :=
    Ex.cost_le (Ex.c 1) s1 W (by simp [ratSize_one']; omega)
  have hJ0 : J 0 s2 := by
    refine ⟨by rw [u2]; simp, ?_, fun x hx hk => ?_, fun z _ _ => by rw [um2, um1], by rw [up2, up1],
      by rw [uo2, uo1], by rw [uc2, uc1]⟩
    · rw [ur2 125 (hTB 125 (by norm_num)) (by norm_num), u1]; simp [accB2]
    · have a : x ≠ 124 := by rintro rfl; exact absurd hk.2.1 (by norm_num)
      have b' : x ≠ 125 := by rintro rfl; exact absurd hk.2.1 (by norm_num)
      rw [ur2 x (hTB x hx) a, ur1 x (hTB x hx) b']
  obtain ⟨s', ex, ⟨j1, j2, j3, j4, j5, j6, j7⟩, -, -, hc⟩ :=
    for_spec (inp := inp) (ω := ω) 127 122 (by norm_num) (by norm_num) (by norm_num) c (psBodyB2 a d tp) J Bd
      hst hbody s2 hJ0 (by rw [uh2, uh1, hh])
      (by rw [ur2 122 (hTB 122 (by norm_num)) (by norm_num),
            ur1 122 (hTB 122 (by norm_num)) (by norm_num), h122])
  have hh' : s'.halted = false := by rw [ex.halted, uh2, uh1, hh]
  refine ⟨s', .seq (exec_set 125 _ s (by simp [Ex.wf]) (hTB 125 (by norm_num)))
    (.seq (exec_set 124 _ s1 (by simp [Ex.wf]) (hTB 124 (by norm_num))) ex), j2, hacc c le_rfl, j3,
    j4, j5, j6, j7, hh', ?_⟩
  have := ps2_cost_aux B c W Bd hcB (by rw [hW, hT, hQL]) hBd
  omega


end RamKit

end

-- ===== Solutions.Work.PayCnt =====
section
/-!
# The two counting loops of the payment program
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM RamKit

namespace PayProg

def xV : Ex := .div (.c 1) (.ld (addrE 8 0 101))
def vB : Ex := .add (.fl (.ld (addrE 8 0 101))) (.c 1)

def cntCost (R W : ℕ) (e : Ex) : ℕ := (R + 4) * ((e.nodes + 12) * (2 * (4 * W) + 6) + 4 * W + 20)

theorem countA_spec (inp : List Bool) (ω : ℕ → Bool) (i : ℕ) (bi : ℚ) (hbi : 0 < bi)
    (W : ℕ) (t : State) (h101 : t.regs 101 = i) (hmem : t.mem ((8 * i + 0 : ℕ) : ℤ) = bi)
    (hW : 8 * i + 20 + ratSize bi ≤ W) (hh : t.halted = false) :
    ∃ t', Exec inp ω (cntLoop xV) t t' ∧ t'.regs 122 = ((Int.clog 2 (1 / bi)).toNat : ℚ) ∧
      (Int.clog 2 (1 / bi)).toNat ≤ ratSize bi ∧
      (∀ x < 1000, x ≠ 122 → x ≠ 123 → t'.regs x = t.regs x) ∧ t'.mem = t.mem ∧
      t'.inPos = t.inPos ∧ t'.out = t.out ∧ t'.coins = t.coins ∧ t'.halted = false ∧
      t'.cost ≤ t.cost + cntCost (ratSize bi) W xV := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  have hwf : xV.wf TB := by simp (maxDischargeDepth := 8) [xV, addrE, Ex.wf, hTB]
  have hinv : ratSize (1 / bi) ≤ ratSize bi := by rw [one_div]; exact ratSize_inv_le bi
  have hV1 : 0 < 1 / bi := by positivity
  have hVn : 1 / bi ≤ 2 ^ ratSize bi := by
    have := PayMath.lt_two_pow_ratSize (1 / bi) hV1
    have h2 : (2 : ℚ) ^ ratSize (1 / bi) ≤ 2 ^ ratSize bi := pow_le_pow_right₀ (by norm_num) hinv
    linarith
  obtain ⟨t', k, ex, v122, -, hle, hlt, hk, fr, hm, hp, ho, hc, hth, hcost⟩ :=
    cntLoop_spec inp ω xV hwf (1 / bi) (ratSize bi) W t
      (fun u hu hmu => by
        have hu101 : u.regs 101 = i := by rw [hu 101 (by norm_num) (by norm_num) (by norm_num), h101]
        obtain ⟨hev, hsz⟩ := ld_addr u 8 0 101 i bi W hu101 (by norm_num) (by omega)
          (by rw [hmu]; exact hmem) (by omega)
        refine ⟨by simp only [xV, ev_div, ev_c, hev], ?_⟩
        simp only [xV, SzLe_div, SzLe_c, ev_c, hev, ratSize_one']
        exact ⟨by omega, hsz, by omega, by omega⟩)
      (by omega) hVn (by omega) hh
  have hkc := PayMath.count_clog (1 / bi) hV1 k hle hlt
  refine ⟨t', ex, by rw [v122, hkc], by omega, fr, hm, hp, ho, hc, hth, ?_⟩
  unfold cntCost
  have : (ratSize bi + 3) * ((xV.nodes + 12) * (2 * (4 * W) + 6) + 4 * W + 20) ≤
      (ratSize bi + 4) * ((xV.nodes + 12) * (2 * (4 * W) + 6) + 4 * W + 20) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem countB_spec (inp : List Bool) (ω : ℕ → Bool) (i : ℕ) (bi : ℚ) (hbi : 0 < bi)
    (W : ℕ) (t : State) (h101 : t.regs 101 = i) (hmem : t.mem ((8 * i + 0 : ℕ) : ℤ) = bi)
    (hW : 8 * i + 20 + 4 * ratSize bi ≤ W) (hh : t.halted = false) :
    ∃ t', Exec inp ω (cntLoop vB) t t' ∧
      t'.regs 122 = ((1 - Int.clog 2 (1 / bi)).toNat : ℚ) ∧
      (1 - Int.clog 2 (1 / bi)).toNat ≤ ratSize bi + 1 ∧
      (∀ x < 1000, x ≠ 122 → x ≠ 123 → t'.regs x = t.regs x) ∧ t'.mem = t.mem ∧
      t'.inPos = t.inPos ∧ t'.out = t.out ∧ t'.coins = t.coins ∧ t'.halted = false ∧
      t'.cost ≤ t.cost + cntCost (ratSize bi) W vB := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  have hwf : vB.wf TB := by simp (maxDischargeDepth := 8) [vB, addrE, Ex.wf, hTB]
  have hfl := ratSize_floor_le bi
  have hVsz : ratSize ((⌊bi⌋ : ℚ) + 1) ≤ W := by
    have := ratSize_add_le (⌊bi⌋ : ℚ) 1; rw [ratSize_one'] at this; omega
  have hVn := PayMath.floor_succ_le bi hbi
  obtain ⟨t', k, ex, v122, -, hle, hlt, hk, fr, hm, hp, ho, hc, hth, hcost⟩ :=
    cntLoop_spec inp ω vB hwf ((⌊bi⌋ : ℚ) + 1) (ratSize bi + 1) W t
      (fun u hu hmu => by
        have hu101 : u.regs 101 = i := by rw [hu 101 (by norm_num) (by norm_num) (by norm_num), h101]
        obtain ⟨hev, hsz⟩ := ld_addr u 8 0 101 i bi W hu101 (by norm_num) (by omega)
          (by rw [hmu]; exact hmem) (by omega)
        refine ⟨by simp only [vB, ev_add, ev_fl, ev_c, hev], ?_⟩
        simp only [vB, SzLe_add, SzLe_fl, SzLe_c, ev_fl, ev_c, hev, ratSize_one']
        exact ⟨⟨hsz, by omega⟩, by omega, by omega, by omega⟩)
      hVsz hVn (by omega) hh
  have hb1 : bi < 2 ^ k := by
    by_contra hc'
    push_neg at hc'
    have := (PayMath.floor_test bi k).mpr hc'
    linarith
  have hb2 : ∀ k' < k, (2 : ℚ) ^ k' ≤ bi := fun k' hk' =>
    (PayMath.floor_test bi k').mp (by have := hlt k' hk'; linarith)
  have hkc := PayMath.count_log bi hbi k hb1 hb2
  refine ⟨t', ex, by rw [v122, hkc], by omega, fr, hm, hp, ho, hc, hth, ?_⟩
  unfold cntCost
  have : (ratSize bi + 1 + 3) * ((vB.nodes + 12) * (2 * (4 * W) + 6) + 4 * W + 20) =
      (ratSize bi + 4) * ((vB.nodes + 12) * (2 * (4 * W) + 6) + 4 * W + 20) := by ring
  omega

end PayProg

end

-- ===== Solutions.Work.ArrPre =====
section
/-!
# The deterministic prefix of the arrival program

`pre1`: parse the arrival input, round the speeds, compute `top`, `K`, then `jobCore`
(`Λ`, level, threshold, group sum), the total weight `N = S / thr` (r31) and the bit length `D`
(r32).
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM OnlineSelfishLB RamKit CMProof

namespace ArrProg

def pre1 : St :=
  .seq readArr (.seq roundAll (.seq topLoop (.seq kLoop (.seq jobCore
    (.seq (sSet 31 (.div (.r 18) (.r 17))) dLoop)))))

section sizes
variable {m j : ℕ} (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ) (past : Fin j → Fin m)

end sizes

/-! ## Named quantities -/

end ArrProg

end

-- ===== Solutions.Work.PayPre =====
section
/-!
# The deterministic prefix of the payment program
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM OnlineSelfishLB RamKit CMProof

namespace PayProg

section sizes
variable {m n : ℕ} (b : Fin m → ℚ) (p : Fin n → ℚ)

theorem len_encRats (L : List ℚ) : L.length ≤ (encRats L).length := by
  induction L with
  | nil => simp [encRats]
  | cons q L ih =>
    simp only [encRats, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have : 1 ≤ (encRat q).length := by simp [encRat, encInt]
    omega

theorem pm_le_len : m ≤ (paymentCode m n b p).length := by
  have := len_encRats (List.ofFn b)
  simp only [List.length_ofFn] at this
  simp only [paymentCode, List.length_append]; omega

theorem pn_le_len : n ≤ (paymentCode m n b p).length := by
  have := len_encRats (List.ofFn p)
  simp only [List.length_ofFn] at this
  simp only [paymentCode, List.length_append]; omega

theorem pb_size_le (i : Fin m) : ratSize (b i) ≤ (paymentCode m n b p).length := by
  have h := ratSize_le_encRats (List.ofFn b) i.val (by simp)
  simp only [List.getElem_ofFn, Fin.eta] at h
  simp only [paymentCode, List.length_append]; omega

theorem pp_size_le (l : Fin n) : ratSize (p l) ≤ (paymentCode m n b p).length := by
  have h := ratSize_le_encRats (List.ofFn p) l.val (by simp)
  simp only [List.getElem_ofFn, Fin.eta] at h
  simp only [paymentCode, List.length_append]; omega

end sizes

end PayProg

end

-- ===== Solutions.Work.PayLoop =====
section
/-!
# The loop over machines of the payment program (generic in the body)
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM RamKit

namespace PayProg

theorem flat_range (m : ℕ) (f : ℕ → ℚ) :
    (List.range m).flatMap (fun k => encRat (f k)) = encRats (List.ofFn (fun i : Fin m => f i.val)) := by
  induction m with
  | zero => simp [encRats]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.ofFn_succ_last]
    simp [encRats, List.flatMap_append]

theorem machLoop_gen (inp : List Bool) (ω : ℕ → Bool) (body : St) (m n : ℕ) (K : ℚ)
    (M0 : ℤ →₀ ℚ) (f : ℕ → ℚ) (Bd : ℕ)
    (hbody : ∀ i < m, ∀ t : State, t.regs 10 = m → t.regs 14 = K → t.regs 100 = n →
      t.regs 101 = i → t.mem = M0 → t.halted = false →
      ∃ t', Exec inp ω body t t' ∧ t'.out = t.out ++ encRat (f i) ∧ t'.mem = M0 ∧
        t'.regs 10 = m ∧ t'.regs 14 = K ∧ t'.regs 100 = n ∧ t'.regs 101 = i ∧
        t'.inPos = t.inPos ∧ t'.coins = t.coins ∧ t'.cost ≤ t.cost + Bd)
    (s : State) (h10 : s.regs 10 = m) (h14 : s.regs 14 = K) (h100 : s.regs 100 = n)
    (hmem : s.mem = M0) (hh : s.halted = false) :
    ∃ s', Exec inp ω (sFor 101 10 body) s s' ∧
      s'.out = s.out ++ encRats (List.ofFn (fun i : Fin m => f i.val)) ∧
      s'.cost ≤ s.cost + m * (Bd + 4 * Nat.size m + 26) + 3 * Nat.size m + 11 := by
  let J : ℕ → State → Prop := fun k t =>
    t.out = s.out ++ (List.range k).flatMap (fun k => encRat (f k)) ∧ t.mem = M0 ∧
      t.regs 14 = K ∧ t.regs 100 = n ∧ t.inPos = s.inPos ∧ t.coins = s.coins
  have hst : ∀ k, Stable 101 (J k) := by
    intro k a c ⟨o, mm, r14, r100, p, co⟩ hr hm' hp' ho' hc'
    exact ⟨by rw [ho', o], by rw [hm', mm], by rw [hr 14 (by norm_num) (by norm_num), r14],
      by rw [hr 100 (by norm_num) (by norm_num), r100], by rw [hp', p], by rw [hc', co]⟩
  obtain ⟨s', ex, ⟨o, -, -, -, -, -⟩, -, -, hcost⟩ :=
    for_spec (inp := inp) (ω := ω) 101 10 (by norm_num) (by norm_num) (by norm_num) m body J Bd hst
      (fun k hk t ⟨o, mm, r14, r100, p, co⟩ hth h101 h10' => by
        obtain ⟨t', et, ot, mt, a10, a14, a100, a101, pt, ct, cost⟩ :=
          hbody k hk t h10' r14 r100 h101 mm hth
        refine ⟨t', et, ⟨?_, mt, a14, a100, by rw [pt, p], by rw [ct, co]⟩, a101, a10, cost⟩
        rw [ot, o, List.range_succ, List.flatMap_append]
        simp)
      s ⟨by simp, hmem, h14, h100, rfl, rfl⟩ hh h10
  refine ⟨s', ex, by rw [o, flat_range], hcost⟩

end PayProg

end

-- ===== Solutions.Work.PayFinal =====
section
/-!
# The payment clause, generic in the machine body
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM OnlineSelfishLB RamKit CMProof MeasureTheory

namespace PayProg

end PayProg

end

-- ===== Solutions.Work.PayMach =====
section
/-!
# The body of the machine loop of the payment program
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM OnlineSelfishLB RamKit CMProof

namespace PayProg

def condM : Ex := .sub (.c 1) xV
def QLB (B : ℕ) : ℕ := 2 * (B * (2 * (B * B) + 2 * B + 3)) + 3
def WM (B : ℕ) : ℕ := 2 * (B + QLB B + psAcc B) + 8 * B + 40
theorem cntCost_mono (R R' W : ℕ) (e e' : Ex) (hR : R ≤ R') (he : e.nodes ≤ e'.nodes) :
    cntCost R W e ≤ cntCost R' W e' := by
  unfold cntCost
  apply Nat.mul_le_mul (by omega)
  have : (e.nodes + 12) * (2 * (4 * W) + 6) ≤ (e'.nodes + 12) * (2 * (4 * W) + 6) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem xV_ev (t : State) (i : ℕ) (bi : ℚ) (W : ℕ) (h101 : t.regs 101 = i)
    (hbm : t.mem ((8 * i : ℕ) : ℤ) = bi) (hW : 8 * i + 10 + ratSize bi ≤ W) :
    xV.ev t = 1 / bi ∧ xV.SzLe t W := by
  obtain ⟨hev, hsz⟩ := ld_addr t 8 0 101 i bi W h101 (by norm_num) (by omega)
    (by simpa using hbm) (by omega)
  refine ⟨by simp only [xV, ev_div, ev_c, hev], ?_⟩
  simp only [xV, SzLe_div, SzLe_c, ev_c, hev, ratSize_one']
  exact ⟨by omega, hsz, by omega, by omega⟩

end PayProg

end

-- ===== Solutions.Work.PayMach2 =====
section
/-!
# The body of the machine loop of the `ℓq` payment program
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM OnlineSelfishLB RamKit CMProof LqProof

namespace PayProgL

open PayProg

def caseA2 (a d : ℕ) (tp : Bool) : St :=
  .seq (cntLoop xV) (.seq (sumA2 a d tp) (sSet 128 (.sub (.r 121) (.r 125))))
def caseB2 (a d : ℕ) (tp : Bool) : St :=
  .seq (cntLoop vB) (.seq (sumB2 a d tp) (sSet 128 (.add (.r 121) (.r 125))))
def machBody2 (a d : ℕ) (tp : Bool) : St :=
  .seq (sSet 129 (.ld (addrE 8 0 101)))
  (.seq (qLUSt a d tp 129)
  (.seq (sSet 121 (.mul xV (.r 110)))
  (.seq (sIf PayProg.condM (caseA2 a d tp) (caseB2 a d tp))
  (.seq (sSet 129 (.ld (addrE 8 0 101)))
  (.seq (updSt a d 129)
  (wrRat 128 130 131 132 133 134))))))

def brCost2 (B : ℕ) : ℕ :=
  14 * (2 * WM B + 6) + WM B + 1 + cntCost B (WM B) vB + 30000000000 * (B + 3) ^ 10 +
    4 * (2 * WM B + 6) + 6

theorem psKeep2_of (x : ℕ) (h1 : x < 11 ∨ x = 12 ∨ x = 14 ∨ (20 < x ∧ x < 41) ∨ (52 < x ∧ x < 110) ∨
    (115 < x ∧ x < 124) ∨ (127 < x ∧ x ≠ 129 ∧ x ≠ 135 ∧ x ≠ 136)) : psKeep2 x := by
  unfold psKeep2 qlKeep jcKeep; omega

theorem qPayL_A (a d : ℕ) (tp : Bool) {m n : ℕ} (b : Fin m → ℚ) (p : Fin n → ℚ) (i : ℕ)
    (hx : 1 ≤ 1 / extN b i) :
    qPayL a d tp m n b p i = (1 / extN b i) * qLL a d m tp (LqProof.RN d b) (WN a d b) (seqN p) n i -
      accA2 a d tp m n b p i (Int.clog 2 (1 / extN b i)).toNat := by
  unfold qPayL accA2
  rw [if_pos hx]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [PayMath.zpow_neg_succ, PayMath.zpow_succ', zpow_natCast, min_def]

theorem qPayL_B (a d : ℕ) (tp : Bool) {m n : ℕ} (b : Fin m → ℚ) (p : Fin n → ℚ) (i : ℕ)
    (hx : ¬ 1 ≤ 1 / extN b i) :
    qPayL a d tp m n b p i = (1 / extN b i) * qLL a d m tp (LqProof.RN d b) (WN a d b) (seqN p) n i +
      accB2 a d tp m n b p i (1 - Int.clog 2 (1 / extN b i)).toNat := by
  unfold qPayL accB2
  rw [if_neg hx, sub_neg_eq_add]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [zpow_natCast, PayMath.zpow_neg', PayMath.zpow_neg_sub, max_def]

theorem branch_spec2 (inp : List Bool) (ω : ℕ → Bool) (a d : ℕ) (tp : Bool) (hd : 1 ≤ d)
    (hda : d ≤ a) {m n : ℕ} (b : Fin m → ℚ) (p : Fin n → ℚ)
    (hb : ∀ k, 0 < b k) (hp : ∀ l, 0 < p l) (hm : 0 < m) (i : ℕ) (hi : i < m) (B : ℕ)
    (t : State) (h10 : t.regs 10 = m) (h14 : t.regs 14 = ((numGroups m : ℕ) : ℚ))
    (h100 : t.regs 100 = n) (h101 : t.regs 101 = i)
    (h121 : t.regs 121 = (1 / extN b i) * qLL a d m tp (LqProof.RN d b) (WN a d b) (seqN p) n i)
    (hP : ∀ l < n, t.mem ((8 * l + 1 : ℕ) : ℤ) = seqN p l)
    (hWm : ∀ k < m, k ≠ i → t.mem ((8 * k + 3 : ℕ) : ℤ) = WN a d b k)
    (hRm : ∀ k < m, k ≠ i → t.mem ((8 * k + 4 : ℕ) : ℤ) = LqProof.RN d b k)
    (hbm : t.mem ((8 * i : ℕ) : ℤ) = extN b i)
    (hmB : m ≤ B) (hnB : n ≤ B) (hWB : ∀ k < m, ratSize (WN a d b k) ≤ B)
    (hRB : ∀ k < m, ratSize (LqProof.RN d b k) ≤ B)
    (hpB : ∀ l, ratSize (p l) ≤ B) (hbB : ratSize (extN b i) + 8 ≤ B)
    (habB : (a + 1) * (ratSize (extN b i) + 9) ≤ B)
    (hWi : 8 * i + 20 + 4 * B ≤ WM B)
    (hq : ratSize (qLL a d m tp (LqProof.RN d b) (WN a d b) (seqN p) n i) ≤ QLB B) (hh : t.halted = false) :
    ∃ u, Exec inp ω (sIf PayProg.condM (caseA2 a d tp) (caseB2 a d tp)) t u ∧ u.regs 128 = qPayL a d tp m n b p i ∧
      ratSize (qPayL a d tp m n b p i) ≤ WM B ∧
      (∀ x < 1000, psKeep2 x → x ≠ 122 → x ≠ 123 → x ≠ 128 → u.regs x = t.regs x) ∧
      (∀ z : ℤ, z ≠ ((8 * i + 3 : ℕ) : ℤ) → z ≠ ((8 * i + 4 : ℕ) : ℤ) → u.mem z = t.mem z) ∧
      u.inPos = t.inPos ∧ u.out = t.out ∧ u.coins = t.coins ∧ u.halted = false ∧
      u.cost ≤ t.cost + brCost2 B := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  obtain ⟨W, hW⟩ : ∃ W, W = WM B := ⟨_, rfl⟩
  rw [← hW] at hWi
  have hbpos : 0 < extN b i := by simp [extN, hi, hb]
  have hinv : ratSize (1 / (extN b i)) ≤ ratSize (extN b i) := by rw [one_div]; exact ratSize_inv_le (extN b i)
  have hcwf : PayProg.condM.wf TB := by simp (maxDischargeDepth := 8) [PayProg.condM, xV, addrE, Ex.wf, hTB]
  obtain ⟨xev, xsz⟩ := xV_ev t i (extN b i) W h101 hbm (by omega)
  have hcev : PayProg.condM.ev t = 1 - 1 / (extN b i) := by simp only [PayProg.condM, ev_sub, ev_c, xev]
  have hcsz : PayProg.condM.SzLe t W := by
    simp only [PayProg.condM, SzLe_sub, SzLe_c, ev_c, xev, ratSize_one']
    exact ⟨by omega, xsz, by omega, by omega⟩
  have hcv : ratSize (PayProg.condM.ev t) ≤ W := by
    rw [hcev]; have := ratSize_sub_le 1 (1 / (extN b i)); rw [ratSize_one'] at this; omega
  have hcn : PayProg.condM.nodes = 14 := rfl
  set t0 := condS inp ω PayProg.condM t with ht0
  have c0 : t0.cost ≤ t.cost + 14 * (2 * W + 6) + W + 1 := by
    have := condS_cost_le inp ω PayProg.condM t hcwf W hcsz hcv; rw [hcn] at this; exact this
  have e0 : ∀ x < 1000, t0.regs x = t.regs x := fun x hx => condS_regs _ _ _ _ hcwf x (hTB x hx)
  have m0 : t0.mem = t.mem := condS_mem _ _ _ _ hcwf
  have p0 : t0.inPos = t.inPos := condS_inPos _ _ _ _ hcwf
  have o0 : t0.out = t.out := condS_out _ _ _ _ hcwf
  have co0 : t0.coins = t.coins := condS_coins _ _ _ _ hcwf
  have hh0 : t0.halted = false := by rw [condS_halted _ _ _ _ hcwf, hh]
  have hq' : ratSize ((1 / (extN b i)) * qLL a d m tp (LqProof.RN d b) (WN a d b) (seqN p) n i) ≤ B + QLB B := by
    have := ratSize_mul_le (1 / (extN b i)) (qLL a d m tp (LqProof.RN d b) (WN a d b) (seqN p) n i); omega
  have hWge : 2 * (B + QLB B + psAcc B) + 8 * B + 40 = W := by rw [hW]; rfl
  have hBcost : cntCost (ratSize (extN b i)) W xV ≤ cntCost B W vB :=
    cntCost_mono _ _ _ _ _ (by omega) (by decide)
  have hBcost' : cntCost (ratSize (extN b i)) W vB ≤ cntCost B W vB :=
    cntCost_mono _ _ _ _ _ (by omega) le_rfl
  have hbr : brCost2 B = 14 * (2 * W + 6) + W + 1 + cntCost B W vB + 30000000000 * (B + 3) ^ 10 +
      4 * (2 * W + 6) + 6 := by rw [hW]; rfl
  by_cases hx : 1 ≤ 1 / (extN b i)
  · -- case A
    obtain ⟨t4, e4, v122, hcle, f4, m4, p4, o4, co4, hh4, cost4⟩ :=
      countA_spec inp ω i (extN b i) hbpos W t0 (by rw [e0 101 (by norm_num), h101])
        (by rw [m0]; simpa using hbm) (by omega) hh0
    have k4 : ∀ x < 1000, x ≠ 122 → x ≠ 123 → t4.regs x = t.regs x := fun x hx a c =>
      by rw [f4 x hx a c, e0 x hx]
    obtain ⟨t5, e5, v125, hacc, f5, m5, p5, o5, co5, hh5, cost5⟩ :=
      sumA2_spec inp ω a d tp hd hda m n i _ B b hb p hp t4
        (by rw [k4 10 (by norm_num) (by norm_num) (by norm_num), h10]) hm
        (by rw [k4 100 (by norm_num) (by norm_num) (by norm_num), h100])
        (by rw [k4 101 (by norm_num) (by norm_num) (by norm_num), h101]) hi
        (by rw [k4 14 (by norm_num) (by norm_num) (by norm_num), h14]) v122
        (by rw [m4, m0]; exact hP) (by rw [m4, m0]; exact hWm) (by rw [m4, m0]; exact hRm)
        (by rw [m4, m0]; exact hbm) hmB hnB (by omega)
        ((Nat.mul_le_mul_left _ (by omega)).trans habB) hWB hRB hpB (by omega) hh4
    have w128 : (Ex.sub (.r 121) (.r 125)).wf TB := by simp (maxDischargeDepth := 8) [Ex.wf, hTB]
    have r121_5 : t5.regs 121 = (1 / (extN b i)) * qLL a d m tp (LqProof.RN d b) (WN a d b) (seqN p) n i := by
      rw [f5 121 (by norm_num) (psKeep2_of 121 (by omega)), k4 121 (by norm_num) (by norm_num)
        (by norm_num), h121]
    set t6 := setS inp ω 128 (.sub (.r 121) (.r 125)) t5 with ht6
    obtain ⟨_, v6, f6, m6, p6, o6, co6, hh6, cost6⟩ :=
      setS_spec inp ω 128 _ t5 w128 (hTB 128 (by norm_num))
    have hval : (1 / (extN b i)) * qLL a d m tp (LqProof.RN d b) (WN a d b) (seqN p) n i - accA2 a d tp m n b p i (Int.clog 2 (1 / (extN b i))).toNat
        = qPayL a d tp m n b p i := by rw [qPayL_A a d tp b p i hx]
    have hpsz : ratSize (qPayL a d tp m n b p i) ≤ W := by
      rw [← hval]; have := ratSize_sub_le ((1 / (extN b i)) * qLL a d m tp (LqProof.RN d b) (WN a d b) (seqN p) n i)
        (accA2 a d tp m n b p i (Int.clog 2 (1 / (extN b i))).toNat); omega
    have c6 : t6.cost ≤ t5.cost + 4 * (2 * W + 6) := by
      have := setS_cost_le inp ω 128 _ t5 w128 (hTB 128 (by norm_num)) W
        (by simp only [SzLe_sub, SzLe_r, ev_r, r121_5, v125]; exact ⟨by omega, by omega, by omega, by omega⟩)
      have hn : (Ex.sub (.r 121) (.r 125)).nodes = 4 := rfl
      rw [hn] at this; exact this
    refine ⟨t6, exec_if_le PayProg.condM hcwf (caseA2 a d tp) (caseB2 a d tp) t t6 (by rw [hcev]; linarith)
      (Exec.seq e4 (Exec.seq e5 (exec_set 128 _ t5 w128 (hTB 128 (by norm_num))))), ?_,
      (by rw [← hW]; exact hpsz),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht6, v6]; simp only [ev_sub, ev_r, r121_5, v125]; exact hval
    · intro x hx hk a c d
      rw [ht6, f6 x (hTB x hx) d, f5 x hx hk, k4 x hx a c]
    · intro z hz hz4; rw [ht6, m6, m5 z hz hz4, m4, m0]
    · rw [ht6, p6, p5, p4, p0]
    · rw [ht6, o6, o5, o4, o0]
    · rw [ht6, co6, co5, co4, co0]
    · rw [ht6, hh6, hh5]
    · rw [hbr]; omega
  · -- case B
    obtain ⟨t4, e4, v122, hcle, f4, m4, p4, o4, co4, hh4, cost4⟩ :=
      countB_spec inp ω i (extN b i) hbpos W t0 (by rw [e0 101 (by norm_num), h101])
        (by rw [m0]; simpa using hbm) (by omega) hh0
    have k4 : ∀ x < 1000, x ≠ 122 → x ≠ 123 → t4.regs x = t.regs x := fun x hx a c =>
      by rw [f4 x hx a c, e0 x hx]
    obtain ⟨t5, e5, v125, hacc, f5, m5, p5, o5, co5, hh5, cost5⟩ :=
      sumB2_spec inp ω a d tp hd hda m n i _ B b hb p hp t4
        (by rw [k4 10 (by norm_num) (by norm_num) (by norm_num), h10]) hm
        (by rw [k4 100 (by norm_num) (by norm_num) (by norm_num), h100])
        (by rw [k4 101 (by norm_num) (by norm_num) (by norm_num), h101]) hi
        (by rw [k4 14 (by norm_num) (by norm_num) (by norm_num), h14]) v122
        (by rw [m4, m0]; exact hP) (by rw [m4, m0]; exact hWm) (by rw [m4, m0]; exact hRm)
        (by rw [m4, m0]; exact hbm) hmB hnB (by omega)
        ((Nat.mul_le_mul_left _ (by omega)).trans habB) hWB hRB hpB (by omega) hh4
    have w128 : (Ex.add (.r 121) (.r 125)).wf TB := by simp (maxDischargeDepth := 8) [Ex.wf, hTB]
    have r121_5 : t5.regs 121 = (1 / (extN b i)) * qLL a d m tp (LqProof.RN d b) (WN a d b) (seqN p) n i := by
      rw [f5 121 (by norm_num) (psKeep2_of 121 (by omega)), k4 121 (by norm_num) (by norm_num)
        (by norm_num), h121]
    set t6 := setS inp ω 128 (.add (.r 121) (.r 125)) t5 with ht6
    obtain ⟨_, v6, f6, m6, p6, o6, co6, hh6, cost6⟩ :=
      setS_spec inp ω 128 _ t5 w128 (hTB 128 (by norm_num))
    have hval : (1 / (extN b i)) * qLL a d m tp (LqProof.RN d b) (WN a d b) (seqN p) n i +
        accB2 a d tp m n b p i (1 - Int.clog 2 (1 / (extN b i))).toNat = qPayL a d tp m n b p i := by
      rw [qPayL_B a d tp b p i hx]
    have hpsz : ratSize (qPayL a d tp m n b p i) ≤ W := by
      rw [← hval]; have := ratSize_add_le ((1 / (extN b i)) * qLL a d m tp (LqProof.RN d b) (WN a d b) (seqN p) n i)
        (accB2 a d tp m n b p i (1 - Int.clog 2 (1 / (extN b i))).toNat); omega
    have c6 : t6.cost ≤ t5.cost + 4 * (2 * W + 6) := by
      have := setS_cost_le inp ω 128 _ t5 w128 (hTB 128 (by norm_num)) W
        (by simp only [SzLe_add, SzLe_r, ev_r, r121_5, v125]; exact ⟨by omega, by omega, by omega, by omega⟩)
      have hn : (Ex.add (.r 121) (.r 125)).nodes = 4 := rfl
      rw [hn] at this; exact this
    refine ⟨jmp t6, exec_if_gt PayProg.condM hcwf (caseA2 a d tp) (caseB2 a d tp) t t6 (by rw [hcev]; push_neg at hx; linarith)
      (Exec.seq e4 (Exec.seq e5 (exec_set 128 _ t5 w128 (hTB 128 (by norm_num))))), ?_,
      (by rw [← hW]; exact hpsz),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [jmp_regs _ _ (by norm_num), ht6, v6]; simp only [ev_add, ev_r, r121_5, v125]; exact hval
    · intro x hx hk a c d
      rw [jmp_regs _ _ hx, ht6, f6 x (hTB x hx) d, f5 x hx hk, k4 x hx a c]
    · intro z hz hz4; rw [jmp_mem, ht6, m6, m5 z hz hz4, m4, m0]
    · rw [jmp_inPos, ht6, p6, p5, p4, p0]
    · rw [jmp_out, ht6, o6, o5, o4, o0]
    · rw [jmp_coins, ht6, co6, co5, co4, co0]
    · rw [jmp_halted, ht6, hh6, hh5]
    · rw [jmp_cost', hbr]; omega


def MachOK2 (a d : ℕ) (tp : Bool) (body : St) (MC : ℕ → ℕ) : Prop :=
  ∀ (m n : ℕ) (b : Fin m → ℚ) (p : Fin n → ℚ), 0 < m → (∀ i, 0 < b i) → (∀ j, 0 < p j) →
    ∀ (ω : ℕ → Bool), ∀ i < m, ∀ t : State, t.regs 10 = m →
      t.regs 14 = ((numGroups m : ℕ) : ℚ) → t.regs 100 = n → t.regs 101 = i →
      (∀ k < m, t.mem ((8 * k : ℕ) : ℤ) = extN b k) →
      (∀ k < m, t.mem ((8 * k + 3 : ℕ) : ℤ) = WN a d b k) →
      (∀ k < m, t.mem ((8 * k + 4 : ℕ) : ℤ) = LqProof.RN d b k) →
      (∀ l < n, t.mem ((8 * l + 1 : ℕ) : ℤ) = seqN p l) → t.halted = false →
      ∃ t', Exec (paymentCode m n b p) ω body t t' ∧
        t'.out = t.out ++ encRat (qPayL a d tp m n b p i) ∧
        t'.mem = t.mem ∧ t'.regs 10 = m ∧ t'.regs 14 = ((numGroups m : ℕ) : ℚ) ∧
        t'.regs 100 = n ∧ t'.regs 101 = i ∧ t'.inPos = t.inPos ∧ t'.coins = t.coins ∧
        t'.cost ≤ t.cost + MC (paymentCode m n b p).length

def MCB (B : ℕ) : ℕ :=
  8 * (2 * WM B + 6) + 20000000000 * (B + 3) ^ 9 + 14 * (2 * WM B + 6) + brCost2 B +
    8 * (2 * WM B + 6) + (100000 * (B + 1) ^ 3 + 2 * (18 * (8 * B + 20) + 49)) +
    1000 * (WM B + 1) ^ 2

def MCf2 (a L : ℕ) : ℕ := MCB ((a + 1) * (L + 10))

theorem mach_ok2 (a d : ℕ) (tp : Bool) (hd : 1 ≤ d) (hda : d ≤ a) :
    MachOK2 a d tp (machBody2 a d tp) (MCf2 a) := by
  intro m n b p hm hb hp ω i hi t h10 h14 h100 h101 hb8 hW8 hR8 hp8 hh
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  have hmL := pm_le_len b p
  have hnL := pn_le_len b p
  have hbL := pb_size_le b p
  have hpL := pp_size_le b p
  set inp := paymentCode m n b p with hinp
  obtain ⟨L, hL⟩ : ∃ L, L = inp.length := ⟨_, rfl⟩
  rw [← hL] at hmL hnL
  have hbL' : ∀ i : Fin m, ratSize (b i) ≤ L := fun i => by rw [hL]; exact hbL i
  have hpL' : ∀ l : Fin n, ratSize (p l) ≤ L := fun l => by rw [hL]; exact hpL l
  clear hbL hpL
  obtain ⟨B, hB⟩ : ∃ B, B = (a + 1) * (L + 10) := ⟨_, rfl⟩
  have hLB : L + 10 ≤ B := by rw [hB]; exact Nat.le_mul_of_pos_left _ (by omega)
  have haB : a + 1 ≤ B := by rw [hB]; exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨W, hW⟩ : ∃ W, W = WM B := ⟨_, rfl⟩
  have hWB : 20 * B + 40 ≤ W := by
    rw [hW]; unfold WM QLB
    have : B * 3 ≤ B * (2 * (B * B) + 2 * B + 3) := Nat.mul_le_mul_left B (by omega)
    omega
  have hQW : B + QLB B ≤ W := by rw [hW]; unfold WM; omega
  have hextB : ∀ k < m, ratSize (extN b k) ≤ L := fun k hk => by
    simp only [extN, dif_pos hk]; exact hbL' ⟨k, hk⟩
  have hextpos : ∀ k < m, 0 < extN b k := fun k hk => by simp [extN, hk, hb]
  have hwr : ∀ k < m, ratSize (wQ a d (extN b k)) ≤ B ∧ ratSize (dRoundQ d (extN b k)) ≤ B :=
    fun k hk => wr_size a d hd hda (extN b k) (hextpos k hk) (L + 10) B
      (by have := hextB k hk; omega) (by rw [hB])
  have hWNB : ∀ k < m, ratSize (WN a d b k) ≤ B := fun k hk => (hwr k hk).1
  have hRNB : ∀ k < m, ratSize (LqProof.RN d b k) ≤ B := fun k hk => (hwr k hk).2
  have hexti := hextB i hi
  -- step 1: r129 := b_i
  have wa : (Ex.ld (addrE 8 0 101)).wf TB := by simp (maxDischargeDepth := 8) [addrE, Ex.wf, hTB]
  have hbi8 : t.mem ((8 * i + 0 : ℕ) : ℤ) = extN b i := by simpa using hb8 i hi
  obtain ⟨ev1, sz1⟩ := ld_addr t 8 0 101 i (extN b i) W h101 (by norm_num) (by omega) hbi8
    (by omega)
  set t1 := setS inp ω 129 (.ld (addrE 8 0 101)) t with ht1
  obtain ⟨_, v1, f1, m1, p1, o1, c1, hh1, cost1⟩ := setS_spec inp ω 129 _ t wa (hTB 129 (by norm_num))
  have cst1 : t1.cost ≤ t.cost + 8 * (2 * W + 6) := by
    have := setS_cost_le inp ω 129 _ t wa (hTB 129 (by norm_num)) W sz1
    have hn : (Ex.ld (addrE 8 0 101)).nodes = 8 := rfl
    rw [hn] at this; exact this
  have k1 : ∀ x < 1000, x ≠ 129 → t1.regs x = t.regs x := fun x hx a => by
    rw [ht1, f1 x (hTB x hx) a]
  -- step 2: the expected load with the true speeds
  obtain ⟨t2, e2, v2, sz2, f2, m2, p2, o2, c2, hh2, cost2⟩ :=
    qLUSt_spec inp ω a d tp 129 hd hda (by norm_num) (by norm_num) (by norm_num) m n i B b hb p hp
      (extN b i) (hextpos i hi) t1
      (by rw [k1 10 (by norm_num) (by norm_num), h10]) hm (by omega)
      (by rw [k1 100 (by norm_num) (by norm_num), h100]) (by omega)
      (by rw [k1 101 (by norm_num) (by norm_num), h101]) hi
      (by rw [k1 14 (by norm_num) (by norm_num), h14]) (by rw [ht1, v1, ev1])
      (by rw [ht1, m1]; exact hp8) (fun k hk _ => by rw [ht1, m1]; exact hW8 k hk)
      (fun k hk _ => by rw [ht1, m1]; exact hR8 k hk) hWNB hRNB (by omega) (hwr i hi).1 (hwr i hi).2
      (by omega) (fun l => by have := hpL' l; omega) (by rw [ht1, hh1, hh])
  rw [qLU_self] at v2 sz2
  have hm2 : t2.mem = t.mem := by
    ext z; rw [m2 z]; unfold updMem
    split_ifs with h4 h3
    · subst h4; exact (hR8 i hi).symm
    · subst h3; exact (hW8 i hi).symm
    · rw [ht1, m1]
  have k2 : ∀ x < 1000, qlKeep x → x ≠ 129 → x ≠ 135 → x ≠ 136 → t2.regs x = t.regs x :=
    fun x hx hk a1 a2 a3 => by rw [f2 x hx hk a2 a3, k1 x hx a1]
  have hq : ratSize (qLL a d m tp (LqProof.RN d b) (WN a d b) (seqN p) n i) ≤ QLB B := sz2
  -- step 3: r121 := x * qL
  have wm : (Ex.mul xV (.r 110)).wf TB := by
    simp (maxDischargeDepth := 8) [xV, addrE, Ex.wf, hTB]
  obtain ⟨xev, xsz⟩ := xV_ev t2 i (extN b i) W
    (by rw [k2 101 (by norm_num) (by unfold qlKeep jcKeep; omega) (by norm_num) (by norm_num)
      (by norm_num), h101])
    (by rw [hm2]; exact hb8 i hi) (by omega)
  have hinv : ratSize (1 / extN b i) ≤ L := by
    have : ratSize (1 / extN b i) ≤ ratSize (extN b i) := by rw [one_div]; exact ratSize_inv_le _
    omega
  set t3 := setS inp ω 121 (.mul xV (.r 110)) t2 with ht3
  obtain ⟨_, v3, f3, m3, p3, o3, c3, hh3, cost3⟩ := setS_spec inp ω 121 _ t2 wm (hTB 121 (by norm_num))
  have cst3 : t3.cost ≤ t2.cost + 14 * (2 * W + 6) := by
    have := setS_cost_le inp ω 121 _ t2 wm (hTB 121 (by norm_num)) W
      (by simp only [SzLe_mul, SzLe_r, ev_r, xev, v2]
          exact ⟨xsz, by omega, by omega, by omega⟩)
    have hn : (Ex.mul xV (.r 110)).nodes = 14 := rfl
    rw [hn] at this; exact this
  have k3 : ∀ x < 1000, qlKeep x → x ≠ 129 → x ≠ 135 → x ≠ 136 → x ≠ 121 →
      t3.regs x = t.regs x := fun x hx hk a1 a2 a3 c =>
    by rw [ht3, f3 x (hTB x hx) c, k2 x hx hk a1 a2 a3]
  have hm3 : t3.mem = t.mem := by rw [ht3, m3, hm2]
  have r121 : t3.regs 121 = (1 / extN b i) * qLL a d m tp (LqProof.RN d b) (WN a d b) (seqN p) n i := by
    rw [ht3, v3]; simp only [ev_mul, ev_r, xev, v2]
  -- step 4: the branch
  have q10 : qlKeep 10 := by unfold qlKeep jcKeep; omega
  have q14 : qlKeep 14 := by unfold qlKeep jcKeep; omega
  have q100 : qlKeep 100 := by unfold qlKeep jcKeep; omega
  have q101 : qlKeep 101 := by unfold qlKeep jcKeep; omega
  obtain ⟨u, eu, vu, szu, fu, mu, pu, ou, cu, hhu, costu⟩ :=
    branch_spec2 inp ω a d tp hd hda b p hb hp hm i hi B t3
      (by rw [k3 10 (by norm_num) q10 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h10])
      (by rw [k3 14 (by norm_num) q14 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h14])
      (by rw [k3 100 (by norm_num) q100 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        h100])
      (by rw [k3 101 (by norm_num) q101 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        h101]) r121
      (by rw [hm3]; exact hp8) (fun k hk _ => by rw [hm3]; exact hW8 k hk)
      (fun k hk _ => by rw [hm3]; exact hR8 k hk)
      (by rw [hm3]; exact hb8 i hi) (by omega) (by omega) hWNB hRNB
      (fun l => by have := hpL' l; omega) (by omega)
      (by rw [hB]; exact Nat.mul_le_mul_left _ (by omega)) (by rw [← hW]; omega) hq
      (by rw [ht3, hh3, hh2])
  have ku : ∀ x < 1000, psKeep2 x → x ≠ 122 → x ≠ 123 → x ≠ 128 → x ≠ 121 →
      u.regs x = t.regs x := fun x hx hk a c d' e =>
    by rw [fu x hx hk a c d', k3 x hx hk.1 hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2 e]
  have u101 : u.regs 101 = i := by
    rw [ku 101 (by norm_num) (psKeep2_of 101 (by omega)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), h101]
  -- step 5: r129 := b_i
  have hbu : u.mem ((8 * i + 0 : ℕ) : ℤ) = extN b i := by
    rw [mu _ (by omega) (by omega), hm3]; exact hbi8
  obtain ⟨ev5, sz5⟩ := ld_addr u 8 0 101 i (extN b i) W u101 (by norm_num) (by omega) hbu
    (by omega)
  set t5 := setS inp ω 129 (.ld (addrE 8 0 101)) u with ht5
  obtain ⟨_, v5, f5, m5, p5, o5, c5, hh5, cost5⟩ := setS_spec inp ω 129 _ u wa (hTB 129 (by norm_num))
  have cst5 : t5.cost ≤ u.cost + 8 * (2 * W + 6) := by
    have := setS_cost_le inp ω 129 _ u wa (hTB 129 (by norm_num)) W sz5
    have hn : (Ex.ld (addrE 8 0 101)).nodes = 8 := rfl
    rw [hn] at this; exact this
  -- step 6: restore machine i
  obtain ⟨t6, e6, m6, f6, p6, o6, c6, hh6, cost6⟩ :=
    updSt_spec inp ω a d 129 hd hda (by norm_num) (by norm_num) (by norm_num) i (extN b i)
      (hextpos i hi) B (by omega) (by omega) (hwr i hi).1 (hwr i hi).2 (by omega) t5
      (by rw [ht5, f5 101 (hTB 101 (by norm_num)) (by norm_num), u101]) (by rw [ht5, v5, ev5])
      (by rw [ht5, hh5, hhu])
  have hm6 : t6.mem = t.mem := by
    ext z; rw [m6 z]; unfold updMem
    split_ifs with h4 h3
    · subst h4; exact (hR8 i hi).symm
    · subst h3; exact (hW8 i hi).symm
    · rw [ht5, m5, mu z h3 h4, hm3]
  have r128 : t6.regs 128 = qPayL a d tp m n b p i := by
    rw [f6 128 (by norm_num) (by norm_num) (by norm_num), ht5, f5 128 (hTB 128 (by norm_num))
      (by norm_num), vu]
  -- step 7: output
  obtain ⟨t8, e8, o8, f8, m8, p8, c8, hh8, cost8⟩ :=
    wrRat_spec inp ω 128 130 131 132 133 134 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ t6 r128 hh6
  have keep : ∀ x, (x = 10 ∨ x = 14 ∨ x = 100 ∨ x = 101) → t8.regs x = t.regs x := by
    intro x hx
    have hx' : x < 1000 := by omega
    rw [f8 x hx' (by omega) (by omega) (by omega) (by omega) (by omega),
      f6 x hx' (by omega) (by omega), ht5, f5 x (hTB x hx') (by omega),
      ku x hx' (psKeep2_of x (by omega)) (by omega) (by omega) (by omega) (by omega)]
  refine ⟨t8, Exec.seq (exec_set 129 _ t wa (hTB 129 (by norm_num))) (Exec.seq e2
    (Exec.seq (exec_set 121 _ t2 wm (hTB 121 (by norm_num))) (Exec.seq eu
    (Exec.seq (exec_set 129 _ u wa (hTB 129 (by norm_num))) (Exec.seq e6 e8))))), ?_,
    by rw [m8, hm6], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [o8, o6, ht5, o5, ou, ht3, o3, o2, ht1, o1]
  · rw [keep 10 (by omega), h10]
  · rw [keep 14 (by omega), h14]
  · rw [keep 100 (by omega), h100]
  · rw [keep 101 (by omega), h101]
  · rw [p8, p6, ht5, p5, pu, ht3, p3, p2, ht1, p1]
  · rw [c8, c6, ht5, c5, cu, ht3, c3, c2, ht1, c1]
  · have hsz8 : (ratSize (qPayL a d tp m n b p i) + 1) ^ 2 ≤ (W + 1) ^ 2 :=
      Nat.pow_le_pow_left (by rw [hW]; omega) 2
    unfold MCf2 MCB
    rw [← hL, ← hB, ← hW]
    omega

end PayProgL

end

-- ===== Solutions.Work.PayFinal2 =====
section
/-!
# The payment program of the `ℓq` mechanism
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM OnlineSelfishLB RamKit CMProof LqProof MeasureTheory

namespace PayProgL

open PayProg

def preP2 (a d : ℕ) : St := .seq readPay (.seq (sSet 100 (.r 11)) (.seq (roundAll2 a d) kLoop))

theorem preP2_spec (a d : ℕ) (hd : 1 ≤ d) (hda : d ≤ a) (ω : ℕ → Bool) {m n : ℕ}
    (b : Fin m → ℚ) (p : Fin n → ℚ) (hm : 0 < m) (hb : ∀ i, 0 < b i) :
    ∃ s : State, Exec (paymentCode m n b p) ω (preP2 a d) initState s ∧
      s.regs 10 = m ∧ s.regs 100 = n ∧ s.regs 14 = ((numGroups m : ℕ) : ℚ) ∧
      (∀ i < m, s.mem ((8 * i : ℕ) : ℤ) = extN b i) ∧
      (∀ i < m, s.mem ((8 * i + 3 : ℕ) : ℤ) = WN a d b i) ∧
      (∀ i < m, s.mem ((8 * i + 4 : ℕ) : ℤ) = LqProof.RN d b i) ∧
      (∀ l < n, s.mem ((8 * l + 1 : ℕ) : ℤ) = seqN p l) ∧
      s.out = [] ∧ s.coins = 0 ∧ s.halted = false ∧
      s.cost ≤ 200000 * ((paymentCode m n b p).length + 1) ^ 3 +
        3 * (2 * ((paymentCode m n b p).length + 4) + 6) +
        200000 * ((paymentCode m n b p).length + a + 3) ^ 4 +
        1000 * ((paymentCode m n b p).length + 3) ^ 2 := by
  have hTB : ∀ x < 1000, x < TB := fun x hx => by unfold TB; omega
  have hmL := pm_le_len b p
  have hnL := pn_le_len b p
  have hbL := pb_size_le b p
  obtain ⟨s1, e1, r10, r11, mb, mp, p1, rk1, o1, c1, h1, cost1⟩ :=
    readPay_spec (paymentCode m n b p) ω m n b p [] initState (by simp [initState]) rfl
  set L := (paymentCode m n b p).length with hL
  have w11 : (Ex.r 11).wf TB := by simp [Ex.wf, hTB]
  set s2 := setS (paymentCode m n b p) ω 100 (.r 11) s1 with hs2
  obtain ⟨_, v2, rk2, m2, p2, o2, c2, h2, cost2⟩ :=
    setS_spec (paymentCode m n b p) ω 100 (.r 11) s1 w11 (hTB 100 (by norm_num))
  have hb1 : ∀ i < m, s2.mem ((8 * i : ℕ) : ℤ) = extN b i := by
    intro i hi; rw [hs2, m2, mb ⟨i, hi⟩]; simp [extN, hi]
  have hbpos : ∀ i < m, 0 < extN b i := by intro i hi; simp [extN, hi, hb]
  have hbB : ∀ i < m, ratSize (extN b i) ≤ L + a + 2 := by
    intro i hi; have := hbL ⟨i, hi⟩; simp only [extN, dif_pos hi]; omega
  have r10_2 : s2.regs 10 = m := by rw [hs2, rk2 10 (hTB 10 (by norm_num)) (by norm_num), r10]
  obtain ⟨s3, e3, mW, mR, mkeep, rk3, p3, o3, c3, h3, cost3⟩ :=
    roundAll2_spec (paymentCode m n b p) ω a d m (L + a + 2) hd hda (by omega) (extN b) s2 r10_2
      (by omega) hb1 hbpos hbB (by rw [hs2, h2, h1])
  have r10_3 : s3.regs 10 = m := by
    rw [rk3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), r10_2]
  obtain ⟨s4, e4, r14, rk4, m4, p4, o4, c4, h4, cost4⟩ :=
    kLoop_spec (paymentCode m n b p) ω m (L + 2) s3 r10_3 hm (by omega) h3
  refine ⟨s4, Exec.seq e1 (Exec.seq (exec_set 100 _ s1 w11 (hTB 100 (by norm_num)))
    (Exec.seq e3 e4)), ?_, ?_, r14, ?_, ?_, ?_, ?_, ?_, ?_, h4, ?_⟩
  · rw [rk4 10 (by norm_num) (by norm_num) (by norm_num), r10_3]
  · rw [rk4 100 (by norm_num) (by norm_num) (by norm_num),
      rk3 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hs2, v2]
    simp only [ev_r]; exact r11
  · intro i hi
    rw [m4, mkeep _ (fun i' _ => ⟨by omega, by omega⟩), hb1 i hi]
  · intro i hi; rw [m4, mW i hi]; rfl
  · intro i hi; rw [m4, mR i hi]; rfl
  · intro l hl
    rw [m4, mkeep _ (fun i _ => ⟨by omega, by omega⟩), hs2, m2, mp ⟨l, hl⟩]
    simp [seqN, hl]
  · rw [o4, o3, hs2, o2, o1]; rfl
  · rw [c4, c3, hs2, c2, c1]; rfl
  · have c0 : initState.cost = 0 := rfl
    have ce : (Ex.r 11).cost s1 ≤ 1 * (2 * (L + 4) + 6) := by
      have := Ex.cost_le (Ex.r 11) s1 (L + 4)
        (by simp only [SzLe_r, r11, ratSize_nat]; have := Nat.size_le.mpr (show n < 2 ^ L from
              lt_of_le_of_lt hnL Nat.lt_two_pow_self); omega)
      exact this
    have hc2 : s2.cost = s1.cost + (Ex.r 11).cost s1 := by rw [hs2, cost2]
    rw [c0] at cost1
    have e3' : (L + a + 2 + 1) = L + a + 3 := by ring
    have e4' : (L + 2 + 1) = L + 3 := by ring
    rw [e3'] at cost3
    rw [e4'] at cost4
    omega

def preCostPL (a L : ℕ) : ℕ :=
  200000 * (L + 1) ^ 3 + 3 * (2 * (L + 4) + 6) + 200000 * (L + a + 3) ^ 4 + 1000 * (L + 3) ^ 2

def payBoundL (a L : ℕ) : ℕ :=
  preCostPL a L + L * (MCf2 a L + 4 * L + 26) + 3 * L + 11 + 1

def mainPL (a d : ℕ) (tp : Bool) : St := .seq (preP2 a d) (sFor 101 10 (machBody2 a d tp))

/-- The `ℓq` payment program. -/
def PPL (a d : ℕ) (tp : Bool) : Program := prog (mainPL a d tp)

theorem pay_runL (a d : ℕ) (hd : 1 ≤ d) (had : d ≤ a) (tp : Bool) {m n : ℕ} (b : Fin m → ℚ)
    (p : Fin n → ℚ) (hm : 0 < m) (hb : ∀ i, 0 < b i) (hp : ∀ j, 0 < p j) (ω : ℕ → Bool) :
    Halts (PPL a d tp) (paymentCode m n b p) ω ∧
      output (PPL a d tp) (paymentCode m n b p) ω =
        encRats (List.ofFn (fun i : Fin m => qPayL a d tp m n b p i.val)) ∧
      bitCost (PPL a d tp) (paymentCode m n b p) ω ≤ payBoundL a (paymentCode m n b p).length := by
  obtain ⟨s, es, r10, r100, r14, mb, mW, mR, mp, os, cs, hs, costs⟩ :=
    preP2_spec a d hd had ω b p hm hb
  have hmL := pm_le_len b p
  have hok := mach_ok2 a d tp hd had
  obtain ⟨s', ex, os', cs'⟩ := machLoop_gen (paymentCode m n b p) ω (machBody2 a d tp) m n
    ((numGroups m : ℕ) : ℚ) s.mem (fun i => qPayL a d tp m n b p i)
    (MCf2 a (paymentCode m n b p).length)
    (fun i hi t h10 h14 h100 h101 hmem hth => by
      obtain ⟨t', et, ot, mt, a10, a14, a100, a101, pt, ct, cost⟩ :=
        hok m n b p hm hb hp ω i hi t h10 h14 h100 h101 (by rw [hmem]; exact mb)
          (by rw [hmem]; exact mW) (by rw [hmem]; exact mR) (by rw [hmem]; exact mp) hth
      exact ⟨t', et, ot, by rw [mt, hmem], a10, a14, a100, a101, pt, ct, cost⟩)
    s r10 r14 r100 rfl hs
  obtain ⟨hH, hO, hC⟩ := prog_spec (s := mainPL a d tp) (Exec.seq es ex)
  refine ⟨hH, by rw [PPL, hO, os', os]; rfl, ?_⟩
  rw [PPL, hC]
  unfold payBoundL preCostPL
  have h2 : Nat.size m ≤ (paymentCode m n b p).length :=
    (Nat.size_le_size hmL).trans (Nat.size_le.mpr Nat.lt_two_pow_self)
  have h1 : m * (MCf2 a (paymentCode m n b p).length + 4 * Nat.size m + 26) ≤
      (paymentCode m n b p).length * (MCf2 a (paymentCode m n b p).length +
        4 * (paymentCode m n b p).length + 26) :=
    Nat.mul_le_mul hmL (by omega)
  omega

theorem pay_mainL (a d : ℕ) (hd : 1 ≤ d) (had : d ≤ a) (tp : Bool) {m n : ℕ} (b : Fin m → ℚ)
    (p : Fin n → ℚ) (hm : 0 < m) (hb : ∀ i, 0 < b i) (hp : ∀ j, 0 < p j) :
    (∀ᵐ ω ∂coinTape, Halts (PPL a d tp) (paymentCode m n b p) ω) ∧
    (∀ ω, Halts (PPL a d tp) (paymentCode m n b p) ω →
      (decodeAlloc m (output (PPL a d tp) (paymentCode m n b p) ω)).isSome) ∧
    (∀ i : Fin m,
      Integrable (fun ω => realizedPay m (output (PPL a d tp) (paymentCode m n b p) ω) i) coinTape ∧
      ∫ ω, realizedPay m (output (PPL a d tp) (paymentCode m n b p) ω) i ∂coinTape =
        ((LqProof.qPayL a d tp m n b p i.val : ℚ) : ℝ)) ∧
    ∫⁻ ω, bitCostE (PPL a d tp) (paymentCode m n b p) ω ∂coinTape ≤
      (payBoundL a (paymentCode m n b p).length : ENNReal) := by
  have hPM : IsProbabilityMeasure coinTape := by unfold coinTape; infer_instance
  have hrun := pay_runL a d hd had tp b p hm hb hp
  have hpay : ∀ ω (i : Fin m), realizedPay m (output (PPL a d tp) (paymentCode m n b p) ω) i =
      ((qPayL a d tp m n b p i.val : ℚ) : ℝ) := by
    intro ω i
    unfold realizedPay
    rw [(hrun ω).2.1, decodeAlloc_enc]
    rfl
  refine ⟨ae_of_all _ (fun ω => (hrun ω).1), fun ω _ => by rw [(hrun ω).2.1, decodeAlloc_enc]; rfl,
    fun i => ⟨?_, ?_⟩, ?_⟩
  · simp only [hpay]; exact integrable_const _
  · simp only [hpay]; rw [integral_const]; simp
  · calc ∫⁻ ω, bitCostE (PPL a d tp) (paymentCode m n b p) ω ∂coinTape
        ≤ ∫⁻ _ω, (payBoundL a (paymentCode m n b p).length : ENNReal) ∂coinTape := by
          apply lintegral_mono
          intro ω
          unfold bitCostE
          rw [if_pos (hrun ω).1]
          show ((bitCost _ _ ω : ℕ) : ENNReal) ≤
            ((payBoundL a (paymentCode m n b p).length : ℕ) : ENNReal)
          exact_mod_cast (hrun ω).2.2
      _ = _ := by simp

end PayProgL

end

-- ===== Solutions.Work.RamFee =====
section
/-!
# `feeCore`: the fee of job `j` in rational closed form

Inputs: `r10 = m`, `r11 = j`, `r13 = top`, `r14 = K`, `r15 = Λ`, `r17 = thr`, `r18 = S`;
`bN i` at `8i`, `sb i` at `8i+3`, `P l` at `8l+1`, `past l` at `8l+2`.
Output: `r70 = feeQ …`. Clobbers `20`, `70..82`.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM CMProof

namespace RamKit

noncomputable def loadQ (P past : ℕ → ℚ) (j : ℕ) (i : ℕ) : ℚ :=
  ∑ l ∈ Finset.range j, if past l = (i : ℚ) then P l else 0

noncomputable def vQ (m : ℕ) (bN sb : ℕ → ℚ) (top : ℚ) (k : ℕ) : ℚ :=
  (∑ i ∈ Finset.range m, if qr top k ≤ sb i then sb i / bN i else 0) / qS m sb (qr top k)

noncomputable def feeQ (m j K : ℕ) (bN sb P past : ℕ → ℚ) (top lam thr S : ℚ) : ℚ :=
  -(∑ i ∈ Finset.range m, (loadQ P past j i / bN i) * (if thr ≤ sb i then sb i / S else 0)) +
    ∑ k ∈ Finset.Icc 2 K, (if qr top k * lam < P j then
      (vQ m bN sb top k - vQ m bN sb top (k - 1)) * (qr top k * lam) else 0)

/-! ## The load of machine `i` (register 71) over the earlier jobs -/

def lC : Ex := .mul (.sub (.ld (addrE 8 2 20)) (.r 71)) (.sub (.ld (addrE 8 2 20)) (.r 71))
def lE : Ex := .add (.r 72) (.ld (addrE 8 1 20))
def loadLoop : St := ifLoop 20 11 72 0 lC lE (.r 72)

/-! ## Part A: `r81 = ∑_{i<m} (load_i / b_i) · x_i` -/

def aE : Ex := .sub (.r 17) (.ld (addrE 8 3 71))
def aF : Ex := .add (.r 81) (.mul (.div (.r 72) (.ld (addrE 8 0 71))) (.div (.ld (addrE 8 3 71)) (.r 18)))
def bodyA : St := .seq loadLoop (sIf aE (sSet 81 aF) (.code []))
def partA : St := .seq (sSet 81 (.c 0)) (sFor 71 10 bodyA)

noncomputable def Asum (j : ℕ) (bN sb P past : ℕ → ℚ) (thr S : ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range k, (loadQ P past j i / bN i) * (if thr ≤ sb i then sb i / S else 0)

/-! ## `if e > 0 then r[d] := f` -/

/-! ## Part B: `r80 = ∑_{k=2}^{K} [r_k Λ < p_j] (V_k − V_{k−1}) r_k Λ` -/

def pbE : Ex := .sub (.ld (addrE 8 1 11)) (.mul (.r 75) (.r 15))
def pbF : Ex := .add (.r 80) (.mul (.sub (.div (.r 78) (.r 79)) (.div (.r 76) (.r 77)))
  (.mul (.r 75) (.r 15)))
def bodyB : St :=
  .seq (sSet 75 (.div (.r 74) (.c 2))) (.seq (uLoop 74 76) (.seq (sLoop 74 77)
    (.seq (uLoop 75 78) (.seq (sLoop 75 79) (.seq (sIf pbE (.code []) (sSet 80 pbF))
      (sSet 74 (.r 75)))))))
def partB : St :=
  .seq (sSet 80 (.c 0)) (.seq (sSet 74 (.r 13)) (.seq (sSet 73 (.sub (.r 14) (.c 1)))
    (sFor 82 73 bodyB)))

noncomputable def gB (m j : ℕ) (bN sb P : ℕ → ℚ) (top lam : ℚ) (k : ℕ) : ℚ :=
  if qr top k * lam < P j then (vQ m bN sb top k - vQ m bN sb top (k - 1)) * (qr top k * lam)
  else 0

noncomputable def Bpart (m j : ℕ) (bN sb P : ℕ → ℚ) (top lam : ℚ) (n : ℕ) : ℚ :=
  ∑ x ∈ Finset.range n, gB m j bN sb P top lam (x + 2)

/-- The fee routine: `r81 := Asum` (part A), `r80 := Bpart` (part B), `r70 := (0 - r81) + r80`. -/
def feeCore : St := .seq partA (.seq partB (sSet 70 (.add (.sub (.c 0) (.r 81)) (.r 80))))

end RamKit

end

-- ===== Solutions.Work.RamDiverge =====
section
/-!
# Divergence of a while loop

If every reachable iteration of a while loop takes the body branch, the compiled program never
halts.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

end RamKit

end

-- ===== Solutions.Work.RamSamp =====
section
/-!
# The rejection sampler on the RAM

Registers: `31 = N` (accept below `N`), `32 = D` (bits per try), `33` accept flag, `34` value,
`35` power of two, `36` counter, `37` coin bit.
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM

namespace RamKit

end RamKit

end

-- ===== Solutions.Work.SamplerProb =====
section
/-!
# Probability of a block rejection sampler on the fair-coin tape

The coin tape is cut into consecutive blocks of `D` bits; block `t` encodes the number
`bv D ω t = ∑_{j<D} ω(tD+j) 2^j`. A rejection sampler accepts the first block whose value is
below `N`. Under `coinTape` the blocks are i.i.d. uniform, so the accepted value is uniform on
`[0,N)`, acceptance happens a.s., and the expected number of tries is `2^D / N`.
-/

open MeasureTheory ProbabilityTheory BlottoFPTAS.Main.BitRAM

namespace SamplerProb

/-- Blocks of `D` consecutive coins. -/
def blocks (D : ℕ) (ω : ℕ → Bool) : ℕ → Fin D → Bool := fun t j => ω (t * D + j)

/-- Value of a block, least significant bit first. -/
def val {D : ℕ} (x : Fin D → Bool) : ℕ := ∑ j : Fin D, (if x j then 2 ^ (j : ℕ) else 0)

/-- The number of tries, as a tail sum: `τ + 1` if block `τ` is the first accepted one, `⊤` if no
block is ever accepted. -/
noncomputable def tries {D : ℕ} (N : ℕ) (x : ℕ → Fin D → Bool) : ENNReal :=
  ∑' t, Set.indicator {x : ℕ → Fin D → Bool | ∀ i < t, N ≤ val (x i)} 1 x

/-! ## Transfer to the coin tape -/

end SamplerProb

end

-- ===== Solutions.Work.ArrFull =====
section
/-!
# The arrival program of the certified mechanism
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM OnlineSelfishLB RamKit CMProof MeasureTheory

namespace ArrProg

end ArrProg

end

-- ===== Solutions.Work.PolyFinal =====
section
/-!
# `certMech` is implemented in polynomial expected bit time
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM OnlineSelfishLB RamKit CMProof MeasureTheory

namespace PolyFinal

theorem WM_le (B : ℕ) : PayProg.WM B ≤ 16 * (B + 3) ^ 4 := by
  have e1 : PayProg.WM B = 16 * B ^ 4 + 24 * B ^ 3 + 48 * B ^ 2 + 82 * B + 52 := by
    unfold PayProg.WM PayProg.QLB psAcc; ring
  have e2 : (B + 3) ^ 4 = B ^ 4 + 12 * B ^ 3 + 54 * B ^ 2 + 108 * B + 81 := by ring
  rw [e1, e2]; omega

end PolyFinal

end

-- ===== Solutions.Work.PolyFinal2 =====
section
/-!
# The `ℓq` payment program runs in polynomial bit time (for fixed `a`)
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM OnlineSelfishLB RamKit CMProof

namespace PayProgL

open PayProg

theorem MCB_le (B : ℕ) : MCB B ≤ 100000000000 * (B + 3) ^ 10 := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B + 3 := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by omega
  obtain ⟨W, hW⟩ : ∃ W, W = WM B := ⟨_, rfl⟩
  have hWY : W ≤ 16 * Y ^ 4 := by rw [hW, hY]; exact PolyFinal.WM_le _
  have y3 : (B + 1) ^ 3 ≤ Y ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have y1 : Y ≤ Y ^ 10 := Nat.le_self_pow (by norm_num) Y
  have y310 : Y ^ 3 ≤ Y ^ 10 := Nat.pow_le_pow_right hY1 (by norm_num)
  have y410 : Y ^ 4 ≤ Y ^ 10 := Nat.pow_le_pow_right hY1 (by norm_num)
  have y510 : Y ^ 5 ≤ Y ^ 10 := Nat.pow_le_pow_right hY1 (by norm_num)
  have y810 : Y ^ 8 ≤ Y ^ 10 := Nat.pow_le_pow_right hY1 (by norm_num)
  have y910 : Y ^ 9 ≤ Y ^ 10 := Nat.pow_le_pow_right hY1 (by norm_num)
  have hY4 : 1 ≤ Y ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hsq : (W + 1) ^ 2 ≤ 289 * Y ^ 8 := by
    calc (W + 1) ^ 2 ≤ (17 * Y ^ 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 289 * Y ^ 8 := by ring
  have hcnt : cntCost B W vB ≤ 6600 * Y ^ 5 := by
    unfold cntCost
    have hn : vB.nodes = 12 := rfl
    rw [hn]
    calc (B + 4) * ((12 + 12) * (2 * (4 * W) + 6) + 4 * W + 20)
        ≤ (2 * Y) * (3300 * Y ^ 4) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6600 * Y ^ 5 := by ring
  unfold MCB brCost2
  rw [← hW, ← hY]
  omega

theorem payBoundL_le (a : ℕ) : ∃ C K : ℕ, ∀ L, payBoundL a L ≤ C * (L + 1) ^ K := by
  refine ⟨1000000000000 * (13 * a + 39) ^ 10, 11, fun L => ?_⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 13 * a + 39 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = L + 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (a + 1) * (L + 10) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = Q * U := ⟨_, rfl⟩
  have hU1 : 1 ≤ U := by omega
  have hQU : U ≤ V := by rw [hV]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hBV : B + 3 ≤ V := by
    have h1 : (a + 1) * (L + 10) ≤ (a + 1) * (10 * U) := Nat.mul_le_mul_left _ (by omega)
    have e1 : (a + 1) * (10 * U) = 10 * (a * U) + 10 * U := by ring
    have e2 : Q * U = 13 * (a * U) + 39 * U := by rw [hQ]; ring
    have h3 : U ≤ a * U + U := by omega
    rw [hV, hB]; omega
  have haV : L + a + 3 ≤ V := by
    have e2 : Q * U = 13 * (a * U) + 39 * U := by rw [hQ]; ring
    have h3 : a ≤ a * U := Nat.le_mul_of_pos_right _ (by omega)
    rw [hV]; omega
  have hV1 : 1 ≤ V := by omega
  have v1 : V ≤ V ^ 10 := Nat.le_self_pow (by norm_num) V
  have v2 : V ^ 2 ≤ V ^ 10 := Nat.pow_le_pow_right hV1 (by norm_num)
  have v3 : V ^ 3 ≤ V ^ 10 := Nat.pow_le_pow_right hV1 (by norm_num)
  have v4 : V ^ 4 ≤ V ^ 10 := Nat.pow_le_pow_right hV1 (by norm_num)
  have hMC : MCf2 a L ≤ 100000000000 * V ^ 10 := by
    unfold MCf2
    rw [← hB]
    exact (MCB_le B).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBV 10))
  have hpre : preCostPL a L ≤ 500000 * V ^ 10 := by
    unfold preCostPL
    have a1 : (L + 1) ^ 3 ≤ V ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have a2 : (L + a + 3) ^ 4 ≤ V ^ 4 := Nat.pow_le_pow_left haV 4
    have a3 : (L + 3) ^ 2 ≤ V ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  obtain ⟨P, hP⟩ : ∃ P, P = Q ^ 10 * U ^ 11 := ⟨_, rfl⟩
  have hUV : U * V ^ 10 = P := by rw [hP, hV]; ring
  have hV10P : V ^ 10 ≤ P := by
    rw [← hUV]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hUVP : U * V ≤ P := by rw [← hUV]; exact Nat.mul_le_mul_left _ v1
  have hUP : U ≤ P := hQU.trans (v1.trans hV10P)
  have hm : L * (MCf2 a L + 4 * L + 26) ≤ U * (100000000000 * V ^ 10 + 30 * V) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e : U * (100000000000 * V ^ 10 + 30 * V) = 100000000000 * (U * V ^ 10) + 30 * (U * V) := by
    ring
  have hgoal : 1000000000000 * Q ^ 10 * (L + 1) ^ 11 = 1000000000000 * P := by
    rw [hP, hU]; ring
  rw [← hQ, hgoal]
  unfold payBoundL
  omega

end PayProgL

end

-- ===== Solutions.Work.PayRefL =====
section
/-!
# `(lqMech (a/d) d top m).pay = qPayL`
-/

open OnlineSelfishLB Finset CMProof

namespace LqProof

variable {m : ℕ}

theorem roundOf_updL (d : ℕ) (b : Fin m → ℚ) (hb : ∀ i, 0 < b i) (i : Fin m) (x : ℚ) (hx : 0 < x) :
    RoundOf m (fun k => dRound d (Function.update (fun k => (b k : ℝ)) i (x : ℝ) k))
      (sbUpd (RN d b) i.val (dRoundQ d x)) := by
  refine ⟨fun k => dRound_pos d _, fun k => ?_⟩
  by_cases hk : k = i
  · subst hk
    simp only [sbUpd, if_true, Function.update_self]
    rw [roundSpeed_dRound, dRound_cast d x hx]
  · have hk' : k.val ≠ i.val := fun h => hk (Fin.ext h)
    simp only [sbUpd, if_neg hk', Function.update_of_ne hk]
    exact (roundOf_d d b hb).2 k

theorem wOf_updL (a d : ℕ) (hd : 1 ≤ d) (b : Fin m → ℚ) (hb : ∀ i, 0 < b i) (i : Fin m) (x : ℚ)
    (hx : 0 < x) :
    WOf m ((a : ℝ) / d) (fun k => dRound d (Function.update (fun k => (b k : ℝ)) i (x : ℝ) k))
      (sbUpd (WN a d b) i.val (wQ a d x)) := by
  intro k
  by_cases hk : k = i
  · subst hk
    simp only [sbUpd, if_true, Function.update_self]
    exact (wQ_cast a d hd x hx).symm
  · have hk' : k.val ≠ i.val := fun h => hk (Fin.ext h)
    simp only [sbUpd, if_neg hk', Function.update_of_ne hk]
    exact wOf_d a d hd b hb k

theorem expLoad_refL (hm : 0 < m) (a d : ℕ) (hd : 1 ≤ d) (tp : Bool) {n : ℕ} (b : Fin m → ℚ)
    (hb : ∀ i, 0 < b i) (p : Fin n → ℚ) (hp : ∀ j, 0 < p j) (i : Fin m) :
    expLoad (lqAlg ((a : ℝ) / d) d tp (m := m)) (fun i => (b i : ℝ)) (fun j => (p j : ℝ)) i =
      ((qLL a d m tp (RN d b) (WN a d b) (seqN p) n i.val : ℚ) : ℝ) := by
  rw [expLoad_lq hm _ d tp _ _ (fun j => by exact_mod_cast hp j) i]
  unfold qLL lqX
  push_cast
  rw [Finset.sum_range (fun j => ((seqN p j : ℚ) : ℝ) *
    ((qFracL a d m tp (RN d b) (WN a d b) (seqN p) j i.val : ℚ) : ℝ))]
  apply Finset.sum_congr rfl
  intro j _
  rw [extendSeq_cast p, lqFrac_ref hm a d hd tp _ _ _ _ (roundOf_d d b hb) (wOf_d a d hd b hb)
    (fun k _ => (WN_pos a d b k).le) j i]
  congr 1
  simp [seqN, j.isLt]

theorem atLoad_refL (hm : 0 < m) (a d : ℕ) (hd : 1 ≤ d) (tp : Bool) {n : ℕ} (b : Fin m → ℚ)
    (hb : ∀ i, 0 < b i) (p : Fin n → ℚ) (hp : ∀ j, 0 < p j) (i : Fin m) (z : ℤ) :
    atLoad (lqAlg ((a : ℝ) / d) d tp (m := m)) (fun i => (b i : ℝ)) (fun j => (p j : ℝ)) i
        ((2 : ℝ) ^ z) =
      ((qLU a d m tp b (seqN p) n i.val ((2 : ℚ) ^ (-z)) : ℚ) : ℝ) := by
  unfold atLoad
  have hx : (1 / (2 : ℝ) ^ z) = (((2 : ℚ) ^ (-z) : ℚ) : ℝ) := by
    push_cast; rw [zpow_neg, one_div]
  have hx0 : (0 : ℚ) < (2 : ℚ) ^ (-z) := by positivity
  rw [hx, expLoad_lq hm _ d tp _ _ (fun j => by exact_mod_cast hp j) i]
  unfold qLU qLL lqX
  push_cast
  rw [Finset.sum_range (fun j => ((seqN p j : ℚ) : ℝ) *
    ((qFracL a d m tp (sbUpd (RN d b) i.val (dRoundQ d ((2 : ℚ) ^ (-z))))
      (sbUpd (WN a d b) i.val (wQ a d ((2 : ℚ) ^ (-z)))) (seqN p) j i.val : ℚ) : ℝ))]
  have hcast : (((2 : ℚ) ^ (-z) : ℚ) : ℝ) = (2 : ℝ) ^ (-z) := by push_cast; rfl
  have hR := roundOf_updL d b hb i _ hx0
  have hW := wOf_updL a d hd b hb i _ hx0
  rw [hcast] at hR hW
  apply Finset.sum_congr rfl
  intro j _
  rw [extendSeq_cast p, lqFrac_ref hm a d hd tp _ _ _ _ hR hW (fun k _ => by
      unfold sbUpd; split_ifs
      · unfold wQ; positivity
      · exact (WN_pos a d b k).le) j i]
  congr 1
  simp [seqN, j.isLt]

theorem pay_refL (hm : 0 < m) (a d : ℕ) (hd : 1 ≤ d) (had : d ≤ a) (tp : Bool) (n : ℕ)
    (b : Fin m → ℚ) (hb : ∀ i, 0 < b i) (p : Fin n → ℚ) (hp : ∀ j, 0 < p j) (i : Fin m) :
    (lqMech ((a : ℝ) / d) d tp m).pay (fun i => (b i : ℝ)) n (fun j => (p j : ℝ)) i =
      ((qPayL a d tp m n b p i.val : ℚ) : ℝ) := by
  have hb' : ∀ i, 0 < (fun i => (b i : ℝ)) i := fun i => by simp only; exact_mod_cast hb i
  have hp' : ∀ j, 0 < (fun j => (p j : ℝ)) j := fun j => by simp only; exact_mod_cast hp j
  have H := pay_closed_lq hm (gam_pos' a d hd had) hd tp _ hb' n _ hp' i
  simp only at H
  rw [H]
  have hbi : extN b i.val = b i := by simp [extN, i.isLt]
  have hc : (1 : ℝ) / (b i : ℝ) = ((1 / extN b i.val : ℚ) : ℝ) := by rw [hbi]; push_cast; rfl
  have hcpos : (0 : ℚ) < 1 / extN b i.val := by rw [hbi]; exact one_div_pos.mpr (hb i)
  have hLc : atLoad (lqAlg ((a : ℝ) / d) d tp (m := m)) (fun i => (b i : ℝ))
      (fun j => (p j : ℝ)) i (1 / (b i : ℝ)) =
        ((qLL a d m tp (RN d b) (WN a d b) (seqN p) n i.val : ℚ) : ℝ) := by
    unfold atLoad
    have : Function.update (fun i => (b i : ℝ)) i (1 / (1 / (b i : ℝ))) = fun i => (b i : ℝ) := by
      rw [one_div_one_div]; exact Function.update_eq_self i _
    rw [this, expLoad_refL hm a d hd tp b hb p hp i]
  rw [hLc, hc, int_clog_cast _ hcpos]
  unfold qPayL
  push_cast
  congr 1
  split_ifs with h1 h2 h2
  · push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [atLoad_refL hm a d hd tp b hb p hp i]
  · exfalso; apply h2
    have : ((1 : ℚ) : ℝ) ≤ ((1 / extN b i.val : ℚ) : ℝ) := by push_cast; exact h1
    exact_mod_cast this
  · exfalso; apply h1
    have : ((1 : ℚ) : ℝ) ≤ ((1 / extN b i.val : ℚ) : ℝ) := by exact_mod_cast h2
    push_cast at this; exact this
  · push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [atLoad_refL hm a d hd tp b hb p hp i, neg_neg]

end LqProof

end

-- ===== Solutions.Work.FinalPayL =====
section
/-!
# The payment half of `IsPolyTimeImpl` for the `ℓq` mechanism
-/

open BlottoFPTAS.Main BlottoFPTAS.Main.BitRAM OnlineSelfishLB MeasureTheory

namespace PayProgL

theorem pay_partL (a d : ℕ) (hd : 1 ≤ d) (had : d ≤ a) (tp : Bool) :
    ∃ (Pp : Program) (C K : ℕ), ∀ m : ℕ, 0 < m →
      ∀ (n : ℕ) (b : Fin m → ℚ) (p : Fin n → ℚ), (∀ i, 0 < b i) → (∀ j, 0 < p j) →
        (∀ᵐ ω ∂coinTape, Halts Pp (paymentCode m n b p) ω) ∧
        (∀ ω, Halts Pp (paymentCode m n b p) ω →
          (decodeAlloc m (output Pp (paymentCode m n b p) ω)).isSome) ∧
        (∀ i : Fin m,
          Integrable (fun ω => realizedPay m (output Pp (paymentCode m n b p) ω) i) coinTape ∧
          ∫ ω, realizedPay m (output Pp (paymentCode m n b p) ω) i ∂coinTape =
            (lqMech ((a : ℝ) / d) d tp m).pay (fun i => (b i : ℝ)) n (fun j => (p j : ℝ)) i) ∧
        ∫⁻ ω, bitCostE Pp (paymentCode m n b p) ω ∂coinTape ≤
          (C : ENNReal) * (((paymentCode m n b p).length : ENNReal) + 1) ^ K := by
  obtain ⟨C, K, hCK⟩ := payBoundL_le a
  refine ⟨PPL a d tp, C, K, fun m hm n b p hb hp => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := pay_mainL a d hd had tp b p hm hb hp
  refine ⟨h1, h2, fun i => ⟨(h3 i).1, (h3 i).2.trans
    (LqProof.pay_refL hm a d hd had tp n b hb p hp i).symm⟩, h4.trans ?_⟩
  have := hCK (paymentCode m n b p).length
  have : ((payBoundL a (paymentCode m n b p).length : ℕ) : ENNReal) ≤
      ((C * ((paymentCode m n b p).length + 1) ^ K : ℕ) : ENNReal) := by exact_mod_cast this
  refine this.trans (le_of_eq ?_)
  push_cast; rfl

end PayProgL

end


-- ===== final =====
open OnlineSelfishLB BlottoFPTAS.Main.BitRAM MeasureTheory

theorem solution :
    ∀ (a d : ℕ), 1 ≤ d → d ≤ a → ∀ top : Bool,
      ∃ (Pp : Program) (C K : ℕ), ∀ m : ℕ, 0 < m →
        ∀ (n : ℕ) (b : Fin m → ℚ) (p : Fin n → ℚ), (∀ i, 0 < b i) → (∀ j, 0 < p j) →
          (∀ᵐ ω ∂coinTape, Halts Pp (paymentCode m n b p) ω) ∧
          (∀ ω, Halts Pp (paymentCode m n b p) ω →
            (decodeAlloc m (output Pp (paymentCode m n b p) ω)).isSome) ∧
          (∀ i : Fin m,
            Integrable (fun ω => realizedPay m (output Pp (paymentCode m n b p) ω) i) coinTape ∧
            ∫ ω, realizedPay m (output Pp (paymentCode m n b p) ω) i ∂coinTape =
              (lqMech ((a : ℝ) / d) d top m).pay (fun i => (b i : ℝ)) n (fun j => (p j : ℝ)) i) ∧
          ∫⁻ ω, bitCostE Pp (paymentCode m n b p) ω ∂coinTape ≤
            (C : ENNReal) * (((paymentCode m n b p).length : ENNReal) + 1) ^ K := by
  intro a d hd had top
  exact PayProgL.pay_partL a d hd had top
