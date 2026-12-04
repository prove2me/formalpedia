-- Prove2me | solution 1 for MatrixSenseRank.Testing.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T14:02:06.966151+00:00
-- url     : https://prove2.me/submissions/4eb8271b-0976-4201-a978-f10f82ebbf8f

import Definitions.hex_5e.hex_d0.Def_PNormReg_Machine
import Mathlib
import Definitions.hex_5d.hex_b6.Def_MatrixSenseRank_Testing_Supplement_Computation

section
/-! A small structured language, compiled to `PNormReg` programs.  Its semantics is a total
function on (real registers, pointer registers, real memory); integer memory is read only. -/

set_option autoImplicit false
open MeasureTheory

namespace MatrixSenseRank.Testing.Supplement.Dev.Rec

open PNormReg

structure St where
  r : ℕ → ℝ
  p : ℕ → ℤ
  m : ℤ → ℝ

inductive Op where
  | const (d : ℕ) (q : ℚ)
  | add (d i j : ℕ)
  | sub (d i j : ℕ)
  | mul (d i j : ℕ)
  | div (d i j : ℕ)
  | load (d q : ℕ)
  | store (q i : ℕ)
  | pset (q : ℕ) (c : ℤ)
  | pcopy (q q' : ℕ)
  | pinc (q : ℕ)
  | padd (d a b : ℕ)
  | psub (d a b : ℕ)
  | iload (d a : ℕ)
  | preal (d a : ℕ)

noncomputable def Op.toInstr : Op → Instr
  | .const d q => .core (.const d (q : ℝ))
  | .add d i j => .core (.add d i j)
  | .sub d i j => .core (.sub d i j)
  | .mul d i j => .core (.mul d i j)
  | .div d i j => .core (.div d i j)
  | .load d q => .core (.load d q)
  | .store q i => .core (.store q i)
  | .pset q c => .core (.pset q c)
  | .pcopy q q' => .core (.pcopy q q')
  | .pinc q => .core (.pinc q)
  | .padd d a b => .pointerAdd d a b
  | .psub d a b => .pointerSub d a b
  | .iload d a => .integerLoad d a
  | .preal d a => .pointerReal d a

noncomputable def Op.exec (I : ℤ → ℤ) : Op → St → St
  | .const d q, s => { s with r := Function.update s.r d (q : ℝ) }
  | .add d i j, s => { s with r := Function.update s.r d (s.r i + s.r j) }
  | .sub d i j, s => { s with r := Function.update s.r d (s.r i - s.r j) }
  | .mul d i j, s => { s with r := Function.update s.r d (s.r i * s.r j) }
  | .div d i j, s => { s with r := Function.update s.r d (s.r i / s.r j) }
  | .load d q, s => { s with r := Function.update s.r d (s.m (s.p q)) }
  | .store q i, s => { s with m := Function.update s.m (s.p q) (s.r i) }
  | .pset q c, s => { s with p := Function.update s.p q c }
  | .pcopy q q', s => { s with p := Function.update s.p q (s.p q') }
  | .pinc q, s => { s with p := Function.update s.p q (s.p q + 1) }
  | .padd d a b, s => { s with p := Function.update s.p d (s.p a + s.p b) }
  | .psub d a b, s => { s with p := Function.update s.p d (s.p a - s.p b) }
  | .iload d a, s => { s with p := Function.update s.p d (I (s.p a)) }
  | .preal d a, s => { s with r := Function.update s.r d (s.p a : ℝ) }

inductive Stmt where
  | op (o : Op)
  | seq (a b : Stmt)
  /-- `while p[i] < p[n] do body; p[i]++` -/
  | loop (i n : ℕ) (body : Stmt)
  /-- `if r[x] > 0 then body` -/
  | ifPos (x : ℕ) (body : Stmt)
  /-- `r[a] := 1; p[c] := 0; while r[a] < r[t] do r[a] += r[a]; p[c]++` (scratch `r[u]`) -/
  | dbl (a t u c : ℕ)

infixr:30 " ;; " => Stmt.seq

def Op.writesP : Op → ℕ → Bool
  | .pset q _, x => q == x
  | .pcopy q _, x => q == x
  | .pinc q, x => q == x
  | .padd d _ _, x => d == x
  | .psub d _ _, x => d == x
  | .iload d _, x => d == x
  | _, _ => false

def Stmt.writesP : Stmt → ℕ → Bool
  | .op o, x => o.writesP x
  | .seq a b, x => a.writesP x || b.writesP x
  | .loop i _ body, x => i == x || body.writesP x
  | .ifPos _ body, x => body.writesP x
  | .dbl _ _ _ c, x => c == x

def Op.writesR : Op → ℕ → Bool
  | .const d _, x => d == x
  | .add d _ _, x => d == x
  | .sub d _ _, x => d == x
  | .mul d _ _, x => d == x
  | .div d _ _, x => d == x
  | .load d _, x => d == x
  | .preal d _, x => d == x
  | _, _ => false

def Stmt.writesR : Stmt → ℕ → Bool
  | .op o, x => o.writesR x
  | .seq a b, x => a.writesR x || b.writesR x
  | .loop _ _ body, x => body.writesR x
  | .ifPos _ body, x => body.writesR x
  | .dbl a _ u _, x => a == x || u == x

def Stmt.WF : Stmt → Prop
  | .op _ => True
  | .seq a b => a.WF ∧ b.WF
  | .loop i n body => i ≠ n ∧ body.writesP i = false ∧ body.writesP n = false ∧ body.WF
  | .ifPos _ body => body.WF
  | .dbl a t u _ => a ≠ t ∧ u ≠ t ∧ u ≠ a

def incP (i : ℕ) (s : St) : St := { s with p := Function.update s.p i (s.p i + 1) }

lemma two_pow_reach (x : ℝ) : ∃ k : ℕ, x ≤ 2 ^ k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt x (one_lt_two (α := ℝ))
  exact ⟨k, hk.le⟩

open Classical in
noncomputable def dblCount (x : ℝ) : ℕ := Nat.find (two_pow_reach x)

noncomputable def dblSt (a t u c : ℕ) (s : St) : St :=
  let k := dblCount (s.r t)
  { r := Function.update (Function.update s.r a (2 ^ k)) u (s.r t - 2 ^ k)
    p := Function.update s.p c (k : ℤ)
    m := s.m }

noncomputable def eval (I : ℤ → ℤ) : Stmt → St → St
  | .op o, s => o.exec I s
  | .seq a b, s => eval I b (eval I a s)
  | .loop i n body, s => (fun t => incP i (eval I body t))^[(s.p n - s.p i).toNat] s
  | .ifPos x body, s => if 0 < s.r x then eval I body s else s
  | .dbl a t u c, s => dblSt a t u c s

noncomputable def cost (I : ℤ → ℤ) : Stmt → St → ℕ
  | .op _, _ => 1
  | .seq a b, s => cost I a s + cost I b (eval I a s)
  | .loop i n body, s =>
      (∑ k ∈ Finset.range (s.p n - s.p i).toNat,
        (cost I body ((fun t => incP i (eval I body t))^[k] s) + 3)) + 1
  | .ifPos x body, s => if 0 < s.r x then cost I body s + 1 else 1
  | .dbl _ t _ _, s => 5 * dblCount (s.r t) + 4

def Stmt.len : Stmt → ℕ
  | .op _ => 1
  | .seq a b => a.len + b.len
  | .loop _ _ body => body.len + 3
  | .ifPos _ body => body.len + 1
  | .dbl _ _ _ _ => 7

noncomputable def compile : ℕ → Stmt → List Instr
  | _, .op o => [o.toInstr]
  | b, .seq x y => compile b x ++ compile (b + x.len) y
  | b, .loop i n body =>
      .core (.pjle n i (b + body.len + 3)) ::
        (compile (b + 1) body ++ [.core (.pinc i), .core (.pjle i i b)])
  | b, .ifPos x body => .core (.jle x (b + body.len + 1)) :: compile (b + 1) body
  | b, .dbl a t u c =>
      [.core (.const a ((1 : ℚ) : ℝ)), .core (.pset c 0), .core (.sub u t a),
        .core (.jle u (b + 7)), .core (.add a a a), .core (.pinc c), .core (.pjle c c (b + 2))]

lemma length_compile (s : Stmt) : ∀ b, (compile b s).length = s.len := by
  induction s with
  | op o => intro b; rfl
  | seq x y hx hy => intro b; simp [compile, Stmt.len, hx, hy]
  | loop i n body ih => intro b; simp [compile, Stmt.len, ih]
  | ifPos x body ih => intro b; simp [compile, Stmt.len, ih]
  | dbl a t u c => intro b; rfl

/-! ### Frame facts -/

lemma Op.exec_p (I : ℤ → ℤ) (o : Op) (s : St) (x : ℕ) (h : o.writesP x = false) :
    (o.exec I s).p x = s.p x := by
  cases o <;> first
    | rfl
    | exact Function.update_of_ne (Ne.symm (beq_eq_false_iff_ne.1 h)) _ _

lemma Op.exec_r (I : ℤ → ℤ) (o : Op) (s : St) (x : ℕ) (h : o.writesR x = false) :
    (o.exec I s).r x = s.r x := by
  cases o <;> first
    | rfl
    | exact Function.update_of_ne (Ne.symm (beq_eq_false_iff_ne.1 h)) _ _

lemma eval_p (I : ℤ → ℤ) (st : Stmt) (x : ℕ) :
    st.writesP x = false → ∀ s, (eval I st s).p x = s.p x := by
  induction st with
  | op o => intro h s; exact o.exec_p I s x h
  | seq a b ha hb =>
    intro h s
    simp only [Stmt.writesP, Bool.or_eq_false_iff] at h
    simp only [eval]
    rw [hb h.2, ha h.1]
  | loop i n body ih =>
    intro h s
    simp only [Stmt.writesP, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [eval]
    have : ∀ (f : St → St), (∀ t, (f t).p x = t.p x) → ∀ k, (f^[k] s).p x = s.p x := by
      intro f hf k
      induction k with
      | zero => rfl
      | succ k hk => rw [Function.iterate_succ_apply', hf, hk]
    refine this _ (fun t => ?_) _
    change Function.update (eval I body t).p i _ x = _
    rw [Function.update_of_ne (Ne.symm h.1), ih h.2]
  | ifPos y body ih =>
    intro h s
    simp only [eval]
    split
    · exact ih h s
    · rfl
  | dbl a t u c =>
    intro h s
    simp only [Stmt.writesP, beq_eq_false_iff_ne] at h
    simp [eval, dblSt, Function.update_of_ne (Ne.symm h)]

lemma eval_r (I : ℤ → ℤ) (st : Stmt) (x : ℕ) :
    st.writesR x = false → ∀ s, (eval I st s).r x = s.r x := by
  induction st with
  | op o => intro h s; exact o.exec_r I s x h
  | seq a b ha hb =>
    intro h s
    simp only [Stmt.writesR, Bool.or_eq_false_iff] at h
    simp only [eval]
    rw [hb h.2, ha h.1]
  | loop i n body ih =>
    intro h s
    simp only [eval]
    have : ∀ (f : St → St), (∀ t, (f t).r x = t.r x) → ∀ k, (f^[k] s).r x = s.r x := by
      intro f hf k
      induction k with
      | zero => rfl
      | succ k hk => rw [Function.iterate_succ_apply', hf, hk]
    refine this _ (fun t => ?_) _
    change (eval I body t).r x = _
    exact ih h t
  | ifPos y body ih =>
    intro h s
    simp only [eval]
    split
    · exact ih h s
    · rfl
  | dbl a t u c =>
    intro h s
    simp only [Stmt.writesR, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [eval, dblSt]
    rw [Function.update_of_ne (Ne.symm h.2), Function.update_of_ne (Ne.symm h.1)]

/-! ### Compiler correctness -/

def mach (I : ℤ → ℤ) (pc : ℕ) (s : St) (w : ℕ) : State :=
  ⟨⟨pc, s.r, s.p, s.m⟩, I, 0, false, w⟩

def Code (P : Program) (b : ℕ) (code : List Instr) : Prop :=
  ∀ k, k < code.length → P[b + k]? = code[k]?

lemma Code.append_left {P : Program} {b : ℕ} {x y : List Instr} (h : Code P b (x ++ y)) :
    Code P b x := by
  intro k hk
  rw [h k (by simp; lia), List.getElem?_append_left hk]

lemma Code.append_right {P : Program} {b : ℕ} {x y : List Instr} (h : Code P b (x ++ y)) :
    Code P (b + x.length) y := by
  intro k hk
  rw [Nat.add_assoc, h (x.length + k) (by simp; lia), List.getElem?_append_right (by lia)]
  congr 1; lia

lemma Code.cons {P : Program} {b : ℕ} {a : Instr} {y : List Instr} (h : Code P b (a :: y)) :
    P[b]? = some a ∧ Code P (b + 1) y := by
  constructor
  · have := h 0 (by simp)
    simpa using this
  · intro k hk
    have := h (k + 1) (by simp; lia)
    rw [Nat.add_assoc, Nat.add_comm 1 k]
    simpa using this

def Steps (P : Program) (ω : ℕ → Bool) (a b : State) (k : ℕ) : Prop := (step P ω)^[k] a = b

lemma Steps.trans {P ω a b c} {k l : ℕ} (h : Steps P ω a b k) (h' : Steps P ω b c l) :
    Steps P ω a c (k + l) := by
  unfold Steps at *
  rw [Nat.add_comm, Function.iterate_add_apply, h, h']

lemma core_get (P : Program) (pc : ℕ) (i : SmaleNinth.RAMInstr) (h : P[pc]? = some (.core i)) :
    (coreProgram P)[pc]? = some i := by
  unfold coreProgram
  rw [List.getElem?_map, h]; rfl

lemma step_core (P : Program) (ω : ℕ → Bool) (I : ℤ → ℤ) (pc : ℕ) (s : St) (w : ℕ)
    (i : SmaleNinth.RAMInstr) (h : P[pc]? = some (.core i)) :
    step P ω (mach I pc s w) =
      { (mach I pc s (w + 1)) with
        core := SmaleNinth.RAMStep (coreProgram P) ⟨pc, s.r, s.p, s.m⟩ } := by
  unfold step mach
  simp [h]

lemma step_op (P : Program) (ω : ℕ → Bool) (I : ℤ → ℤ) (pc : ℕ) (s : St) (w : ℕ) (o : Op)
    (h : P[pc]? = some o.toInstr) :
    step P ω (mach I pc s w) = mach I (pc + 1) (o.exec I s) (w + 1) := by
  cases o <;> simp only [Op.toInstr] at h <;>
    first
    | (rw [step_core P ω I pc s w _ h]
       unfold SmaleNinth.RAMStep
       simp [core_get P pc _ h, mach, Op.exec])
    | (unfold step mach
       simp [h, Op.exec])

lemma step_pjle (P : Program) (ω : ℕ → Bool) (I : ℤ → ℤ) (pc : ℕ) (s : St) (w q q' t : ℕ)
    (h : P[pc]? = some (.core (.pjle q q' t))) :
    step P ω (mach I pc s w) = mach I (if s.p q ≤ s.p q' then t else pc + 1) s (w + 1) := by
  rw [step_core P ω I pc s w _ h]
  unfold SmaleNinth.RAMStep
  simp only [core_get P pc _ h]
  split <;> rfl

lemma step_jle (P : Program) (ω : ℕ → Bool) (I : ℤ → ℤ) (pc : ℕ) (s : St) (w x t : ℕ)
    (h : P[pc]? = some (.core (.jle x t))) :
    step P ω (mach I pc s w) = mach I (if s.r x ≤ 0 then t else pc + 1) s (w + 1) := by
  rw [step_core P ω I pc s w _ h]
  unfold SmaleNinth.RAMStep
  simp only [core_get P pc _ h]
  split <;> rfl

lemma steps_one {P ω a b} (h : step P ω a = b) : Steps P ω a b 1 := h

lemma compile_correct (P : Program) (ω : ℕ → Bool) (I : ℤ → ℤ) (st : Stmt) :
    st.WF → ∀ (b : ℕ), Code P b (compile b st) → ∀ (s : St) (w : ℕ),
      Steps P ω (mach I b s w) (mach I (b + st.len) (eval I st s) (w + cost I st s))
        (cost I st s) := by
  induction st with
  | op o =>
    intro _ b hc s w
    exact steps_one (step_op P ω I b s w o (by simpa [compile] using (Code.cons hc).1))
  | seq x y hx hy =>
    intro hwf b hc s w
    simp only [compile] at hc
    have h1 := hx hwf.1 b hc.append_left s w
    have h2 := hy hwf.2 (b + x.len) (by simpa [length_compile] using hc.append_right)
      (eval I x s) (w + cost I x s)
    have := h1.trans h2
    simpa only [cost, eval, Stmt.len, Nat.add_assoc] using this
  | loop i n body ih =>
    intro hwf b hc s w
    obtain ⟨hin, hwi, hwn, hwb⟩ := hwf
    simp only [compile] at hc
    obtain ⟨h0, hc1⟩ := Code.cons hc
    have hbody : Code P (b + 1) (compile (b + 1) body) := hc1.append_left
    have htail : Code P (b + 1 + body.len) [.core (.pinc i), .core (.pjle i i b)] := by
      simpa [length_compile] using hc1.append_right
    obtain ⟨h1, htail'⟩ := Code.cons htail
    obtain ⟨h2, -⟩ := Code.cons htail'
    set f := fun t => incP i (eval I body t) with hf
    set N := (s.p n - s.p i).toNat with hN
    have hfp : ∀ k, (f^[k] s).p n = s.p n ∧ (f^[k] s).p i = s.p i + k := by
      intro k
      induction k with
      | zero => simp
      | succ k hk =>
        rw [Function.iterate_succ_apply']
        simp only [hf, incP]
        constructor
        · rw [Function.update_of_ne (Ne.symm hin), eval_p I body n hwn]
          exact hk.1
        · rw [Function.update_self, eval_p I body i hwi]
          change (f^[k] s).p i + 1 = _
          rw [hk.2]; push_cast; ring
    have key : ∀ k, k ≤ N → Steps P ω (mach I b s w)
        (mach I b (f^[k] s) (w + ∑ j ∈ Finset.range k, (cost I body (f^[j] s) + 3)))
        (∑ j ∈ Finset.range k, (cost I body (f^[j] s) + 3)) := by
      intro k
      induction k with
      | zero => intro _; simp [Steps]
      | succ k hk =>
        intro hkN
        have prev := hk (by lia)
        set t := f^[k] s with ht
        set w' := w + ∑ j ∈ Finset.range k, (cost I body (f^[j] s) + 3) with hw'
        have a1 : Steps P ω (mach I b t w') (mach I (b + 1) t (w' + 1)) 1 := by
          apply steps_one
          rw [step_pjle P ω I b t w' _ _ _ h0, if_neg]
          rw [(hfp k).1, (hfp k).2]
          lia
        have a2 := ih hwb (b + 1) hbody t (w' + 1)
        have a3 : Steps P ω
            (mach I (b + 1 + body.len) (eval I body t) (w' + 1 + cost I body t))
            (mach I (b + 1 + body.len + 1) (f t) (w' + 1 + cost I body t + 1)) 1 := by
          apply steps_one
          exact step_op P ω I _ _ _ (.pinc i) h1
        have a4 : Steps P ω (mach I (b + 1 + body.len + 1) (f t) (w' + 1 + cost I body t + 1))
            (mach I b (f t) (w' + 1 + cost I body t + 1 + 1)) 1 := by
          apply steps_one
          rw [step_pjle P ω I _ _ _ _ _ _ h2, if_pos le_rfl]
        have all := (((prev.trans a1).trans a2).trans a3).trans a4
        have e1 : f^[k+1] s = f t := by rw [Function.iterate_succ_apply']
        have e2 : ∑ j ∈ Finset.range (k+1), (cost I body (f^[j] s) + 3)
            = (∑ j ∈ Finset.range k, (cost I body (f^[j] s) + 3)) + 1 + cost I body t + 1 + 1 := by
          rw [Finset.sum_range_succ, ← ht]; lia
        rw [e1, e2]
        have e3 : w' + 1 + cost I body t + 1 + 1
            = w + ((∑ j ∈ Finset.range k, (cost I body (f^[j] s) + 3)) + 1 + cost I body t + 1 + 1) := by
          lia
        rw [e3] at all
        exact all
    have last : Steps P ω
        (mach I b (f^[N] s) (w + ∑ j ∈ Finset.range N, (cost I body (f^[j] s) + 3)))
        (mach I (b + body.len + 3) (f^[N] s)
          (w + ∑ j ∈ Finset.range N, (cost I body (f^[j] s) + 3) + 1)) 1 := by
      apply steps_one
      rw [step_pjle P ω I b _ _ _ _ _ h0, if_pos]
      rw [(hfp N).1, (hfp N).2]
      lia
    have := (key N le_rfl).trans last
    simp only [eval, cost, Stmt.len, ← hf, ← hN]
    simpa only [Nat.add_assoc] using this
  | ifPos x body ih =>
    intro hwf b hc s w
    simp only [compile] at hc
    obtain ⟨h0, hc1⟩ := Code.cons hc
    by_cases hx : 0 < s.r x
    · have a1 : Steps P ω (mach I b s w) (mach I (b + 1) s (w + 1)) 1 := by
        apply steps_one
        rw [step_jle P ω I b s w _ _ h0, if_neg (not_le.2 hx)]
      have a2 := ih hwf (b + 1) hc1 s (w + 1)
      have := a1.trans a2
      simp only [eval, cost, Stmt.len, if_pos hx]
      have e1 : b + (body.len + 1) = b + 1 + body.len := by lia
      have e2 : w + (cost I body s + 1) = w + 1 + cost I body s := by lia
      have e3 : cost I body s + 1 = 1 + cost I body s := by lia
      rw [e1, e2, e3]
      exact this
    · simp only [eval, cost, Stmt.len, if_neg hx]
      apply steps_one
      rw [step_jle P ω I b s w _ _ h0, if_pos (not_lt.1 hx), Nat.add_assoc]
  | dbl a t u c =>
    intro hwf b hc s w
    obtain ⟨hat, hut, hua⟩ := hwf
    simp only [compile] at hc
    obtain ⟨h0, hc⟩ := Code.cons hc
    obtain ⟨h1, hc⟩ := Code.cons hc
    obtain ⟨h2, hc⟩ := Code.cons hc
    obtain ⟨h3, hc⟩ := Code.cons hc
    obtain ⟨h4, hc⟩ := Code.cons hc
    obtain ⟨h5, hc⟩ := Code.cons hc
    obtain ⟨h6, -⟩ := Code.cons hc
    simp only [Nat.add_assoc] at h1 h2 h3 h4 h5 h6
    norm_num only at h1 h2 h3 h4 h5 h6
    set K := dblCount (s.r t) with hK
    let S : ℕ → ℝ → St := fun k z =>
      { r := Function.update (Function.update s.r a (2 ^ k)) u z
        p := Function.update s.p c (k : ℤ)
        m := s.m }
    -- state at the loop head after `k` doublings
    let H : ℕ → St := fun k =>
      { r := Function.update (Function.update s.r a (2 ^ k)) u
          (if k = 0 then s.r u else s.r t - 2 ^ (k - 1))
        p := Function.update s.p c (k : ℤ)
        m := s.m }
    have init : Steps P ω (mach I b s w) (mach I (b + 2) (H 0) (w + 2)) 2 := by
      have a1 := steps_one (step_op P ω I b s w (.const a 1) h0)
      have a2 := steps_one (step_op P ω I (b+1) (Op.exec I (.const a 1) s) (w+1) (.pset c 0) h1)
      have := a1.trans a2
      have e : Op.exec I (.pset c 0) (Op.exec I (.const a 1) s) = H 0 := by
        simp only [Op.exec, H, if_true, pow_zero, Nat.cast_zero, St.mk.injEq, and_true, Rat.cast_one]
        funext x
        by_cases hx : x = u
        · subst hx; simp [Function.update_of_ne hua]
        · rw [Function.update_of_ne hx]
      rw [e] at this
      exact this
    have testStep : ∀ k, Steps P ω (mach I (b + 2) (H k) (w + 2 + 5 * k))
        (mach I (b + 3) (S k (s.r t - 2 ^ k)) (w + 2 + 5 * k + 1)) 1 := by
      intro k
      apply steps_one
      have := step_op P ω I (b+2) (H k) (w + 2 + 5 * k) (.sub u t a) h2
      rw [this]
      have e : Op.exec I (.sub u t a) (H k) = S k (s.r t - 2 ^ k) := by
        have ea : (H k).r a = 2 ^ k := by
          simp only [H]
          rw [Function.update_of_ne (Ne.symm hua), Function.update_self]
        have et : (H k).r t = s.r t := by
          simp only [H]
          rw [Function.update_of_ne (Ne.symm hut), Function.update_of_ne (Ne.symm hat)]
        simp only [Op.exec, ea, et]
        simp only [H, S, St.mk.injEq, and_true]
        rw [Function.update_idem]
      rw [e]
    have iter : ∀ k, k < K → Steps P ω (mach I (b + 2) (H k) (w + 2 + 5 * k))
        (mach I (b + 2) (H (k+1)) (w + 2 + 5 * (k+1))) 5 := by
      intro k hk
      have hlt : (2:ℝ) ^ k < s.r t := by
        classical
        exact not_le.1 (Nat.find_min (two_pow_reach (s.r t)) hk)
      set z := s.r t - 2 ^ k with hz
      have a2 : Steps P ω (mach I (b+3) (S k z) (w + 2 + 5 * k + 1))
          (mach I (b+4) (S k z) (w + 2 + 5 * k + 1 + 1)) 1 := by
        apply steps_one
        rw [step_jle P ω I _ _ _ _ _ h3, if_neg]
        · simp only [S, Function.update_self]
          rw [hz]; linarith
      have a3 := steps_one (step_op P ω I (b+4) (S k z) (w + 2 + 5 * k + 1 + 1) (.add a a a) h4)
      have a4 := steps_one (step_op P ω I (b+5) (Op.exec I (.add a a a) (S k z))
        (w + 2 + 5 * k + 1 + 1 + 1) (.pinc c) h5)
      have e : Op.exec I (.pinc c) (Op.exec I (.add a a a) (S k z)) = H (k+1) := by
        simp only [Op.exec, S, H, St.mk.injEq, and_true, if_neg (Nat.succ_ne_zero k),
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        constructor
        · rw [Function.update_of_ne (Ne.symm hua), Function.update_self,
            Function.update_comm hua, Function.update_idem, pow_succ, mul_two]
        · rw [Function.update_self, Function.update_idem]
      rw [e] at a4
      have a5 : Steps P ω (mach I (b+6) (H (k+1)) (w + 2 + 5 * k + 1 + 1 + 1 + 1))
          (mach I (b+2) (H (k+1)) (w + 2 + 5 * (k+1))) 1 := by
        apply steps_one
        rw [step_pjle P ω I _ _ _ _ _ _ h6, if_pos le_rfl]
        congr 1
      exact ((((testStep k).trans a2).trans a3).trans a4).trans a5
    have key : ∀ k, k ≤ K → Steps P ω (mach I (b + 2) (H 0) (w + 2))
        (mach I (b + 2) (H k) (w + 2 + 5 * k)) (5 * k) := by
      intro k
      induction k with
      | zero => intro _; simp [Steps]
      | succ k ih =>
        intro hk
        have := (ih (by lia)).trans (iter k (by lia))
        have e : 5 * k + 5 = 5 * (k+1) := by ring
        rwa [e] at this
    have hge : s.r t ≤ 2 ^ K := by
      classical
      exact Nat.find_spec (two_pow_reach (s.r t))
    have fin : Steps P ω (mach I (b+3) (S K (s.r t - 2 ^ K)) (w + 2 + 5 * K + 1))
        (mach I (b+7) (S K (s.r t - 2 ^ K)) (w + 2 + 5 * K + 1 + 1)) 1 := by
      apply steps_one
      rw [step_jle P ω I _ _ _ _ _ h3, if_pos]
      simp only [S, Function.update_self]
      linarith
    have all := ((init.trans (key K le_rfl)).trans (testStep K)).trans fin
    have e1 : cost I (.dbl a t u c) s = 2 + 5 * K + 1 + 1 := by simp only [cost, ← hK]; lia
    have e2 : w + (2 + 5 * K + 1 + 1) = w + 2 + 5 * K + 1 + 1 := by lia
    have e3 : eval I (.dbl a t u c) s = S K (s.r t - 2 ^ K) := rfl
    rw [e1, e2, e3]
    exact all

/-! ### Whole programs -/

noncomputable def prog (st : Stmt) : Program := compile 0 st ++ [Instr.halt]

def initS (reals : List ℝ) : St :=
  { r := fun _ => 0, p := fun _ => 0
    m := fun z => if 0 ≤ z then reals.getD z.toNat 0 else 0 }

def intMem (ints : List ℤ) : ℤ → ℤ := fun z => if 0 ≤ z then ints.getD z.toNat 0 else 0

lemma initState_eq (ints : List ℤ) (reals : List ℝ) :
    initState ints reals = mach (intMem ints) 0 (initS reals) 0 := rfl

lemma run_prog (st : Stmt) (hwf : st.WF) (ints : List ℤ) (reals : List ℝ) (ω : ℕ → Bool) (N : ℕ)
    (hN : cost (intMem ints) st (initS reals) + 1 ≤ N) :
    (run (prog st) (initState ints reals) ω N).halted = true ∧
    (run (prog st) (initState ints reals) ω N).core.mem
      = (eval (intMem ints) st (initS reals)).m := by
  set I := intMem ints with hI
  set s := initS reals with hs
  have hcode : Code (prog st) 0 (compile 0 st) := by
    intro k hk
    simp only [prog, Nat.zero_add]
    rw [List.getElem?_append_left hk]
  have h1 := compile_correct (prog st) ω I st hwf 0 hcode s 0
  simp only [Nat.zero_add] at h1
  have hhalt : (prog st)[st.len]? = some .halt := by
    simp only [prog]
    rw [List.getElem?_append_right (by rw [length_compile])]
    simp [length_compile]
  set e := eval I st s with he
  set c := cost I st s with hc
  have h3 : (step (prog st) ω (mach I st.len e c)).halted = true ∧
        (step (prog st) ω (mach I st.len e c)).core.mem = e.m := by
    unfold step mach
    simp [hhalt]
  have stut : ∀ (x : State), x.halted = true → ∀ k, (step (prog st) ω)^[k] x = x := by
    intro x hx k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold step
      simp [hx]
  have : run (prog st) (initState ints reals) ω N = step (prog st) ω (mach I st.len e c) := by
    unfold run
    rw [initState_eq, ← hI, ← hs]
    have hN' : N = (N - (c + 1)) + (1 + c) := by lia
    rw [hN', Function.iterate_add_apply, Function.iterate_add_apply, h1]
    exact stut _ h3.1 _
  rw [this]
  exact h3

/-! ### The compiled program uses only arithmetic instructions -/

def GoodInstr : Instr → Prop
  | .core (.const _ v) => ∃ q : ℚ, v = (q : ℝ)
  | .core .accept => False
  | .core .reject => False
  | .rpow _ _ _ => False
  | _ => True

lemma good_compile (st : Stmt) : ∀ b, ∀ i ∈ compile b st, GoodInstr i := by
  induction st with
  | op o =>
    intro b i hi
    simp only [compile, List.mem_singleton] at hi
    subst hi
    cases o <;> simp [Op.toInstr, GoodInstr]
  | seq x y hx hy =>
    intro b i hi
    simp only [compile, List.mem_append] at hi
    rcases hi with hi | hi
    · exact hx _ _ hi
    · exact hy _ _ hi
  | loop i n body ih =>
    intro b x hx
    simp only [compile, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl | rfl
    · trivial
    · exact ih _ _ hx
    · trivial
    · trivial
  | ifPos y body ih =>
    intro b x hx
    simp only [compile, List.mem_cons] at hx
    rcases hx with rfl | hx
    · trivial
    · exact ih _ _ hx
  | dbl a t u c =>
    intro b x hx
    simp only [compile, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    all_goals trivial

lemma good_prog (st : Stmt) : ∀ i ∈ prog st, GoodInstr i := by
  intro i hi
  simp only [prog, List.mem_append, List.mem_singleton] at hi
  rcases hi with hi | rfl
  · exact good_compile _ _ _ hi
  · trivial

/-! ### Measurability -/

instance : MeasurableSpace St :=
  MeasurableSpace.comap (fun s => (s.r, s.p, s.m)) inferInstance

lemma measurable_toProd : Measurable (fun s : St => (s.r, s.p, s.m)) :=
  comap_measurable _

lemma measurable_st_r : Measurable (fun s : St => s.r) := measurable_toProd.fst
lemma measurable_st_p : Measurable (fun s : St => s.p) := measurable_toProd.snd.fst
lemma measurable_st_m : Measurable (fun s : St => s.m) := measurable_toProd.snd.snd

lemma measurable_st_mk {α : Type*} [MeasurableSpace α] {f : α → ℕ → ℝ} {g : α → ℕ → ℤ}
    {h : α → ℤ → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun a => (⟨f a, g a, h a⟩ : St)) := by
  rw [measurable_comap_iff]
  exact hf.prodMk (hg.prodMk hh)

lemma measurable_upd {α ι β : Type*} [MeasurableSpace α] [MeasurableSpace β] [DecidableEq ι]
    {f : α → ι → β} (hf : Measurable f) (d : ι) {g : α → β} (hg : Measurable g) :
    Measurable (fun a => Function.update (f a) d (g a)) := by
  rw [measurable_pi_iff]
  intro x
  by_cases h : x = d
  · subst h; simpa using hg
  · simp only [Function.update_of_ne h]
    exact measurable_pi_iff.1 hf x

lemma measurable_r_at (i : ℕ) : Measurable (fun s : St => s.r i) :=
  (measurable_pi_apply i).comp measurable_st_r
lemma measurable_p_at (i : ℕ) : Measurable (fun s : St => s.p i) :=
  (measurable_pi_apply i).comp measurable_st_p

lemma measurable_load (q : ℕ) : Measurable (fun s : St => s.m (s.p q)) := by
  have h : Measurable (fun x : (ℤ → ℝ) × ℤ => x.1 x.2) :=
    measurable_from_prod_countable_left (fun k => measurable_pi_apply k)
  exact h.comp (measurable_st_m.prodMk (measurable_p_at q))

lemma measurable_exec (I : ℤ → ℤ) (o : Op) : Measurable (o.exec I) := by
  have hr := measurable_st_r
  have hp := measurable_st_p
  have hm := measurable_st_m
  cases o with
  | const d q => exact measurable_st_mk (measurable_upd hr d measurable_const) hp hm
  | add d i j =>
    exact measurable_st_mk (measurable_upd hr d ((measurable_r_at i).add (measurable_r_at j))) hp hm
  | sub d i j =>
    exact measurable_st_mk (measurable_upd hr d ((measurable_r_at i).sub (measurable_r_at j))) hp hm
  | mul d i j =>
    exact measurable_st_mk (measurable_upd hr d ((measurable_r_at i).mul (measurable_r_at j))) hp hm
  | div d i j =>
    exact measurable_st_mk (measurable_upd hr d ((measurable_r_at i).div (measurable_r_at j))) hp hm
  | load d q => exact measurable_st_mk (measurable_upd hr d (measurable_load q)) hp hm
  | store q i =>
    refine measurable_st_mk hr hp ?_
    rw [measurable_pi_iff]
    intro z
    simp only [Function.update_apply]
    refine Measurable.ite ?_ (measurable_r_at i) ((measurable_pi_apply z).comp hm)
    exact measurableSet_eq_fun measurable_const (measurable_p_at q)
  | pset q c => exact measurable_st_mk hr (measurable_upd hp q measurable_const) hm
  | pcopy q q' => exact measurable_st_mk hr (measurable_upd hp q (measurable_p_at q')) hm
  | pinc q =>
    exact measurable_st_mk hr (measurable_upd hp q
      ((measurable_of_countable (fun z : ℤ => z + 1)).comp (measurable_p_at q))) hm
  | padd d a b =>
    exact measurable_st_mk hr (measurable_upd hp d
      ((measurable_of_countable (fun z : ℤ × ℤ => z.1 + z.2)).comp
        ((measurable_p_at a).prodMk (measurable_p_at b)))) hm
  | psub d a b =>
    exact measurable_st_mk hr (measurable_upd hp d
      ((measurable_of_countable (fun z : ℤ × ℤ => z.1 - z.2)).comp
        ((measurable_p_at a).prodMk (measurable_p_at b)))) hm
  | iload d a =>
    exact measurable_st_mk hr (measurable_upd hp d
      ((measurable_of_countable I).comp (measurable_p_at a))) hm
  | preal d a =>
    exact measurable_st_mk (measurable_upd hr d
      ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_p_at a))) hp hm

lemma measurable_iterate_var {f : St → St} (hf : Measurable f) {N : St → ℕ} (hN : Measurable N) :
    Measurable (fun s => f^[N s] s) := by
  have h : Measurable (fun x : St × ℕ => f^[x.2] x.1) :=
    measurable_from_prod_countable_left (fun k => hf.iterate k)
  exact h.comp (measurable_id.prodMk hN)

lemma measurable_dblCount : Measurable dblCount := by
  classical
  unfold dblCount
  exact measurable_find _ (fun k => measurableSet_le measurable_id measurable_const)

lemma measurable_eval (I : ℤ → ℤ) (st : Stmt) : Measurable (eval I st) := by
  induction st with
  | op o => exact measurable_exec I o
  | seq a b ha hb => exact hb.comp ha
  | loop i n body ih =>
    have hinc : Measurable (incP i) := by
      exact measurable_exec I (.pinc i)
    refine measurable_iterate_var (hinc.comp ih) ?_
    exact (measurable_of_countable (fun z : ℤ × ℤ => (z.1 - z.2).toNat)).comp
      ((measurable_p_at n).prodMk (measurable_p_at i))
  | ifPos x body ih =>
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_r_at x)) ih measurable_id
  | dbl a t u c =>
    have hk : Measurable (fun s : St => dblCount (s.r t)) :=
      measurable_dblCount.comp (measurable_r_at t)
    have h2 : Measurable (fun s : St => (2 : ℝ) ^ dblCount (s.r t)) :=
      (measurable_of_countable (fun k : ℕ => (2 : ℝ) ^ k)).comp hk
    refine measurable_st_mk (measurable_upd (measurable_upd measurable_st_r a h2) u
      ((measurable_r_at t).sub h2)) (measurable_upd measurable_st_p c ?_) measurable_st_m
    exact (measurable_of_countable (fun k : ℕ => (k : ℤ))).comp hk

/-! ### Hoare-style rules (postcondition plus cost bound) -/

def Spec (I : ℤ → ℤ) (st : Stmt) (s : St) (Q : St → Prop) (c : ℕ) : Prop :=
  Q (eval I st s) ∧ cost I st s ≤ c

lemma Spec.loop {I i n body s} (J : ℕ → St → Prop) (N c : ℕ)
    (hN : (s.p n - s.p i).toNat = N) (h0 : J 0 s)
    (hstep : ∀ k < N, ∀ t, J k t → Spec I body t (fun t' => J (k+1) (incP i t')) c) :
    Spec I (.loop i n body) s (J N) (N * (c + 3) + 1) := by
  set f := fun t => incP i (eval I body t) with hf
  have hJ : ∀ k, k ≤ N → J k (f^[k] s) := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply']
      exact (hstep k (by lia) _ (ih (by lia))).1
  constructor
  · simp only [eval, hN, ← hf]
    exact hJ N le_rfl
  · simp only [cost, hN, ← hf]
    refine Nat.add_le_add_right ?_ 1
    have : ∑ k ∈ Finset.range N, (cost I body (f^[k] s) + 3)
        ≤ ∑ _k ∈ Finset.range N, (c + 3) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      exact Nat.add_le_add_right (hstep k hk' _ (hJ k hk'.le)).2 3
    simpa using this

end MatrixSenseRank.Testing.Supplement.Dev.Rec
end

section
/-! Exact-arithmetic analysis: a rank-one projection step by repeated squaring and the
resulting iterative hard thresholding. -/

set_option autoImplicit false
open Matrix
open scoped BigOperators

namespace MatrixSenseRank.Testing.Supplement.Dev.Rec

variable {n m T : ℕ}

def nsq {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i, x i ^ 2
def dt {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ i, x i * y i
def ip (A B : Matrix (Fin n) (Fin m) ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j
noncomputable def nrm (A : Matrix (Fin n) (Fin m) ℝ) : ℝ := Real.sqrt (ip A A)
def mv (A : Matrix (Fin n) (Fin m) ℝ) (x : Fin m → ℝ) : Fin n → ℝ := fun i => ∑ j, A i j * x j
def op1 (u : Fin n → ℝ) (v : Fin m → ℝ) : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j => u i * v j

/-! ### Basic identities -/

lemma nsq_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ nsq x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma nsq_eq_zero {d : ℕ} {x : Fin d → ℝ} (h : nsq x = 0) : x = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h i (Finset.mem_univ _)
  exact pow_eq_zero_iff two_ne_zero |>.1 this

lemma ip_self_nonneg (A : Matrix (Fin n) (Fin m) ℝ) : 0 ≤ ip A A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma dt_self {d : ℕ} (x : Fin d → ℝ) : dt x x = nsq x := by
  simp [dt, nsq, sq]

lemma dt_comm {d : ℕ} (x y : Fin d → ℝ) : dt x y = dt y x := by
  simp only [dt, mul_comm]

lemma dt_add_left {d : ℕ} (x y z : Fin d → ℝ) : dt (x + y) z = dt x z + dt y z := by
  simp only [dt, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dt_sub_left {d : ℕ} (x y z : Fin d → ℝ) : dt (x - y) z = dt x z - dt y z := by
  simp only [dt, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dt_smul_left {d : ℕ} (c : ℝ) (x z : Fin d → ℝ) : dt (c • x) z = c * dt x z := by
  simp only [dt, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma dt_add_right {d : ℕ} (x y z : Fin d → ℝ) : dt x (y + z) = dt x y + dt x z := by
  rw [dt_comm, dt_add_left, dt_comm y, dt_comm z]

lemma dt_sub_right {d : ℕ} (x y z : Fin d → ℝ) : dt x (y - z) = dt x y - dt x z := by
  rw [dt_comm, dt_sub_left, dt_comm y, dt_comm z]

lemma dt_smul_right {d : ℕ} (c : ℝ) (x z : Fin d → ℝ) : dt x (c • z) = c * dt x z := by
  rw [dt_comm, dt_smul_left, dt_comm]

lemma nsq_add {d : ℕ} (x y : Fin d → ℝ) : nsq (x + y) = nsq x + 2 * dt x y + nsq y := by
  simp only [← dt_self, dt_add_left, dt_add_right, dt_comm y x]; ring

lemma nsq_sub {d : ℕ} (x y : Fin d → ℝ) : nsq (x - y) = nsq x - 2 * dt x y + nsq y := by
  simp only [← dt_self, dt_sub_left, dt_sub_right, dt_comm y x]; ring

lemma nsq_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) : nsq (c • x) = c ^ 2 * nsq x := by
  simp only [← dt_self, dt_smul_left, dt_smul_right]; ring

lemma dt_sq_le {d : ℕ} (x y : Fin d → ℝ) : dt x y ^ 2 ≤ nsq x * nsq y :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma abs_dt_le {d : ℕ} (x y : Fin d → ℝ) : |dt x y| ≤ Real.sqrt (nsq x) * Real.sqrt (nsq y) := by
  rw [← Real.sqrt_mul (nsq_nonneg x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (dt_sq_le x y)

lemma mv_sub (A : Matrix (Fin n) (Fin m) ℝ) (x y : Fin m → ℝ) : mv A (x - y) = mv A x - mv A y := by
  funext i; simp only [mv, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma mv_smul (A : Matrix (Fin n) (Fin m) ℝ) (c : ℝ) (x : Fin m → ℝ) :
    mv A (c • x) = c • mv A x := by
  funext i
  simp only [mv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma mv_madd (A B : Matrix (Fin n) (Fin m) ℝ) (x : Fin m → ℝ) : mv (A + B) x = mv A x + mv B x := by
  funext i; simp only [mv, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma mv_op1 (u : Fin n → ℝ) (v x : Fin m → ℝ) : mv (op1 u v) x = dt v x • u := by
  funext i
  simp only [mv, op1, of_apply, Pi.smul_apply, smul_eq_mul, dt, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma ip_comm (A B : Matrix (Fin n) (Fin m) ℝ) : ip A B = ip B A := by
  simp only [ip, mul_comm]

lemma ip_add_left (A B C : Matrix (Fin n) (Fin m) ℝ) : ip (A + B) C = ip A C + ip B C := by
  simp only [ip, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma ip_sub_left (A B C : Matrix (Fin n) (Fin m) ℝ) : ip (A - B) C = ip A C - ip B C := by
  simp only [ip, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma ip_smul_left (c : ℝ) (A C : Matrix (Fin n) (Fin m) ℝ) : ip (c • A) C = c * ip A C := by
  simp only [ip, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma ip_zero_left (C : Matrix (Fin n) (Fin m) ℝ) : ip 0 C = 0 := by simp [ip]

lemma ip_sum_left {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) : ip (∑ t ∈ s, f t) C = ∑ t ∈ s, ip (f t) C := by
  classical
  induction s using Finset.induction with
  | empty => simp [ip_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ip_add_left, ih]

lemma ip_op1_left (u : Fin n → ℝ) (v : Fin m → ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ip (op1 u v) B = dt u (mv B v) := by
  simp only [ip, op1, of_apply, dt, mv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma ip_op1_op1 (u u' : Fin n → ℝ) (v v' : Fin m → ℝ) :
    ip (op1 u v) (op1 u' v') = dt u u' * dt v v' := by
  rw [ip_op1_left, mv_op1, dt_smul_right, dt_comm v' v, mul_comm]

lemma ip_sq_le (A B : Matrix (Fin n) (Fin m) ℝ) : ip A B ^ 2 ≤ ip A A * ip B B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin m))
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  simpa only [ip, Fintype.sum_prod_type, sq] using h

lemma nrm_add_le (A B : Matrix (Fin n) (Fin m) ℝ) : nrm (A + B) ≤ nrm A + nrm B := by
  have hA := ip_self_nonneg A
  have hB := ip_self_nonneg B
  have h : ip A B ≤ nrm A * nrm B := by
    unfold nrm
    rw [← Real.sqrt_mul hA]
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (ip_sq_le A B))
  have e : ip (A + B) (A + B) = ip A A + 2 * ip A B + ip B B := by
    rw [ip_add_left, ip_comm A, ip_comm B, ip_add_left, ip_add_left, ip_comm B A]; ring
  unfold nrm at *
  rw [Real.sqrt_le_left (by positivity), e]
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]

lemma nrm_op1 (u : Fin n → ℝ) (v : Fin m → ℝ) :
    nrm (op1 u v) = Real.sqrt (nsq u) * Real.sqrt (nsq v) := by
  rw [nrm, ip_op1_op1, dt_self, dt_self, Real.sqrt_mul (nsq_nonneg u)]

/-- Normalisation, with `0` sent to `0`. -/
noncomputable def hat {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ := (Real.sqrt (nsq x))⁻¹ • x

lemma nsq_hat {d : ℕ} (x : Fin d → ℝ) (h : nsq x ≠ 0) : nsq (hat x) = 1 := by
  rw [hat, nsq_smul, inv_pow, Real.sq_sqrt (nsq_nonneg x), inv_mul_cancel₀ h]

lemma nsq_hat_le {d : ℕ} (x : Fin d → ℝ) : nsq (hat x) ≤ 1 := by
  by_cases h : nsq x = 0
  · have : x = 0 := nsq_eq_zero h
    subst this
    simp [hat, nsq]
  · rw [nsq_hat x h]

lemma sqrt_smul_hat {d : ℕ} (x : Fin d → ℝ) : Real.sqrt (nsq x) • hat x = x := by
  by_cases h : nsq x = 0
  · have : x = 0 := nsq_eq_zero h
    subst this
    simp [hat]
  · rw [hat, smul_smul, mul_inv_cancel₀, one_smul]
    rw [Real.sqrt_ne_zero (nsq_nonneg x)]; exact h

/-! ### The rank-one step -/

def gram (Z : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ := Zᵀ * Z

noncomputable def pw (Z : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  gram Z ^ (2 ^ k)

noncomputable def colv (Z : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (j : Fin m) : Fin m → ℝ :=
  fun i => pw Z k i j

noncomputable def score (Z : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ) : ℝ :=
  nsq (mv Z v) / nsq v

/-- Sequential selection of the best column, as the program performs it. -/
noncomputable def sel (Z : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) : ℕ → ℝ × (Fin m → ℝ)
  | 0 => (0, 0)
  | j + 1 =>
    if h : j < m then
      if 0 < score Z (colv Z k ⟨j, h⟩) - (sel Z k j).1 then
        (score Z (colv Z k ⟨j, h⟩), colv Z k ⟨j, h⟩)
      else sel Z k j
    else sel Z k j

noncomputable def bestv (Z : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) : Fin m → ℝ := (sel Z k m).2

noncomputable def leftv (Z : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) : Fin n → ℝ :=
  (nsq (bestv Z k))⁻¹ • mv Z (bestv Z k)

noncomputable def rankOne (Z : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) : Matrix (Fin n) (Fin m) ℝ :=
  op1 (leftv Z k) (bestv Z k)

lemma score_zero (Z : Matrix (Fin n) (Fin m) ℝ) : score Z 0 = 0 := by
  simp [score, nsq]

lemma score_nonneg (Z : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ) : 0 ≤ score Z v :=
  div_nonneg (nsq_nonneg _) (nsq_nonneg _)

lemma sel_spec (Z : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) : ∀ N,
    (sel Z k N).1 = score Z (sel Z k N).2 ∧
      ∀ j : Fin m, j.val < N → score Z (colv Z k j) ≤ (sel Z k N).1 := by
  intro N
  induction N with
  | zero => exact ⟨(score_zero Z).symm, fun j hj => absurd hj (by lia)⟩
  | succ N ih =>
    by_cases h : N < m
    · by_cases h2 : 0 < score Z (colv Z k ⟨N, h⟩) - (sel Z k N).1
      · have e : sel Z k (N + 1) = (score Z (colv Z k ⟨N, h⟩), colv Z k ⟨N, h⟩) := by
          simp only [sel, dif_pos h, if_pos h2]
        rw [e]
        refine ⟨rfl, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · exact (ih.2 j hj).trans (by linarith)
        · have : j = ⟨N, h⟩ := Fin.ext hj
          rw [this]
      · have e : sel Z k (N + 1) = sel Z k N := by simp only [sel, dif_pos h, if_neg h2]
        rw [e]
        refine ⟨ih.1, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · exact ih.2 j hj
        · have : j = ⟨N, h⟩ := Fin.ext hj
          rw [this]; linarith
    · have e : sel Z k (N + 1) = sel Z k N := by simp only [sel, dif_neg h]
      rw [e]
      exact ⟨ih.1, fun j _ => ih.2 j (by lia)⟩

lemma score_col_le (Z : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (j : Fin m) :
    score Z (colv Z k j) ≤ score Z (bestv Z k) := by
  have h := sel_spec Z k m
  rw [bestv, ← h.1]
  exact h.2 j j.isLt

lemma dt_gram (Z : Matrix (Fin n) (Fin m) ℝ) (x : Fin m → ℝ) :
    nsq (mv Z x) = x ⬝ᵥ (gram Z *ᵥ x) := by
  have e : mv Z x = Z *ᵥ x := rfl
  rw [gram, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← e, ← dt_self]
  rfl

/-- Spectral data of the Gram matrix. -/
lemma gram_spectral (Z : Matrix (Fin n) (Fin m) ℝ) :
    ∃ (lam : Fin m → ℝ) (U : Matrix (Fin m) (Fin m) ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      gram Z = U * diagonal lam * Uᵀ ∧ ∀ i, 0 ≤ lam i := by
  have hH : (gram Z).IsHermitian := by
    have := isHermitian_conjTranspose_mul_self Z
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hP : (gram Z).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self Z
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  set U : Matrix (Fin m) (Fin m) ℝ := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) with hU
  have h1 : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have h2 : U * Uᵀ = 1 := by
    have := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨hH.eigenvalues, U, h1, h2, ?_, hP.eigenvalues_nonneg⟩
  have := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at this
  have e : (RCLike.ofReal ∘ hH.eigenvalues : Fin m → ℝ) = hH.eigenvalues := by
    funext i; simp
  rw [e] at this
  exact this

section spectral
variable {lam : Fin m → ℝ} {U M : Matrix (Fin m) (Fin m) ℝ}

lemma pow_conj (h1 : Uᵀ * U = 1) (h2 : U * Uᵀ = 1) (hM : M = U * diagonal lam * Uᵀ) (k : ℕ) :
    M ^ k = U * diagonal (fun i => lam i ^ k) * Uᵀ := by
  induction k with
  | zero => simp [h2]
  | succ k ih =>
    rw [pow_succ, ih, hM]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, h1, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _) (diagonal lam),
      diagonal_mul_diagonal]
    simp only [← pow_succ]

lemma trace_pow_conj (h1 : Uᵀ * U = 1) (h2 : U * Uᵀ = 1) (hM : M = U * diagonal lam * Uᵀ) (k : ℕ) :
    (M ^ k).trace = ∑ i, lam i ^ k := by
  rw [pow_conj h1 h2 hM, trace_mul_cycle, h1, Matrix.one_mul, trace_diagonal]

lemma quad_conj (hM : M = U * diagonal lam * Uᵀ) (x : Fin m → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = ∑ i, lam i * ((Uᵀ *ᵥ x) i) ^ 2 := by
  rw [hM, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma nsq_conj (h2 : U * Uᵀ = 1) (x : Fin m → ℝ) : ∑ i, ((Uᵀ *ᵥ x) i) ^ 2 = nsq x := by
  have : (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) = x ⬝ᵥ x := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, h2, one_mulVec]
  simpa only [dotProduct, ← sq, nsq] using this

end spectral

/-- The selected column is a near maximiser of the Rayleigh quotient. -/
lemma near_max (hm : 0 < m) (Z : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (η Λ : ℝ) (hη : 0 < η)
    (hη1 : η ≤ 1) (hk : 2 * (m : ℝ) / η ^ 2 ≤ 2 ^ k)
    (hΛ : ∀ x, nsq (mv Z x) ≤ Λ * nsq x) (x : Fin m → ℝ) (hx : nsq x = 1) :
    nsq (mv Z x) ≤ score Z (bestv Z k) + η * Λ := by
  obtain ⟨lam, U, h1, h2, hM, hlam⟩ := gram_spectral Z
  set s := score Z (bestv Z k) with hs
  have hs0 : 0 ≤ s := score_nonneg _ _
  set p := 2 ^ k with hp
  have hsum : ∑ i, lam i ^ (2 * p + 1) ≤ s * ∑ i, lam i ^ (2 * p) := by
    have hcol : ∀ j, nsq (mv Z (colv Z k j)) ≤ s * nsq (colv Z k j) := by
      intro j
      have := score_col_le Z k j
      rw [← hs, score] at this
      rcases eq_or_lt_of_le (nsq_nonneg (colv Z k j)) with h0 | h0
      · have hz : colv Z k j = 0 := nsq_eq_zero h0.symm
        rw [hz]
        have : mv Z 0 = 0 := by funext i; simp [mv]
        rw [this]; simp [nsq]
      · exact (div_le_iff₀ h0).1 this
    have hsym : (pw Z k)ᵀ = pw Z k := by
      unfold pw gram
      rw [transpose_pow, transpose_mul, transpose_transpose]
    have hA : ∑ j, nsq (colv Z k j) = (gram Z ^ (2 * p)).trace := by
      have e : gram Z ^ (2 * p) = (pw Z k)ᵀ * pw Z k := by
        rw [hsym, two_mul, pow_add]; rfl
      rw [e]
      simp only [trace, diag, mul_apply, transpose_apply, nsq, colv, sq]
    have hB : ∑ j, nsq (mv Z (colv Z k j)) = (gram Z ^ (2 * p + 1)).trace := by
      have e : gram Z ^ (2 * p + 1) = (Z * pw Z k)ᵀ * (Z * pw Z k) := by
        rw [transpose_mul, hsym]
        have : pw Z k * Zᵀ * (Z * pw Z k) = pw Z k * gram Z * pw Z k := by
          simp only [gram, Matrix.mul_assoc]
        rw [this]
        unfold pw
        rw [← hp, ← pow_succ, ← pow_add]
        congr 1; lia
      rw [e]
      simp only [trace, diag, mul_apply, transpose_apply, nsq, colv, mv, sq]
    rw [← trace_pow_conj h1 h2 hM, ← trace_pow_conj h1 h2 hM, ← hA, ← hB, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hcol j
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ lam Finset.univ_nonempty
  set L := lam i0 with hL
  have hL0 : 0 ≤ L := hlam i0
  have hmax : ∀ i, lam i ≤ L := fun i => hi0 i (Finset.mem_univ i)
  have hray : ∀ y, nsq (mv Z y) ≤ L * nsq y := by
    intro y
    rw [dt_gram, quad_conj hM, ← nsq_conj h2 y, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg _)
  have hLΛ : L ≤ Λ := by
    set q : Fin m → ℝ := U *ᵥ Pi.single i0 1 with hq
    have hUq : Uᵀ *ᵥ q = Pi.single i0 1 := by rw [hq, mulVec_mulVec, h1, one_mulVec]
    have hq1 : nsq q = 1 := by
      rw [← nsq_conj h2 q, hUq]
      simp [Pi.single_apply]
    have hq2 : nsq (mv Z q) = L := by
      rw [dt_gram, quad_conj hM, hUq]
      simp [Pi.single_apply, hL]
    have := hΛ q
    rw [hq1, hq2, mul_one] at this
    exact this
  have hLs : L - s ≤ η * L := by
    rcases eq_or_lt_of_le hL0 with h0 | h0
    · rw [← h0]; linarith
    set S := ∑ i, lam i ^ (2 * p) with hS
    have hSL : L ^ (2 * p) ≤ S :=
      Finset.single_le_sum (f := fun i => lam i ^ (2 * p)) (fun i _ => pow_nonneg (hlam i) _)
        (Finset.mem_univ i0)
    have hSpos : 0 < S := lt_of_lt_of_le (pow_pos h0 _) hSL
    have hdecay : (m : ℝ) * (1 - η / 2) ^ (2 * p) ≤ η / 2 := by
      have hp0 : (0 : ℝ) < (p : ℝ) := by
        have : 0 < p := by positivity
        exact_mod_cast this
      have h12 : (0:ℝ) ≤ 1 - η / 2 := by linarith
      have e1 : (1 - η / 2) ^ (2 * p) ≤ Real.exp (-(η * p)) := by
        have : 1 - η / 2 ≤ Real.exp (-(η / 2)) := by
          have := Real.add_one_le_exp (-(η / 2)); linarith
        refine (pow_le_pow_left₀ h12 this _).trans (le_of_eq ?_)
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have e2 : Real.exp (-(η * p)) ≤ 1 / (η * p) := by
        rw [Real.exp_neg, one_div]
        refine inv_anti₀ (mul_pos hη hp0) ?_
        have := Real.add_one_le_exp (η * p); linarith
      have hk' : 2 * (m : ℝ) ≤ η ^ 2 * p := by
        have hpk : (p : ℝ) = 2 ^ k := by rw [hp]; push_cast; ring
        rw [hpk]
        have := (div_le_iff₀ (by positivity)).1 hk
        linarith
      calc (m : ℝ) * (1 - η / 2) ^ (2 * p) ≤ m * (1 / (η * p)) :=
            mul_le_mul_of_nonneg_left (e1.trans e2) (Nat.cast_nonneg _)
        _ ≤ η / 2 := by
            rw [mul_one_div, div_le_iff₀ (mul_pos hη hp0)]
            nlinarith
    have hterm : ∀ i, lam i ^ (2 * p) * (L - lam i)
        ≤ η / 2 * L * lam i ^ (2 * p) + L ^ (2 * p) * L * (1 - η / 2) ^ (2 * p) := by
      intro i
      have hli := hlam i
      have h12 : (0:ℝ) ≤ 1 - η / 2 := by linarith
      by_cases hc : (1 - η / 2) * L ≤ lam i
      · have : lam i ^ (2 * p) * (L - lam i) ≤ lam i ^ (2 * p) * (η / 2 * L) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg hli _)
        have h3 : (0:ℝ) ≤ L ^ (2 * p) * L * (1 - η / 2) ^ (2 * p) := by positivity
        nlinarith
      · have h4 : lam i ^ (2 * p) ≤ ((1 - η / 2) * L) ^ (2 * p) :=
          pow_le_pow_left₀ hli (le_of_lt (not_le.1 hc)) _
        have : lam i ^ (2 * p) * (L - lam i) ≤ ((1 - η / 2) * L) ^ (2 * p) * L :=
          mul_le_mul h4 (by linarith) (by linarith [hmax i]) (pow_nonneg (mul_nonneg h12 hL0) _)
        rw [mul_pow] at this
        have h3 : (0:ℝ) ≤ η / 2 * L * lam i ^ (2 * p) := by
          have := pow_nonneg hli (2 * p)
          positivity
        nlinarith
    have hsumt := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
    have eL : ∑ i, lam i ^ (2 * p) * (L - lam i) = L * S - ∑ i, lam i ^ (2 * p + 1) := by
      rw [hS, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
    have eR : ∑ i, (η / 2 * L * lam i ^ (2 * p) + L ^ (2 * p) * L * (1 - η / 2) ^ (2 * p))
        = η / 2 * L * S + L ^ (2 * p) * L * ((m : ℝ) * (1 - η / 2) ^ (2 * p)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hS, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [eL, eR] at hsumt
    have h5 : L ^ (2 * p) * L * ((m : ℝ) * (1 - η / 2) ^ (2 * p)) ≤ S * L * (η / 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hSL hL0) hdecay
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)) (mul_nonneg hSpos.le hL0)
    have h6 : (L - s) * S ≤ (η * L) * S := by nlinarith
    exact le_of_mul_le_mul_right h6 hSpos
  have h7 := hray x
  rw [hx, mul_one] at h7
  have h8 : η * L ≤ η * Λ := mul_le_mul_of_nonneg_left hLΛ hη.le
  linarith

lemma score_eq_hat (Z : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ) :
    score Z v = nsq (mv Z (hat v)) := by
  rw [score, hat, mv_smul, nsq_smul, inv_pow, Real.sq_sqrt (nsq_nonneg v), div_eq_inv_mul]

lemma rankOne_eq_hat (Z : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    rankOne Z k = op1 (mv Z (hat (bestv Z k))) (hat (bestv Z k)) := by
  set v := bestv Z k with hv
  ext i j
  simp only [rankOne, leftv, ← hv, op1, of_apply, hat, mv_smul, Pi.smul_apply, smul_eq_mul]
  have : (Real.sqrt (nsq v))⁻¹ * (Real.sqrt (nsq v))⁻¹ = (nsq v)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (nsq_nonneg v)]
  rw [← this]; ring

/-- Squared distance after projecting. -/
lemma ip_sub_rankOne (Z : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    ip (Z - rankOne Z k) (Z - rankOne Z k) = ip Z Z - score Z (bestv Z k) := by
  rw [rankOne_eq_hat, score_eq_hat]
  set w := hat (bestv Z k) with hw
  have hB : ip (op1 (mv Z w) w) (op1 (mv Z w) w) = nsq (mv Z w) * nsq w := by
    rw [ip_op1_op1, dt_self, dt_self]
  have hZB : ip (op1 (mv Z w) w) Z = nsq (mv Z w) := by rw [ip_op1_left, dt_self]
  have hw1 : nsq (mv Z w) * nsq w = nsq (mv Z w) := by
    by_cases h : nsq (bestv Z k) = 0
    · have : w = 0 := by rw [hw, nsq_eq_zero h]; simp [hat]
      have e : mv Z w = 0 := by rw [this]; funext i; simp [mv]
      rw [e]; simp [nsq]
    · rw [nsq_hat _ h, mul_one]
  rw [ip_sub_left, ip_comm Z, ip_comm (op1 (mv Z w) w) (Z - _), ip_sub_left, ip_sub_left, hB, hw1,
    ip_comm Z (op1 _ _), hZB]
  ring

lemma ip_rankOne_le (Z : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    ip (rankOne Z k) (rankOne Z k) ≤ ip Z Z := by
  have h1 : ip (rankOne Z k) (rankOne Z k) ≤ score Z (bestv Z k) := by
    rw [rankOne_eq_hat, score_eq_hat, ip_op1_op1, dt_self, dt_self]
    exact (mul_le_mul_of_nonneg_left (nsq_hat_le _) (nsq_nonneg _)).trans (by rw [mul_one])
  have h2 := ip_sub_rankOne Z k
  have h3 := ip_self_nonneg (Z - rankOne Z k)
  linarith

lemma nsq_mv_le_ip (Z : Matrix (Fin n) (Fin m) ℝ) (x : Fin m → ℝ) :
    nsq (mv Z x) ≤ ip Z Z * nsq x := by
  unfold nsq ip
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Z i) x
  simpa only [mv, sq] using this

lemma rank_le_one_op1 (N : Matrix (Fin n) (Fin m) ℝ) (h : N.rank ≤ 1) :
    ∃ (a : Fin n → ℝ) (b : Fin m → ℝ), N = op1 a b := by
  have h' : Module.finrank ℝ (LinearMap.range N.mulVecLin) ≤ 1 := h
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 h'
  have : ∀ j : Fin m, ∃ c : ℝ, c • v = ⟨N.mulVecLin (Pi.single j 1), ⟨_, rfl⟩⟩ := fun j => hv _
  choose c hc using this
  refine ⟨v.1, c, ?_⟩
  ext i j
  have := congrArg (fun w : LinearMap.range N.mulVecLin => w.1 i) (hc j)
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mulVecLin_apply, mulVec_single_one,
    col_apply] at this
  rw [op1, of_apply, mul_comm]
  exact this.symm

/-- The rank-one step is a `tol`-approximate best rank-one approximation. -/
lemma rankOne_approx (hm : 0 < m) (Z : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (tol : ℝ) (ht : 0 < tol)
    (hk : 2 * (m : ℝ) + 2 * m * (ip Z Z + 1) ^ 2 * (tol⁻¹) ^ 4 ≤ 2 ^ k)
    (N : Matrix (Fin n) (Fin m) ℝ) (hN : N.rank ≤ 1) :
    nrm (Z - rankOne Z k) ≤ nrm (Z - N) + tol := by
  obtain ⟨a, b, rfl⟩ := rank_le_one_op1 N hN
  set F := ip Z Z with hF
  have hF0 : 0 ≤ F := ip_self_nonneg Z
  set η := min 1 (tol ^ 2 / (F + 1)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hk' : 2 * (m : ℝ) / η ^ 2 ≤ 2 ^ k := by
    refine le_trans ?_ hk
    have hm0 : (0:ℝ) ≤ 2 * m := by positivity
    rcases min_choice 1 (tol ^ 2 / (F + 1)) with h | h
    · rw [hη, h, one_pow, div_one]
      have : (0:ℝ) ≤ 2 * m * (F + 1) ^ 2 * (tol⁻¹) ^ 4 := by positivity
      linarith
    · rw [hη, h]
      have e : 2 * (m:ℝ) / (tol ^ 2 / (F + 1)) ^ 2 = 2 * m * (F + 1) ^ 2 * (tol⁻¹) ^ 4 := by
        field_simp
      rw [e]; linarith
  have hηF : η * F ≤ tol ^ 2 := by
    have : η * (F + 1) ≤ tol ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [hη0.le]
  have hsq : ip (Z - rankOne Z k) (Z - rankOne Z k) ≤ ip (Z - op1 a b) (Z - op1 a b) + tol ^ 2 := by
    rw [ip_sub_rankOne]
    have e : ip (Z - op1 a b) (Z - op1 a b) = ip Z Z - 2 * dt a (mv Z b) + nsq a * nsq b := by
      rw [ip_sub_left, ip_comm Z, ip_comm (op1 a b) (Z - _), ip_sub_left, ip_sub_left,
        ip_op1_op1, dt_self, dt_self, ip_comm Z (op1 a b), ip_op1_left]
      ring
    rw [e, ← hF]
    by_cases hb : nsq b = 0
    · have : b = 0 := nsq_eq_zero hb
      subst this
      have e0 : mv Z 0 = 0 := by funext i; simp [mv]
      rw [e0, hb]
      have e1 : dt a (0 : Fin n → ℝ) = 0 := by simp [dt]
      rw [e1]
      have hs : score Z (bestv Z k) ≤ ip Z Z := by
        rw [score_eq_hat]
        exact (nsq_mv_le_ip _ _).trans
          ((mul_le_mul_of_nonneg_left (nsq_hat_le _) (ip_self_nonneg Z)).trans (by rw [mul_one]))
      have : 0 ≤ score Z (bestv Z k) := score_nonneg _ _
      -- the zero approximant is the case `x` arbitrary
      have hmax : F ≤ F := le_rfl
      have h1 : nsq (mv Z (hat (bestv Z k))) = score Z (bestv Z k) := (score_eq_hat _ _).symm
      have : F - score Z (bestv Z k) ≤ F := by linarith
      have hsq0 := sq_nonneg tol
      linarith
    · have hbpos : 0 < nsq b := lt_of_le_of_ne (nsq_nonneg b) (Ne.symm hb)
      have h1 := near_max hm Z k η F hη0 (min_le_left _ _) hk'
        (fun x => nsq_mv_le_ip Z x) (hat b) (nsq_hat b hb)
      rw [← score_eq_hat, score] at h1
      have h2 : 2 * dt a (mv Z b) - nsq a * nsq b ≤ nsq (mv Z b) / nsq b := by
        rw [le_div_iff₀ hbpos]
        have h3 := dt_sq_le a (mv Z b)
        rcases eq_or_lt_of_le (nsq_nonneg a) with ha | ha
        · have : dt a (mv Z b) = 0 := by
            rw [← ha, zero_mul] at h3
            exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
          rw [this, ← ha]; simpa using nsq_nonneg (mv Z b)
        · refine le_of_mul_le_mul_left ?_ ha
          nlinarith [sq_nonneg (dt a (mv Z b) - nsq a * nsq b)]
      linarith
  have h0 := ip_self_nonneg (Z - op1 a b)
  unfold nrm
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (ip (Z - op1 a b) (Z - op1 a b)), ht.le]

end MatrixSenseRank.Testing.Supplement.Dev.Rec
end

section
/-! Convergence of rank-one iterative hard thresholding, on a good set of measurements. -/

set_option autoImplicit false
open Matrix
open scoped BigOperators

namespace MatrixSenseRank.Testing.Supplement.Dev.Rec

variable {n m T : ℕ}

/-- One gradient step. -/
noncomputable def gradZ (G : Fin T → Matrix (Fin n) (Fin m) ℝ) (y : Fin T → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  X + (T : ℝ)⁻¹ • ∑ t, (y t - ip X (G t)) • G t

noncomputable def iht (G : Fin T → Matrix (Fin n) (Fin m) ℝ) (y : Fin T → ℝ) (k : ℕ) :
    ℕ → Matrix (Fin n) (Fin m) ℝ
  | 0 => 0
  | t + 1 => rankOne (gradZ G y (iht G y k t)) k

/-- Restricted-isometry property of the measurements, on bilinear forms of unit vectors. -/
def Rip (G : Fin T → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ (u u' : Fin n → ℝ) (v v' : Fin m → ℝ), nsq u = 1 → nsq u' = 1 → nsq v = 1 → nsq v' = 1 →
    |(T : ℝ)⁻¹ * (∑ t, ip (op1 u v) (G t) * ip (op1 u' v') (G t)) - dt u u' * dt v v'| ≤ 1 / 16

def NoiseBound (G : Fin T → Matrix (Fin n) (Fin m) ℝ) (e : Fin T → ℝ) (ν : ℝ) : Prop :=
  ∀ (u : Fin n → ℝ) (v : Fin m → ℝ), nsq u = 1 → nsq v = 1 →
    |(T : ℝ)⁻¹ * ∑ t, e t * ip (op1 u v) (G t)| ≤ ν

lemma op1_smul_smul (a b : ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) :
    op1 (a • u) (b • v) = (a * b) • op1 u v := by
  ext i j
  simp only [op1, of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]; ring

lemma rip_hom {G : Fin T → Matrix (Fin n) (Fin m) ℝ} (h : Rip G) (u u' : Fin n → ℝ)
    (v v' : Fin m → ℝ) :
    |(T : ℝ)⁻¹ * (∑ t, ip (op1 u v) (G t) * ip (op1 u' v') (G t)) - dt u u' * dt v v'|
      ≤ 1 / 16 * (Real.sqrt (nsq u) * Real.sqrt (nsq u') *
          (Real.sqrt (nsq v) * Real.sqrt (nsq v'))) := by
  by_cases h0 : nsq u = 0 ∨ nsq u' = 0 ∨ nsq v = 0 ∨ nsq v' = 0
  · have z : (T : ℝ)⁻¹ * (∑ t, ip (op1 u v) (G t) * ip (op1 u' v') (G t)) - dt u u' * dt v v' = 0 := by
      have o1 : ∀ w : Fin m → ℝ, op1 (0 : Fin n → ℝ) w = 0 := fun w => by ext i j; simp [op1]
      have o2 : ∀ w : Fin n → ℝ, op1 w (0 : Fin m → ℝ) = 0 := fun w => by ext i j; simp [op1]
      have d1 : ∀ w : Fin n → ℝ, dt 0 w = 0 ∧ dt w 0 = 0 := fun w => by simp [dt]
      have d2 : ∀ w : Fin m → ℝ, dt 0 w = 0 ∧ dt w 0 = 0 := fun w => by simp [dt]
      rcases h0 with h0 | h0 | h0 | h0 <;> have := nsq_eq_zero h0 <;> subst this <;>
        simp [o1, o2, (d1 _).1, (d1 _).2, (d2 _).1, (d2 _).2, ip_zero_left]
    rw [z, abs_zero]; positivity
  · simp only [not_or] at h0
    obtain ⟨a, b, c, d⟩ := h0
    have key := h (hat u) (hat u') (hat v) (hat v') (nsq_hat _ a) (nsq_hat _ b) (nsq_hat _ c)
      (nsq_hat _ d)
    set su := Real.sqrt (nsq u) with hsu
    set su' := Real.sqrt (nsq u') with hsu'
    set sv := Real.sqrt (nsq v) with hsv
    set sv' := Real.sqrt (nsq v') with hsv'
    have eu : u = su • hat u := (sqrt_smul_hat u).symm
    have eu' : u' = su' • hat u' := (sqrt_smul_hat u').symm
    have ev : v = sv • hat v := (sqrt_smul_hat v).symm
    have ev' : v' = sv' • hat v' := (sqrt_smul_hat v').symm
    have e : (T : ℝ)⁻¹ * (∑ t, ip (op1 u v) (G t) * ip (op1 u' v') (G t)) - dt u u' * dt v v'
        = (su * su' * (sv * sv')) *
          ((T : ℝ)⁻¹ * (∑ t, ip (op1 (hat u) (hat v)) (G t) * ip (op1 (hat u') (hat v')) (G t))
            - dt (hat u) (hat u') * dt (hat v) (hat v')) := by
      have e1 : op1 u v = (su * sv) • op1 (hat u) (hat v) := by
        conv_lhs => rw [eu, ev]
        rw [op1_smul_smul]
      have e2 : op1 u' v' = (su' * sv') • op1 (hat u') (hat v') := by
        conv_lhs => rw [eu', ev']
        rw [op1_smul_smul]
      have e3 : dt u u' = su * su' * dt (hat u) (hat u') := by
        conv_lhs => rw [eu, eu']
        rw [dt_smul_left, dt_smul_right]; ring
      have e4 : dt v v' = sv * sv' * dt (hat v) (hat v') := by
        conv_lhs => rw [ev, ev']
        rw [dt_smul_left, dt_smul_right]; ring
      rw [e1, e2, e3, e4]
      simp only [ip_smul_left]
      have : ∑ t, su * sv * ip (op1 (hat u) (hat v)) (G t)
            * (su' * sv' * ip (op1 (hat u') (hat v')) (G t))
          = (su * su' * (sv * sv')) *
            ∑ t, ip (op1 (hat u) (hat v)) (G t) * ip (op1 (hat u') (hat v')) (G t) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [this]; ring
    have hpos : 0 ≤ su * su' * (sv * sv') := by positivity
    rw [e, abs_mul, abs_of_nonneg hpos, mul_comm (1/16 : ℝ)]
    exact mul_le_mul_of_nonneg_left key hpos

/-- The deviation of the empirical quadratic form, linear in the error matrix. -/
noncomputable def dev (G : Fin T → Matrix (Fin n) (Fin m) ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ)
    (E : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ip E (op1 u v) - (T : ℝ)⁻¹ * ∑ t, ip E (G t) * ip (op1 u v) (G t)

lemma dev_add (G : Fin T → Matrix (Fin n) (Fin m) ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ)
    (E F : Matrix (Fin n) (Fin m) ℝ) : dev G u v (E + F) = dev G u v E + dev G u v F := by
  unfold dev
  simp only [ip_add_left, add_mul, Finset.sum_add_distrib]
  ring

lemma dev_op1 {G : Fin T → Matrix (Fin n) (Fin m) ℝ} (h : Rip G) (u : Fin n → ℝ) (v : Fin m → ℝ)
    (hu : nsq u = 1) (hv : nsq v = 1) (e : Fin n → ℝ) (f : Fin m → ℝ) :
    |dev G u v (op1 e f)| ≤ 1 / 16 * (Real.sqrt (nsq e) * Real.sqrt (nsq f)) := by
  have := rip_hom h e u f v
  rw [hu, hv, Real.sqrt_one, mul_one, mul_one] at this
  rw [dev, ip_op1_op1, abs_sub_comm]
  exact this

lemma dev_rank_two {G : Fin T → Matrix (Fin n) (Fin m) ℝ} (h : Rip G) (u : Fin n → ℝ)
    (v : Fin m → ℝ) (hu : nsq u = 1) (hv : nsq v = 1) (c a : Fin n → ℝ) (d b : Fin m → ℝ) :
    |dev G u v (op1 c d - op1 a b)| ≤ Real.sqrt 2 / 16 * nrm (op1 c d - op1 a b) := by
  set f1 := hat b with hf1
  set α := dt d f1 with hα
  set d' := d - α • f1 with hd'
  set f2 := hat d' with hf2
  set e1 := α • c - Real.sqrt (nsq b) • a with he1
  set e2 := Real.sqrt (nsq d') • c with he2
  have hb : b = Real.sqrt (nsq b) • f1 := (sqrt_smul_hat b).symm
  have hd : d = α • f1 + Real.sqrt (nsq d') • f2 := by
    rw [hf2, sqrt_smul_hat, hd']; abel
  have hdec : op1 c d - op1 a b = op1 e1 f1 + op1 e2 f2 := by
    ext i j
    have hdj := congrFun hd j
    have hbj := congrFun hb j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdj hbj
    simp only [Matrix.sub_apply, Matrix.add_apply, op1, of_apply, e1, e2, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination (c i) * hdj - (a i) * hbj
  have hf1n : nsq f1 ≤ 1 := nsq_hat_le b
  have hf2n : nsq f2 ≤ 1 := nsq_hat_le d'
  -- orthogonality
  have horth : dt f1 f2 = 0 := by
    by_cases hb0 : nsq b = 0
    · have : f1 = 0 := by rw [hf1, nsq_eq_zero hb0]; simp [hat]
      rw [this]; simp [dt]
    · have h1 : dt d' f1 = 0 := by
        rw [hd', dt_sub_left, dt_smul_left, dt_self, nsq_hat b hb0, ← hα]; ring
      rw [hf2, hat, dt_smul_right, dt_comm, h1, mul_zero]
  have hn1 : nsq e1 * nsq f1 = nsq e1 := by
    by_cases hb0 : nsq b = 0
    · have hf : f1 = 0 := by rw [hf1, nsq_eq_zero hb0]; simp [hat]
      have : e1 = 0 := by
        rw [he1, hb0, Real.sqrt_zero, zero_smul, sub_zero, hα, hf]
        have : dt d 0 = 0 := by simp [dt]
        rw [this, zero_smul]
      rw [this]; simp [nsq]
    · rw [hf1, nsq_hat b hb0, mul_one]
  have hn2 : nsq e2 * nsq f2 = nsq e2 := by
    by_cases hd0 : nsq d' = 0
    · have : e2 = 0 := by rw [he2, hd0, Real.sqrt_zero, zero_smul]
      rw [this]; simp [nsq]
    · rw [hf2, nsq_hat d' hd0, mul_one]
  have hnorm : ip (op1 c d - op1 a b) (op1 c d - op1 a b) = nsq e1 + nsq e2 := by
    rw [hdec, ip_add_left, ip_comm (op1 e1 f1), ip_comm (op1 e2 f2), ip_add_left, ip_add_left,
      ip_op1_op1, ip_op1_op1, ip_op1_op1, ip_op1_op1, dt_comm f2 f1, horth]
    simp only [dt_self, mul_zero, add_zero, zero_add]
    rw [hn1, hn2]
  have s1 : Real.sqrt (nsq e1) * Real.sqrt (nsq f1) = Real.sqrt (nsq e1) := by
    rw [← Real.sqrt_mul (nsq_nonneg _), hn1]
  have s2 : Real.sqrt (nsq e2) * Real.sqrt (nsq f2) = Real.sqrt (nsq e2) := by
    rw [← Real.sqrt_mul (nsq_nonneg _), hn2]
  have b1 := dev_op1 h u v hu hv e1 f1
  have b2 := dev_op1 h u v hu hv e2 f2
  rw [s1] at b1
  rw [s2] at b2
  have key : Real.sqrt (nsq e1) + Real.sqrt (nsq e2) ≤ Real.sqrt 2 * Real.sqrt (nsq e1 + nsq e2) := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine (Real.le_sqrt (by positivity) (by have := nsq_nonneg e1; have := nsq_nonneg e2; positivity)).2 ?_
    nlinarith [Real.sq_sqrt (nsq_nonneg e1), Real.sq_sqrt (nsq_nonneg e2),
      sq_nonneg (Real.sqrt (nsq e1) - Real.sqrt (nsq e2))]
  rw [nrm, hnorm, hdec, dev_add]
  refine (abs_add_le _ _).trans ?_
  calc _ ≤ 1 / 16 * Real.sqrt (nsq e1) + 1 / 16 * Real.sqrt (nsq e2) := add_le_add b1 b2
    _ ≤ _ := by linarith

/-- A bilinear bound on unit vectors is an operator bound. -/
lemma op_of_bilin (hm : 0 < m) (H : Matrix (Fin n) (Fin m) ℝ) (h : ℝ) (h0 : 0 ≤ h)
    (hb : ∀ (u : Fin n → ℝ) (v : Fin m → ℝ), nsq u = 1 → nsq v = 1 → |ip H (op1 u v)| ≤ h)
    (x : Fin m → ℝ) : nsq (mv H x) ≤ h ^ 2 * nsq x := by
  by_cases hx : nsq x = 0
  · have : x = 0 := nsq_eq_zero hx
    subst this
    have : mv H 0 = 0 := by funext i; simp [mv]
    rw [this]; simp [nsq]
  by_cases hH : nsq (mv H x) = 0
  · rw [hH]; exact mul_nonneg (sq_nonneg _) (nsq_nonneg _)
  have key := hb (hat (mv H x)) (hat x) (nsq_hat _ hH) (nsq_hat _ hx)
  rw [ip_comm, ip_op1_left] at key
  have e : dt (hat (mv H x)) (mv H (hat x))
      = (Real.sqrt (nsq (mv H x)))⁻¹ * (Real.sqrt (nsq x))⁻¹ * nsq (mv H x) := by
    conv_lhs => rw [hat, hat, mv_smul, dt_smul_left, dt_smul_right, dt_self]
    ring
  rw [e] at key
  have e2 : (Real.sqrt (nsq (mv H x)))⁻¹ * (Real.sqrt (nsq x))⁻¹ * nsq (mv H x)
      = Real.sqrt (nsq (mv H x)) * (Real.sqrt (nsq x))⁻¹ := by
    rw [mul_right_comm, inv_mul_eq_div, Real.div_sqrt]
  rw [e2, abs_of_nonneg (by positivity)] at key
  have hxpos : 0 < Real.sqrt (nsq x) :=
    Real.sqrt_pos.2 (lt_of_le_of_ne (nsq_nonneg x) (Ne.symm hx))
  rw [← div_eq_mul_inv, div_le_iff₀ hxpos] at key
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) key 2
  rwa [mul_pow, Real.sq_sqrt (nsq_nonneg _), Real.sq_sqrt (nsq_nonneg _)] at this

lemma unit_exists (hm : 0 < m) : ∃ e : Fin m → ℝ, nsq e = 1 :=
  ⟨Pi.single ⟨0, hm⟩ 1, by simp [nsq, Pi.single_apply]⟩

lemma normal_form (hn : 0 < n) (hm : 0 < m) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    ∃ (α : ℝ) (ah : Fin n → ℝ) (bh : Fin m → ℝ), 0 ≤ α ∧ nsq ah = 1 ∧ nsq bh = 1 ∧
      op1 a b = op1 (α • ah) bh ∧ nrm (op1 a b) = α := by
  have key : ∀ {d : ℕ}, 0 < d → ∀ x : Fin d → ℝ,
      ∃ xh : Fin d → ℝ, nsq xh = 1 ∧ x = Real.sqrt (nsq x) • xh := by
    intro d hd x
    by_cases h : nsq x = 0
    · obtain ⟨e, he⟩ := unit_exists hd
      refine ⟨e, he, ?_⟩
      rw [h, Real.sqrt_zero, zero_smul, nsq_eq_zero h]
    · exact ⟨hat x, nsq_hat x h, (sqrt_smul_hat x).symm⟩
  obtain ⟨ah, ha, ea⟩ := key hn a
  obtain ⟨bh, hb, eb⟩ := key hm b
  refine ⟨Real.sqrt (nsq a) * Real.sqrt (nsq b), ah, bh, by positivity, ha, hb, ?_, nrm_op1 a b⟩
  conv_lhs => rw [ea, eb]
  ext i j
  simp only [op1, of_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- One projection step: from an operator-norm bound on the noise to a Frobenius error bound. -/
lemma step_bound (A H Z : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (α h s : ℝ) (ah : Fin n → ℝ)
    (bh : Fin m → ℝ) (hα : 0 ≤ α) (ha : nsq ah = 1) (hb : nsq bh = 1) (hA : A = op1 (α • ah) bh)
    (hZ : Z = A + H) (h0 : 0 ≤ h) (hs : 0 ≤ s) (hH : ∀ x, nsq (mv H x) ≤ h ^ 2 * nsq x)
    (hnear : nsq (mv Z bh) ≤ score Z (bestv Z k) + s) :
    nrm (rankOne Z k - A) ≤ 4 * h + Real.sqrt s := by
  set v := hat (bestv Z k) with hv
  set c := dt bh v with hc
  have hvn : nsq v ≤ 1 := nsq_hat_le _
  have hHv : nsq (mv H v) ≤ h ^ 2 := by
    refine (hH v).trans ?_
    exact (mul_le_mul_of_nonneg_left hvn (sq_nonneg _)).trans (by rw [mul_one])
  have hHb : nsq (mv H bh) ≤ h ^ 2 := by simpa [hb] using hH bh
  have hAx : ∀ x, mv A x = (α * dt bh x) • ah := by
    intro x
    rw [hA, mv_op1, smul_smul, mul_comm]
  have hZv : mv Z v = (α * c) • ah + mv H v := by rw [hZ, mv_madd, hAx]
  have hZb : mv Z bh = α • ah + mv H bh := by
    rw [hZ, mv_madd, hAx, dt_self, hb, mul_one]
  rw [score_eq_hat, ← hv, hZv, hZb, nsq_add, nsq_add, nsq_smul, nsq_smul, ha, dt_smul_left,
    dt_smul_left] at hnear
  -- the sine of the angle
  set w := c • v - bh with hw
  have hcv : nsq v = 1 ∨ v = 0 := by
    by_cases h' : nsq (bestv Z k) = 0
    · right; rw [hv, nsq_eq_zero h']; simp [hat]
    · left; exact nsq_hat _ h'
  have hw2 : nsq w = 1 - c ^ 2 := by
    rw [hw, nsq_sub, nsq_smul, dt_smul_left, dt_comm v, ← hc, hb]
    rcases hcv with h1 | h1
    · rw [h1]; ring
    · have : c = 0 := by rw [hc, h1]; simp [dt]
      rw [this]; ring
  set σ := Real.sqrt (nsq w) with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ2 : σ ^ 2 = 1 - c ^ 2 := by rw [hσ, Real.sq_sqrt (nsq_nonneg _), hw2]
  have hcross : dt ah (mv H (c • v - bh)) ≤ h * σ := by
    refine (le_abs_self _).trans ((abs_dt_le _ _).trans ?_)
    rw [ha, Real.sqrt_one, one_mul]
    have h1 := hH w
    have : Real.sqrt (nsq (mv H w)) ≤ Real.sqrt (h ^ 2 * nsq w) := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0] at this
  have hcross' : dt ah (mv H (c • v - bh)) = c * dt ah (mv H v) - dt ah (mv H bh) := by
    rw [mv_sub, mv_smul, dt_sub_right, dt_smul_right]
  have hmain : (α * σ) ^ 2 ≤ 2 * h * (α * σ) + h ^ 2 + s := by
    have h2 : α * dt ah (mv H (c • v - bh)) ≤ α * (h * σ) := mul_le_mul_of_nonneg_left hcross hα
    rw [hcross'] at h2
    have h3 := nsq_nonneg (mv H bh)
    rw [mul_pow, hσ2]
    nlinarith
  have hx : α * σ ≤ 5 / 2 * h + Real.sqrt s := by
    have hs2 := Real.sq_sqrt hs
    have hsq0 := Real.sqrt_nonneg s
    have h1 : (α * σ - h) ^ 2 ≤ (3 / 2 * h + Real.sqrt s) ^ 2 := by nlinarith [mul_nonneg h0 hsq0]
    have := abs_le_abs_of_nonneg (by positivity : (0:ℝ) ≤ 3 / 2 * h + Real.sqrt s)
      (le_refl (3 / 2 * h + Real.sqrt s))
    have h2 := (abs_le_of_sq_le_sq' h1 (by positivity)).2
    linarith
  have hdiff : rankOne Z k - A = op1 (mv H v) v + op1 (α • ah) w := by
    rw [rankOne_eq_hat, ← hv, hZv, hA]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, op1, of_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hw, Pi.sub_apply]
    ring
  rw [hdiff]
  refine (nrm_add_le _ _).trans ?_
  rw [nrm_op1, nrm_op1, nsq_smul, ha, mul_one, Real.sqrt_sq hα, ← hσ]
  have h1 : Real.sqrt (nsq (mv H v)) ≤ h := by
    have := Real.sqrt_le_sqrt hHv
    rwa [Real.sqrt_sq h0] at this
  have h2 : Real.sqrt (nsq v) ≤ 1 := by
    have := Real.sqrt_le_sqrt hvn
    rwa [Real.sqrt_one] at this
  have h3 : Real.sqrt (nsq (mv H v)) * Real.sqrt (nsq v) ≤ h * 1 :=
    mul_le_mul h1 h2 (Real.sqrt_nonneg _) h0
  linarith

set_option maxHeartbeats 800000 in
/-- Convergence of the iteration. -/
theorem iht_converges (hn : 0 < n) (hm : 0 < m) (hT : 0 < T)
    (G : Fin T → Matrix (Fin n) (Fin m) ℝ) (e y : Fin T → ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (σ δ S : ℝ) (hδ : 0 < δ) (hy : ∀ t, y t = ip (op1 a b) (G t) + e t)
    (hR : Rip G) (hN : NoiseBound G e (δ / 32)) (hE : ∑ t, e t ^ 2 ≤ 2 * σ ^ 2 * T)
    (hS : S = 16 * ((T : ℝ)⁻¹ * (∑ t, y t ^ 2) + σ ^ 2 + δ ^ 2)) (k : ℕ)
    (hk : 131072 * (m : ℝ) * S ^ 2 * (δ⁻¹) ^ 4 ≤ 2 ^ k) :
    nrm (op1 a b - iht G y k k) ≤ δ := by
  obtain ⟨α, ah, bh, hα, ha, hb, hAn, hαn⟩ := normal_form hn hm a b
  set A := op1 a b with hA
  set W := α + δ with hW
  have hW0 : 0 < W := by positivity
  have hTr : (0:ℝ) < T := by exact_mod_cast hT
  set Y := (T : ℝ)⁻¹ * (∑ t, y t ^ 2) with hY
  have hY0 : 0 ≤ Y := mul_nonneg (inv_nonneg.2 hTr.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- the signal strength is bounded by the data
  have hαS : α ^ 2 ≤ 16 / 15 * (2 * Y + 4 * σ ^ 2) := by
    have h1 := hR ah ah bh bh ha ha hb hb
    rw [dt_self, dt_self, ha, hb, mul_one] at h1
    have h2 : 15 / 16 ≤ (T:ℝ)⁻¹ * ∑ t, ip (op1 ah bh) (G t) ^ 2 := by
      have := (abs_le.1 h1).1
      simp only [← sq] at this
      linarith
    have h3 : ∀ t, ip A (G t) = α * ip (op1 ah bh) (G t) := by
      intro t
      rw [hAn, ← ip_smul_left]
      congr 1
      have := op1_smul_smul α 1 ah bh
      rwa [one_smul, mul_one] at this
    have h4 : (T:ℝ)⁻¹ * ∑ t, ip A (G t) ^ 2 ≤ 2 * Y + 4 * σ ^ 2 := by
      have h5 : ∑ t, ip A (G t) ^ 2 ≤ 2 * (∑ t, y t ^ 2) + 2 * ∑ t, e t ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun t _ => ?_
        have : ip A (G t) = y t - e t := by rw [hy t]; ring
        rw [this]; nlinarith [sq_nonneg (y t + e t)]
      have h6 := mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hTr.le)
      refine h6.trans ?_
      have h7 := mul_le_mul_of_nonneg_left hE (inv_nonneg.2 hTr.le)
      have e1 : (T:ℝ)⁻¹ * (2 * σ ^ 2 * T) = 2 * σ ^ 2 := by field_simp
      rw [e1] at h7
      rw [hY, mul_add, mul_left_comm (T:ℝ)⁻¹ 2, mul_left_comm (T:ℝ)⁻¹ 2]
      linarith
    have h8 : (T:ℝ)⁻¹ * ∑ t, ip A (G t) ^ 2 = α ^ 2 * ((T:ℝ)⁻¹ * ∑ t, ip (op1 ah bh) (G t) ^ 2) := by
      simp only [h3, mul_pow, ← Finset.mul_sum]; ring
    rw [h8] at h4
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg α)
    linarith
  have hWS : W ^ 2 ≤ S := by
    have h1 : W ^ 2 ≤ 2 * α ^ 2 + 2 * δ ^ 2 := by
      rw [hW]; nlinarith [sq_nonneg (α - δ)]
    rw [hS]
    nlinarith [sq_nonneg σ, sq_nonneg δ]
  set η := δ ^ 2 / (256 * W ^ 2) with hη
  have hη0 : 0 < η := by positivity
  have hδW : δ ≤ W := by rw [hW]; linarith
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    nlinarith [pow_le_pow_left₀ hδ.le hδW 2]
  have hkη : 2 * (m:ℝ) / η ^ 2 ≤ 2 ^ k := by
    refine le_trans ?_ hk
    have e1 : 2 * (m:ℝ) / η ^ 2 = 131072 * m * (W ^ 2) ^ 2 * (δ⁻¹) ^ 4 := by
      rw [hη]; field_simp; ring
    rw [e1]
    have := pow_le_pow_left₀ (sq_nonneg W) hWS 2
    gcongr
  -- the induction
  have hind : ∀ t, nrm (iht G y k t - A) ≤ α / 2 ^ t + δ / 2 := by
    intro t
    induction t with
    | zero =>
      have e1 : nrm (iht G y k 0 - A) = α := by
        rw [← hαn]
        unfold nrm iht
        congr 1
        unfold ip
        simp
      rw [e1, pow_zero, div_one]; linarith
    | succ t ih =>
      obtain ⟨X, hX⟩ : ∃ X, X = iht G y k t := ⟨_, rfl⟩
      rw [← hX] at ih
      have hXform : ∃ (c : Fin n → ℝ) (d : Fin m → ℝ), X = op1 c d := by
        rw [hX]
        clear hX ih
        cases t with
        | zero => exact ⟨0, 0, by ext i j; simp [iht, op1]⟩
        | succ s => exact ⟨_, _, rfl⟩
      obtain ⟨c, d, hcd⟩ := hXform
      set N := nrm (X - A) with hNn
      have hN0 : 0 ≤ N := Real.sqrt_nonneg _
      have hNW : N ≤ W := by
        refine ih.trans ?_
        have : α / 2 ^ t ≤ α := div_le_self hα (one_le_pow₀ (by norm_num))
        rw [hW]; linarith
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = gradZ G y X := ⟨_, rfl⟩
      obtain ⟨H, hH⟩ : ∃ H, H = Z - A := ⟨_, rfl⟩
      set h := Real.sqrt 2 / 16 * N + δ / 32 with hh
      have h0 : 0 ≤ h := by positivity
      have hbil : ∀ (u : Fin n → ℝ) (v : Fin m → ℝ), nsq u = 1 → nsq v = 1 →
          |ip H (op1 u v)| ≤ h := by
        intro u v hu hv
        have e1 : ip H (op1 u v) = dev G u v (X - A)
            + (T:ℝ)⁻¹ * ∑ t, e t * ip (op1 u v) (G t) := by
          have e2 : H = (X - A) + (T:ℝ)⁻¹ • ∑ t, (y t - ip X (G t)) • G t := by
            rw [hH, hZ, gradZ]; abel
          rw [e2, ip_add_left, ip_smul_left, ip_sum_left, dev]
          have e3 : ∀ t, ip ((y t - ip X (G t)) • G t) (op1 u v)
              = e t * ip (op1 u v) (G t) - ip (X - A) (G t) * ip (op1 u v) (G t) := by
            intro t
            rw [ip_smul_left, ip_comm (G t), ip_sub_left, hy t]; ring
          simp only [e3, Finset.sum_sub_distrib]
          ring
        rw [e1, hh]
        refine (abs_add_le _ _).trans (add_le_add ?_ (hN u v hu hv))
        rw [hNn, hcd, hA]
        exact dev_rank_two hR u v hu hv c a d b
      have hHop := op_of_bilin hm H h h0 hbil
      have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hh1 : h ≤ 3 / 32 * N + δ / 32 := by
        have := mul_le_mul_of_nonneg_right hsqrt2 hN0
        rw [hh]; linarith
      have hhW : h ≤ W / 8 := by linarith
      set Λ := (α + h) ^ 2 with hΛ
      have hZA : Z = A + H := by rw [hH]; abel
      have hZop : ∀ x, nsq (mv Z x) ≤ Λ * nsq x := by
        intro x
        have hAx : mv A x = (α * dt bh x) • ah := by rw [hAn, mv_op1, smul_smul, mul_comm]
        have h1 : nsq (mv A x) ≤ α ^ 2 * nsq x := by
          rw [hAx, nsq_smul, ha, mul_one, mul_pow]
          have := dt_sq_le bh x
          rw [hb, one_mul] at this
          exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
        have h2 := hHop x
        have h3 : dt (mv A x) (mv H x) ≤ α * h * nsq x := by
          refine (le_abs_self _).trans ((abs_dt_le _ _).trans ?_)
          have s1 := Real.sqrt_le_sqrt h1
          have s2 := Real.sqrt_le_sqrt h2
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hα] at s1
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0] at s2
          refine (mul_le_mul s1 s2 (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq ?_)
          rw [mul_mul_mul_comm, Real.mul_self_sqrt (nsq_nonneg x)]
        rw [hZA, mv_madd, nsq_add, hΛ]
        nlinarith
      have hnear := near_max hm Z k η Λ hη0 hη1 hkη hZop bh hb
      have hstep := step_bound A H Z k α h (η * Λ) ah bh hα ha hb hAn hZA h0
        (mul_nonneg hη0.le (sq_nonneg _)) hHop hnear
      have hsl : Real.sqrt (η * Λ) ≤ δ / 8 := by
        rw [Real.sqrt_le_left (by positivity)]
        have h1 : Λ ≤ 4 * W ^ 2 := by
          have : α + h ≤ 2 * W := by
            have : α ≤ W := by rw [hW]; linarith
            linarith
          have := pow_le_pow_left₀ (by positivity) this 2
          rw [hΛ]; linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hη0.le
        have h3 : η * (4 * W ^ 2) = δ ^ 2 / 64 := by rw [hη]; field_simp; ring
        rw [h3] at h2
        linarith
      have e1 : iht G y k (t+1) = rankOne Z k := by
        rw [hZ, hX]
        exact iht.eq_2 G y k t
      rw [e1]
      refine hstep.trans ?_
      have h4 : 4 * h ≤ N / 2 + δ / 8 := by linarith only [hh1, hN0, hδ]
      have h5 : α / 2 ^ (t+1) = (α / 2 ^ t) / 2 := by rw [pow_succ, div_div]
      rw [h5]
      linarith only [h4, hsl, ih]
  have h1 := hind k
  have h2 : α / 2 ^ k ≤ δ / 2 := by
    have h3 : 2 * α / δ ≤ 2 ^ k := by
      refine le_trans ?_ hk
      have h4 : (W / δ) ^ 4 ≤ S ^ 2 * (δ⁻¹) ^ 4 := by
        have := pow_le_pow_left₀ (sq_nonneg W) hWS 2
        rw [div_pow, div_eq_mul_inv, inv_pow]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc W ^ 4 = (W ^ 2) ^ 2 := by ring
          _ ≤ S ^ 2 := this
      have h5 : 1 ≤ W / δ := (one_le_div hδ).2 hδW
      have h6 : W / δ ≤ (W / δ) ^ 4 := le_self_pow₀ h5 (by norm_num)
      have h7 : α / δ ≤ W / δ := by
        apply div_le_div_of_nonneg_right _ hδ.le
        rw [hW]; linarith
      have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
      have h8 : (0:ℝ) ≤ S ^ 2 * (δ⁻¹) ^ 4 := by positivity
      have h9 : 1 * (S ^ 2 * (δ⁻¹) ^ 4) ≤ (m:ℝ) * (S ^ 2 * (δ⁻¹) ^ 4) :=
        mul_le_mul_of_nonneg_right hm1 h8
      have h10 : 2 * α / δ = 2 * (α / δ) := by ring
      rw [h10]
      linarith
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hδ] at h3
    linarith
  have e1 : nrm (A - iht G y k k) = nrm (iht G y k k - A) := by
    unfold nrm
    congr 1
    unfold ip
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [Matrix.sub_apply]; ring
  rw [e1]; linarith

end MatrixSenseRank.Testing.Supplement.Dev.Rec
end

section
/-! Gaussian measurements: nets and concentration give the good event of `iht_converges`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace MatrixSenseRank.Testing.Supplement.Dev.Rec

variable {n m T d : ℕ}

noncomputable abbrev γ1 : Measure ℝ := gaussianReal 0 1
noncomputable abbrev gm (n m : ℕ) : Measure (Fin n → Fin m → ℝ) :=
  Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin m => γ1))
noncomputable abbrev nl (σ : ℝ) : Measure ℝ := gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

instance (σ : ℝ) : IsProbabilityMeasure (nl σ) := instIsProbabilityMeasureGaussianReal _ _

lemma nl_map (σ : ℝ) : γ1.map (fun x => σ * x) = nl σ := by
  rw [γ1, gaussianReal_map_const_mul, mul_zero]
  congr 1
  exact mul_one _

/-! ### Nets on the sphere -/

lemma norm_toLp (x : Fin d → ℝ) : ‖WithLp.toLp 2 x‖ = Real.sqrt (nsq x) := by
  rw [EuclideanSpace.norm_eq]
  simp [nsq]

lemma net (hd : 0 < d) : ∃ S : Finset (Fin d → ℝ), S.card ≤ 17 ^ d ∧ (∀ s ∈ S, nsq s = 1) ∧
    ∀ x : Fin d → ℝ, nsq x = 1 → ∃ s ∈ S, Real.sqrt (nsq (x - s)) ≤ 1 / 8 := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let E := EuclideanSpace ℝ (Fin d)
  let Sep : Finset E → Prop := fun S => (∀ s ∈ S, ‖s‖ = 1) ∧
    (S : Set E).Pairwise (fun a b => 1 / 8 < dist a b)
  have bound : ∀ S : Finset E, Sep S → S.card ≤ 17 ^ d := by
    intro S hS
    have hdisj : (S : Set E).PairwiseDisjoint (fun s => Metric.ball s (1/16 : ℝ)) := by
      intro a ha b hb hab
      refine Metric.ball_disjoint_ball ?_
      have := hS.2 ha hb hab
      linarith
    have hsub : (⋃ s ∈ S, Metric.ball s (1/16 : ℝ)) ⊆ Metric.ball (0 : E) (17/16) := by
      refine Set.iUnion₂_subset fun s hs => ?_
      refine Metric.ball_subset_ball' ?_
      rw [dist_zero_right, hS.1 s hs]; norm_num
    have h1 := measure_mono (μ := volume) hsub
    rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)] at h1
    have hb : ∀ (x : E) (r : ℝ), 0 < r → volume (Metric.ball x r)
        = ENNReal.ofReal (r ^ d) * volume (Metric.ball (0 : E) 1) := by
      intro x r hr
      rw [Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin]
    have e : ∑ s ∈ S, volume (Metric.ball s (1/16 : ℝ))
        = (S.card : ℝ≥0∞) * (ENNReal.ofReal ((1/16) ^ d) * volume (Metric.ball (0 : E) 1)) := by
      rw [Finset.sum_congr rfl (fun s _ => hb s _ (by norm_num)), Finset.sum_const, nsmul_eq_mul]
    rw [e, hb 0 (17/16) (by norm_num), ← mul_assoc] at h1
    have h2 := (ENNReal.mul_le_mul_iff_left (Metric.measure_ball_pos volume (0:E) one_pos).ne'
      measure_ball_lt_top.ne).1 h1
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    have h3 : (S.card : ℝ) ≤ 17 ^ d := by
      have e1 : ((17:ℝ)/16) ^ d = 17 ^ d * (1/16) ^ d := by rw [← mul_pow]; norm_num
      rw [e1] at h2
      exact le_of_mul_le_mul_right h2 (by positivity)
    exact_mod_cast h3
  let P : ℕ → Prop := fun k => ∃ S : Finset E, Sep S ∧ S.card = k
  have P0 : P 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  set K := Nat.findGreatest P (17 ^ d) with hK
  have PK : P K := Nat.findGreatest_spec (Nat.zero_le _) P0
  obtain ⟨S, hS, hcard⟩ := PK
  have cover : ∀ x : E, ‖x‖ = 1 → ∃ s ∈ S, dist x s ≤ 1 / 8 := by
    intro x hx
    by_contra hc
    have hc' : ∀ s ∈ S, 1 / 8 < dist x s := fun s hs => not_le.1 fun h => hc ⟨s, hs, h⟩
    have hxS : x ∉ S := by
      intro h
      have := hc' x h
      rw [dist_self] at this; linarith
    have hS' : Sep (insert x S) := by
      constructor
      · intro s hs
        rcases Finset.mem_insert.1 hs with rfl | hs
        · exact hx
        · exact hS.1 s hs
      · rw [Finset.coe_insert]
        refine Set.Pairwise.insert hS.2 fun b hb _ => ?_
        exact ⟨hc' b hb, by rw [dist_comm]; exact hc' b hb⟩
    have h1 := bound _ hS'
    rw [Finset.card_insert_of_notMem hxS] at h1
    have h2 : P (S.card + 1) := ⟨_, hS', Finset.card_insert_of_notMem hxS⟩
    have := Nat.le_findGreatest h1 h2
    lia
  refine ⟨S.image (fun s => WithLp.ofLp s), (Finset.card_image_le).trans (bound S hS), ?_, ?_⟩
  · intro s hs
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hs
    have h1 := hS.1 z hz
    have h2 := norm_toLp (WithLp.ofLp z)
    rw [WithLp.toLp_ofLp, h1] at h2
    have := congrArg (· ^ 2) h2
    simp only [one_pow, Real.sq_sqrt (nsq_nonneg _)] at this
    exact this.symm
  · intro x hx
    have h1 : ‖WithLp.toLp 2 x‖ = 1 := by rw [norm_toLp, hx, Real.sqrt_one]
    obtain ⟨s, hs, h⟩ := cover _ h1
    refine ⟨WithLp.ofLp s, Finset.mem_image_of_mem _ hs, ?_⟩
    rw [← norm_toLp, WithLp.toLp_sub, WithLp.toLp_ofLp, ← dist_eq_norm]
    exact h

lemma sphere_compact : IsCompact {x : Fin d → ℝ | nsq x = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_eq (by unfold nsq; fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := 1)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : x i ^ 2 ≤ 1 := by
      rw [← hx]
      exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    exact (sq_le_one_iff_abs_le_one _).1 h1

/-- Homogeneous bound: a linear functional bounded on the unit sphere. -/
lemma lin_sphere (f : (Fin d → ℝ) → ℝ) (hsmul : ∀ (c : ℝ) x, f (c • x) = c * f x) (K : ℝ)
    (h : ∀ x, nsq x = 1 → |f x| ≤ K) (w : Fin d → ℝ) : |f w| ≤ K * Real.sqrt (nsq w) := by
  by_cases hw : nsq w = 0
  · have : w = (0:ℝ) • w := by rw [zero_smul]; exact nsq_eq_zero hw
    rw [this, hsmul, zero_mul, abs_zero, zero_smul]
    simp [nsq]
  conv_lhs => rw [← sqrt_smul_hat w]
  rw [hsmul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm K]
  exact mul_le_mul_of_nonneg_left (h _ (nsq_hat w hw)) (Real.sqrt_nonneg _)

/-! ### Rip and noise from nets -/

noncomputable def Qf (G : Fin T → Matrix (Fin n) (Fin m) ℝ) (u u' : Fin n → ℝ)
    (v v' : Fin m → ℝ) : ℝ :=
  (T : ℝ)⁻¹ * (∑ t, ip (op1 u v) (G t) * ip (op1 u' v') (G t)) - dt u u' * dt v v'

noncomputable def Bf (G : Fin T → Matrix (Fin n) (Fin m) ℝ) (e : Fin T → ℝ) (u : Fin n → ℝ)
    (v : Fin m → ℝ) : ℝ := (T : ℝ)⁻¹ * ∑ t, e t * ip (op1 u v) (G t)

lemma ip_op1_eq (u : Fin n → ℝ) (v : Fin m → ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ip (op1 u v) B = ∑ i, ∑ j, u i * v j * B i j := rfl

lemma ip_op1_smulL (c : ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ip (op1 (c • u) v) B = c * ip (op1 u v) B := by
  have h := op1_smul_smul c 1 u v
  rw [one_smul, mul_one] at h
  rw [h, ip_smul_left]

lemma ip_op1_smulR (c : ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ip (op1 u (c • v)) B = c * ip (op1 u v) B := by
  have h := op1_smul_smul 1 c u v
  rw [one_smul, one_mul] at h
  rw [h, ip_smul_left]

lemma ip_op1_subL (u u0 : Fin n → ℝ) (v : Fin m → ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ip (op1 (u - u0) v) B = ip (op1 u v) B - ip (op1 u0 v) B := by
  rw [← ip_sub_left]; congr 1; ext i j; simp [op1, sub_mul]

lemma ip_op1_subR (u : Fin n → ℝ) (v v0 : Fin m → ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ip (op1 u (v - v0)) B = ip (op1 u v) B - ip (op1 u v0) B := by
  rw [← ip_sub_left]; congr 1; ext i j; simp [op1, mul_sub]

section Qlin
variable (G : Fin T → Matrix (Fin n) (Fin m) ℝ) (u u' u0 : Fin n → ℝ) (v v' v0 : Fin m → ℝ) (c : ℝ)

lemma Qf_swap : Qf G u u' v v' = Qf G u' u v' v := by
  unfold Qf
  rw [dt_comm u, dt_comm v]
  simp only [mul_comm (ip (op1 u v) _)]

lemma Qf_smul1 : Qf G (c • u) u' v v' = c * Qf G u u' v v' := by
  unfold Qf
  simp only [ip_op1_smulL, dt_smul_left, mul_assoc, ← Finset.mul_sum]
  ring

lemma Qf_smul3 : Qf G u u' (c • v) v' = c * Qf G u u' v v' := by
  unfold Qf
  simp only [ip_op1_smulR, dt_smul_left, mul_assoc, ← Finset.mul_sum]
  ring

lemma Qf_sub1 : Qf G (u - u0) u' v v' = Qf G u u' v v' - Qf G u0 u' v v' := by
  unfold Qf
  simp only [ip_op1_subL, dt_sub_left, sub_mul, Finset.sum_sub_distrib]
  ring

lemma Qf_sub3 : Qf G u u' (v - v0) v' = Qf G u u' v v' - Qf G u u' v0 v' := by
  unfold Qf
  simp only [ip_op1_subR, dt_sub_left, sub_mul, Finset.sum_sub_distrib]
  ring

end Qlin

lemma rip_of_net (hn : 0 < n) (hm : 0 < m) (G : Fin T → Matrix (Fin n) (Fin m) ℝ)
    (S : Finset (Fin n → ℝ)) (R : Finset (Fin m → ℝ)) (hS1 : ∀ s ∈ S, nsq s = 1)
    (hR1 : ∀ s ∈ R, nsq s = 1)
    (hS : ∀ x : Fin n → ℝ, nsq x = 1 → ∃ s ∈ S, Real.sqrt (nsq (x - s)) ≤ 1 / 8)
    (hR : ∀ x : Fin m → ℝ, nsq x = 1 → ∃ s ∈ R, Real.sqrt (nsq (x - s)) ≤ 1 / 8)
    (h : ∀ a ∈ S, ∀ a' ∈ S, ∀ b ∈ R, ∀ b' ∈ R, |Qf G a a' b b'| ≤ 1 / 32) : Rip G := by
  set D : Set (((Fin n → ℝ) × (Fin n → ℝ)) × ((Fin m → ℝ) × (Fin m → ℝ))) :=
    ({x | nsq x = 1} ×ˢ {x | nsq x = 1}) ×ˢ ({x | nsq x = 1} ×ˢ {x | nsq x = 1}) with hD
  have hDc : IsCompact D :=
    (sphere_compact.prod sphere_compact).prod (sphere_compact.prod sphere_compact)
  obtain ⟨e1, he1⟩ := unit_exists hn
  obtain ⟨e2, he2⟩ := unit_exists hm
  have hDne : D.Nonempty := ⟨((e1, e1), (e2, e2)), ⟨he1, he1⟩, ⟨he2, he2⟩⟩
  have hcont : Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ((Fin m → ℝ) × (Fin m → ℝ)) =>
      |Qf G p.1.1 p.1.2 p.2.1 p.2.2|) := by
    unfold Qf dt
    simp only [ip_op1_eq]
    fun_prop
  obtain ⟨p, hp, hmax⟩ := hDc.exists_isMaxOn hDne hcont.continuousOn
  obtain ⟨K, hK⟩ : ∃ K, K = |Qf G p.1.1 p.1.2 p.2.1 p.2.2| := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ abs_nonneg _
  have hle : ∀ (u u' : Fin n → ℝ) (v v' : Fin m → ℝ), nsq u = 1 → nsq u' = 1 → nsq v = 1 →
      nsq v' = 1 → |Qf G u u' v v'| ≤ K := by
    intro u u' v v' a b c d
    have hmem : ((u, u'), (v, v')) ∈ D := ⟨⟨a, b⟩, ⟨c, d⟩⟩
    have := isMaxOn_iff.1 hmax _ hmem
    rw [hK]
    exact this
  have l1 : ∀ (w u' : Fin n → ℝ) (v v' : Fin m → ℝ), nsq u' = 1 → nsq v = 1 → nsq v' = 1 →
      |Qf G w u' v v'| ≤ K * Real.sqrt (nsq w) := by
    intro w u' v v' b c d
    exact lin_sphere (fun x => Qf G x u' v v') (fun r x => Qf_smul1 _ _ _ _ _ _) K
      (fun x hx => hle x u' v v' hx b c d) w
  have l3 : ∀ (u u' : Fin n → ℝ) (w v' : Fin m → ℝ), nsq u = 1 → nsq u' = 1 → nsq v' = 1 →
      |Qf G u u' w v'| ≤ K * Real.sqrt (nsq w) := by
    intro u u' w v' a b d
    exact lin_sphere (fun x => Qf G u u' x v') (fun r x => Qf_smul3 _ _ _ _ _ _) K
      (fun x hx => hle u u' x v' a b hx d) w
  have hKb : K ≤ 1 / 16 := by
    obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := p
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp
    simp only [Set.mem_setOf_eq] at h1 h2 h3 h4
    obtain ⟨a1, m1, d1⟩ := hS x1 h1
    obtain ⟨a2, m2, d2⟩ := hS x2 h2
    obtain ⟨a3, m3, d3⟩ := hR x3 h3
    obtain ⟨a4, m4, d4⟩ := hR x4 h4
    have t1 : |Qf G (x1 - a1) x2 x3 x4| ≤ K / 8 :=
      (l1 _ _ _ _ h2 h3 h4).trans ((mul_le_mul_of_nonneg_left d1 hK0).trans (by linarith))
    have t2 : |Qf G a1 (x2 - a2) x3 x4| ≤ K / 8 := by
      rw [Qf_swap]
      exact (l1 _ _ _ _ (hS1 _ m1) h4 h3).trans
        ((mul_le_mul_of_nonneg_left d2 hK0).trans (by linarith))
    have t3 : |Qf G a1 a2 (x3 - a3) x4| ≤ K / 8 :=
      (l3 _ _ _ _ (hS1 _ m1) (hS1 _ m2) h4).trans
        ((mul_le_mul_of_nonneg_left d3 hK0).trans (by linarith))
    have t4 : |Qf G a1 a2 a3 (x4 - a4)| ≤ K / 8 := by
      rw [Qf_swap]
      exact (l3 _ _ _ _ (hS1 _ m2) (hS1 _ m1) (hR1 _ m3)).trans
        ((mul_le_mul_of_nonneg_left d4 hK0).trans (by linarith))
    have t0 := h a1 m1 a2 m2 a3 m3 a4 m4
    have e : Qf G x1 x2 x3 x4 = Qf G a1 a2 a3 a4 + Qf G (x1 - a1) x2 x3 x4
        + Qf G a1 (x2 - a2) x3 x4 + Qf G a1 a2 (x3 - a3) x4 + Qf G a1 a2 a3 (x4 - a4) := by
      have s2 : Qf G a1 (x2 - a2) x3 x4 = Qf G a1 x2 x3 x4 - Qf G a1 a2 x3 x4 := by
        rw [Qf_swap, Qf_sub1, Qf_swap G x2, Qf_swap G a2]
      have s4 : Qf G a1 a2 a3 (x4 - a4) = Qf G a1 a2 a3 x4 - Qf G a1 a2 a3 a4 := by
        rw [Qf_swap, Qf_sub3, Qf_swap G a2 a1 x4, Qf_swap G a2 a1 a4]
      rw [s2, s4, Qf_sub1, Qf_sub3]; ring
    have : K ≤ 1 / 32 + K / 2 := by
      have hK' : K = |Qf G x1 x2 x3 x4| := hK
      conv_lhs => rw [hK', e]
      have a := abs_add_le (Qf G a1 a2 a3 a4 + Qf G (x1 - a1) x2 x3 x4
        + Qf G a1 (x2 - a2) x3 x4 + Qf G a1 a2 (x3 - a3) x4) (Qf G a1 a2 a3 (x4 - a4))
      have b := abs_add_le (Qf G a1 a2 a3 a4 + Qf G (x1 - a1) x2 x3 x4
        + Qf G a1 (x2 - a2) x3 x4) (Qf G a1 a2 (x3 - a3) x4)
      have c := abs_add_le (Qf G a1 a2 a3 a4 + Qf G (x1 - a1) x2 x3 x4) (Qf G a1 (x2 - a2) x3 x4)
      have d := abs_add_le (Qf G a1 a2 a3 a4) (Qf G (x1 - a1) x2 x3 x4)
      linarith
    linarith
  intro u u' v v' a b c d
  exact (hle u u' v v' a b c d).trans hKb

lemma noise_of_net (hn : 0 < n) (hm : 0 < m) (G : Fin T → Matrix (Fin n) (Fin m) ℝ)
    (e : Fin T → ℝ) (S : Finset (Fin n → ℝ)) (R : Finset (Fin m → ℝ))
    (hS1 : ∀ s ∈ S, nsq s = 1)
    (hS : ∀ x : Fin n → ℝ, nsq x = 1 → ∃ s ∈ S, Real.sqrt (nsq (x - s)) ≤ 1 / 8)
    (hR : ∀ x : Fin m → ℝ, nsq x = 1 → ∃ s ∈ R, Real.sqrt (nsq (x - s)) ≤ 1 / 8)
    (ν : ℝ) (hν : 0 ≤ ν) (h : ∀ a ∈ S, ∀ b ∈ R, |Bf G e a b| ≤ ν) : NoiseBound G e (2 * ν) := by
  set D : Set ((Fin n → ℝ) × (Fin m → ℝ)) := {x | nsq x = 1} ×ˢ {x | nsq x = 1} with hD
  have hDc : IsCompact D := sphere_compact.prod sphere_compact
  obtain ⟨e1, he1⟩ := unit_exists hn
  obtain ⟨e2, he2⟩ := unit_exists hm
  have hDne : D.Nonempty := ⟨(e1, e2), he1, he2⟩
  have hcont : Continuous (fun p : (Fin n → ℝ) × (Fin m → ℝ) => |Bf G e p.1 p.2|) := by
    unfold Bf
    simp only [ip_op1_eq]
    fun_prop
  obtain ⟨p, hp, hmax⟩ := hDc.exists_isMaxOn hDne hcont.continuousOn
  obtain ⟨K, hK⟩ : ∃ K, K = |Bf G e p.1 p.2| := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ abs_nonneg _
  have hle : ∀ u v, nsq u = 1 → nsq v = 1 → |Bf G e u v| ≤ K := by
    intro u v a b
    have hmem : (u, v) ∈ D := ⟨a, b⟩
    have := isMaxOn_iff.1 hmax _ hmem
    rw [hK]
    exact this
  have smulL : ∀ (c : ℝ) u v, Bf G e (c • u) v = c * Bf G e u v := by
    intro c u v
    unfold Bf
    simp only [ip_op1_smulL]
    rw [mul_left_comm c, Finset.mul_sum (a := c)]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  have smulR : ∀ (c : ℝ) u v, Bf G e u (c • v) = c * Bf G e u v := by
    intro c u v
    unfold Bf
    simp only [ip_op1_smulR]
    rw [mul_left_comm c, Finset.mul_sum (a := c)]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  have subL : ∀ u u0 v, Bf G e (u - u0) v = Bf G e u v - Bf G e u0 v := by
    intro u u0 v
    unfold Bf
    simp only [ip_op1_subL, mul_sub, Finset.sum_sub_distrib]
  have subR : ∀ u v v0, Bf G e u (v - v0) = Bf G e u v - Bf G e u v0 := by
    intro u v v0
    unfold Bf
    simp only [ip_op1_subR, mul_sub, Finset.sum_sub_distrib]
  have hKb : K ≤ 2 * ν := by
    obtain ⟨x1, x2⟩ := p
    obtain ⟨h1, h2⟩ := hp
    simp only [Set.mem_setOf_eq] at h1 h2
    obtain ⟨a1, m1, d1⟩ := hS x1 h1
    obtain ⟨a2, m2, d2⟩ := hR x2 h2
    have t1 : |Bf G e (x1 - a1) x2| ≤ K / 8 := by
      refine (lin_sphere (fun x => Bf G e x x2) (fun r x => smulL r x x2) K
        (fun x hx => hle x x2 hx h2) _).trans ?_
      exact (mul_le_mul_of_nonneg_left d1 hK0).trans (by linarith)
    have t2 : |Bf G e a1 (x2 - a2)| ≤ K / 8 := by
      refine (lin_sphere (fun x => Bf G e a1 x) (fun r x => smulR r a1 x) K
        (fun x hx => hle a1 x (hS1 _ m1) hx) _).trans ?_
      exact (mul_le_mul_of_nonneg_left d2 hK0).trans (by linarith)
    have t0 := h a1 m1 a2 m2
    have e' : Bf G e x1 x2 = Bf G e a1 a2 + Bf G e (x1 - a1) x2 + Bf G e a1 (x2 - a2) := by
      rw [subL, subR]; ring
    have : K ≤ ν + K / 4 := by
      have hK' : K = |Bf G e x1 x2| := hK
      conv_lhs => rw [hK', e']
      have a := abs_add_le (Bf G e a1 a2 + Bf G e (x1 - a1) x2) (Bf G e a1 (x2 - a2))
      have b := abs_add_le (Bf G e a1 a2) (Bf G e (x1 - a1) x2)
      linarith
    linarith
  intro u v a b
  exact (hle u v a b).trans hKb

/-! ### Gaussian linear functionals -/

lemma measurable_ipOf (W : Matrix (Fin n) (Fin m) ℝ) :
    Measurable (fun f : Fin n → Fin m → ℝ => ip (Matrix.of f) W) := by
  unfold ip
  simp only [Matrix.of_apply]
  fun_prop

lemma map_ip (W : Matrix (Fin n) (Fin m) ℝ) :
    (gm n m).map (fun f => ip (Matrix.of f) W) = gaussianReal 0 (ip W W).toNNReal := by
  have hmeas := measurable_ipOf W
  have : IsProbabilityMeasure ((gm n m).map (fun f => ip (Matrix.of f) W)) :=
    Measure.isProbabilityMeasure_map hmeas.aemeasurable
  refine Measure.ext_of_charFun ?_
  funext s
  rw [charFun_gaussianReal, charFun_apply_real,
    integral_map hmeas.aemeasurable (by fun_prop)]
  have hprod : ∀ f : Fin n → Fin m → ℝ,
      Complex.exp ((s : ℂ) * (ip (Matrix.of f) W : ℂ) * Complex.I)
      = ∏ i, ∏ j, Complex.exp (((s * W i j : ℝ) : ℂ) * (f i j : ℂ) * Complex.I) := by
    intro f
    simp only [← Complex.exp_sum]
    congr 1
    unfold ip
    simp only [Matrix.of_apply]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hprod]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin n => Measure.pi fun _ : Fin m => γ1)
    (f := fun i (x : Fin m → ℝ) => ∏ j, Complex.exp (((s * W i j : ℝ) : ℂ) * (x j : ℂ)
      * Complex.I))]
  have hone : ∀ c : ℝ, ∫ x : ℝ, Complex.exp ((c : ℂ) * (x : ℂ) * Complex.I) ∂γ1
      = Complex.exp (-((c:ℂ) ^ 2) / 2) := by
    intro c
    have h2 := charFun_gaussianReal (μ := 0) (v := 1) c
    rw [charFun_apply_real] at h2
    rw [h2]
    congr 1; push_cast; ring
  have hrow : ∀ i : Fin n, ∫ x : Fin m → ℝ, ∏ j, Complex.exp (((s * W i j : ℝ) : ℂ)
        * (x j : ℂ) * Complex.I) ∂Measure.pi (fun _ : Fin m => γ1)
      = ∏ j, Complex.exp (-(((s * W i j : ℝ) : ℂ) ^ 2) / 2) := by
    intro i
    rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin m => γ1)
      (f := fun j (y : ℝ) => Complex.exp (((s * W i j : ℝ) : ℂ) * (y : ℂ) * Complex.I))]
    exact Finset.prod_congr rfl fun j _ => hone _
  rw [Finset.prod_congr rfl fun i _ => hrow i]
  simp only [← Complex.exp_sum]
  congr 1
  rw [Real.coe_toNNReal _ (ip_self_nonneg W)]
  unfold ip
  push_cast
  simp only [mul_zero, zero_mul, zero_sub, Finset.sum_mul, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### Exponential moments and tails -/

lemma lintegral_pi_prod {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : (i : ι) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (i : ι) → α i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  have hi : iIndepFun (fun i (x : ∀ i, α i) => f i (x i)) (Measure.pi μ) :=
    iIndepFun_pi (X := f) (fun i => (hf i).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi
    (fun i => (hf i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (measurePreserving_eval μ i).lintegral_comp (hf i)

lemma lintegral_exp_sq_gauss (c : ℝ) (hc : 0 < 1 - 2 * c) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (c * x ^ 2)) ∂γ1
      = ENNReal.ofReal (Real.sqrt (1 - 2 * c))⁻¹ := by
  have key : ∫⁻ x, ENNReal.ofReal (Real.exp (c * x ^ 2)) ∂γ1
      = ∫⁻ x, ENNReal.ofReal ((Real.sqrt (1 - 2 * c))⁻¹) *
          gaussianPDF 0 (1 - 2 * c)⁻¹.toNNReal x := by
    rw [γ1, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one,
      Real.coe_toNNReal _ (inv_pos.2 hc).le]
    have h1 : Real.sqrt (2 * Real.pi * (1 - 2 * c)⁻¹)
        = Real.sqrt (2 * Real.pi) * (Real.sqrt (1 - 2 * c))⁻¹ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_inv]
    have h2 : Real.sqrt (1 - 2 * c) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have h4 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    rw [h1, mul_assoc, ← Real.exp_add]
    have h3 : -x ^ 2 / 2 + c * x ^ 2 = -x ^ 2 / (2 * (1 - 2 * c)⁻¹) := by
      field_simp
      ring
    rw [h3]
    field_simp
  rw [key, lintegral_const_mul _ (measurable_gaussianPDF _ _), lintegral_gaussianPDF_eq_one, mul_one]
  have := inv_pos.2 hc
  simpa using this

/-- Markov's inequality for an exponential. -/
lemma exp_markov {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (hf : Measurable f) (a B : ℝ)
    (h : ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ ≤ ENNReal.ofReal (Real.exp B)) :
    μ.real {x | a ≤ f x} ≤ Real.exp (B - a) := by
  have h1 := mul_meas_ge_le_lintegral₀ (μ := μ) (f := fun x => ENNReal.ofReal (Real.exp (f x)))
    (by fun_prop) (ENNReal.ofReal (Real.exp a))
  have e : {x | ENNReal.ofReal (Real.exp a) ≤ ENNReal.ofReal (Real.exp (f x))} = {x | a ≤ f x} := by
    ext x
    simp only [Set.mem_setOf_eq]
    rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _), Real.exp_le_exp]
  rw [e] at h1
  have h2 := h1.trans h
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h3
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h3

lemma sqrt_inv_le_exp (x B : ℝ) (hx : 0 < x) (h : Real.exp (-(2 * B)) ≤ x) :
    (Real.sqrt x)⁻¹ ≤ Real.exp B := by
  have h1 : Real.exp (-B) ≤ Real.sqrt x := by
    refine (Real.le_sqrt (Real.exp_nonneg _) hx.le).2 ?_
    rw [← Real.exp_nat_mul]
    convert h using 2
    push_cast; ring
  rw [inv_le_comm₀ (Real.sqrt_pos.2 hx) (Real.exp_pos _), ← Real.exp_neg]
  exact h1

lemma exp_le_one_sub {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) : Real.exp (-(z + z ^ 2)) ≤ 1 - z := by
  have h2 : (1 - z)⁻¹ ≤ Real.exp (z + z ^ 2) := by
    have h3 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ z + z ^ 2 by positivity)
    refine le_trans ?_ h3
    have hz : 0 < 1 - z := by linarith
    rw [inv_eq_one_div, div_le_iff₀ hz]
    nlinarith [mul_nonneg h0 (mul_nonneg h0 h0), mul_nonneg (mul_nonneg h0 h0) (mul_nonneg h0 h0)]
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by linarith) h2

lemma exp_le_one_add {z : ℝ} (h0 : 0 ≤ z) : Real.exp (z - z ^ 2 / 2) ≤ 1 + z := by
  have h := Real.quadratic_le_exp_of_nonneg h0
  have h1 : Real.exp (z - z ^ 2 / 2) = Real.exp z / Real.exp (z ^ 2 / 2) := Real.exp_sub _ _
  have h2 := Real.add_one_le_exp (z ^ 2 / 2)
  have h3 : Real.log (1 + z) ≥ z - z ^ 2 / 2 := by
    have h4 := Real.le_log_one_add_of_nonneg h0
    refine le_trans ?_ h4
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg h0 (mul_nonneg h0 h0)]
  calc Real.exp (z - z ^ 2 / 2) ≤ Real.exp (Real.log (1 + z)) := Real.exp_le_exp.2 h3
    _ = 1 + z := Real.exp_log (by linarith)

noncomputable abbrev gT (T : ℕ) : Measure (Fin T → ℝ) := Measure.pi (fun _ : Fin T => γ1)

lemma lintegral_exp_sumsq (c : ℝ) (hc : 0 < 1 - 2 * c) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (c * ∑ t, g t ^ 2)) ∂gT T
      = ENNReal.ofReal ((Real.sqrt (1 - 2 * c))⁻¹ ^ T) := by
  have e : ∀ g : Fin T → ℝ, ENNReal.ofReal (Real.exp (c * ∑ t, g t ^ 2))
      = ∏ t, ENNReal.ofReal (Real.exp (c * g t ^ 2)) := by
    intro g
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum,
      Finset.mul_sum]
  simp only [e]
  rw [lintegral_pi_prod (fun _ : Fin T => γ1)
    (fun _ x => ENNReal.ofReal (Real.exp (c * x ^ 2))) (fun _ => by fun_prop)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, lintegral_exp_sq_gauss c hc,
    ENNReal.ofReal_pow (by positivity)]

lemma sumsq_tail (c B a : ℝ) (hc : 0 < 1 - 2 * c) (hB : Real.exp (-(2 * B)) ≤ 1 - 2 * c) :
    (gT T).real {g | a ≤ c * ∑ t, g t ^ 2} ≤ Real.exp (T * B - a) := by
  refine exp_markov _ _ (by fun_prop) _ _ ?_
  rw [lintegral_exp_sumsq c hc, Real.exp_nat_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  exact pow_le_pow_left₀ (by positivity) (sqrt_inv_le_exp _ _ hc hB) _

lemma sumsq_upper (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (gT T).real {g | (1 + u) * T ≤ ∑ t, g t ^ 2} ≤ Real.exp (-(u ^ 2 * T / 8)) := by
  have hc : 0 < 1 - 2 * (u / 4) := by linarith
  have hB : Real.exp (-(2 * (u / 4 + u ^ 2 / 8))) ≤ 1 - 2 * (u / 4) := by
    have := exp_le_one_sub (z := u / 2) (by linarith) (by linarith)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
    congr 1; ring
  have h := sumsq_tail (T := T) (u / 4) (u / 4 + u ^ 2 / 8) (u / 4 * ((1 + u) * T)) hc hB
  refine le_trans (measureReal_mono ?_) (h.trans (Real.exp_le_exp.2 (le_of_eq (by ring))))
  intro g hg
  have hg' : (1 + u) * T ≤ ∑ t, g t ^ 2 := hg
  have h4 : 0 ≤ u / 4 := by linarith
  exact (show u / 4 * ((1 + u) * T) ≤ u / 4 * ∑ t, g t ^ 2 from mul_le_mul_of_nonneg_left hg' h4)

lemma sumsq_lower (u : ℝ) (h0 : 0 ≤ u) :
    (gT T).real {g | ∑ t, g t ^ 2 ≤ (1 - u) * T} ≤ Real.exp (-(u ^ 2 * T / 8)) := by
  have hc : 0 < 1 - 2 * (-(u / 4)) := by linarith
  have hB : Real.exp (-(2 * (-(u / 4) + u ^ 2 / 16))) ≤ 1 - 2 * (-(u / 4)) := by
    have := exp_le_one_add (z := u / 2) (by linarith)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
    congr 1; ring
  have h := sumsq_tail (T := T) (-(u / 4)) (-(u / 4) + u ^ 2 / 16) (-(u / 4) * ((1 - u) * T)) hc hB
  refine le_trans (measureReal_mono ?_) (h.trans (Real.exp_le_exp.2 ?_))
  · intro g hg
    have hg' : ∑ t, g t ^ 2 ≤ (1 - u) * T := hg
    have h4 : -(u / 4) ≤ 0 := by linarith
    exact (show -(u / 4) * ((1 - u) * T) ≤ -(u / 4) * ∑ t, g t ^ 2 from
      mul_le_mul_of_nonpos_left hg' h4)
  · have : (0:ℝ) ≤ u ^ 2 * T := by positivity
    nlinarith

lemma chisq (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) (hT : 0 < T) :
    (gT T).real {g | u < |(T:ℝ)⁻¹ * (∑ t, g t ^ 2) - 1|} ≤ 2 * Real.exp (-(u ^ 2 * T / 8)) := by
  have hTr : (0:ℝ) < T := by exact_mod_cast hT
  have hsub : {g : Fin T → ℝ | u < |(T:ℝ)⁻¹ * (∑ t, g t ^ 2) - 1|}
      ⊆ {g | (1 + u) * T ≤ ∑ t, g t ^ 2} ∪ {g | ∑ t, g t ^ 2 ≤ (1 - u) * T} := by
    intro g hg
    simp only [Set.mem_setOf_eq, Set.mem_union] at hg ⊢
    rcases lt_abs.1 hg with h | h
    · left
      have : 1 + u < (T:ℝ)⁻¹ * ∑ t, g t ^ 2 := by linarith
      rw [inv_mul_eq_div, lt_div_iff₀ hTr] at this
      exact this.le
    · right
      have : (T:ℝ)⁻¹ * ∑ t, g t ^ 2 < 1 - u := by linarith
      rw [inv_mul_eq_div, div_lt_iff₀ hTr] at this
      exact this.le
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have a := sumsq_upper (T := T) u h0 h1
  have b := sumsq_lower (T := T) u h0
  linarith

/-! ### The samples -/

noncomputable abbrev smp (n m T : ℕ) (σ : ℝ) :
    Measure ((Fin T → Fin n → Fin m → ℝ) × (Fin T → ℝ)) :=
  (Measure.pi (fun _ : Fin T => gm n m)).prod (Measure.pi (fun _ : Fin T => nl σ))

def Gm (a : Fin T → Fin n → Fin m → ℝ) : Fin T → Matrix (Fin n) (Fin m) ℝ := fun t => Matrix.of (a t)

/-- Chi-square concentration for the squared measurements against a fixed matrix. -/
lemma chisq_ip (W : Matrix (Fin n) (Fin m) ℝ) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) (hT : 0 < T) :
    (Measure.pi (fun _ : Fin T => gm n m)).real
      {a | u * ip W W < |(T:ℝ)⁻¹ * (∑ t, ip (Gm a t) W ^ 2) - ip W W|}
      ≤ 2 * Real.exp (-(u ^ 2 * T / 8)) := by
  set s := ip W W with hs
  have hs0 : 0 ≤ s := ip_self_nonneg W
  have mp1 : MeasurePreserving (fun a : Fin T → Fin n → Fin m → ℝ => fun t => ip (Gm a t) W)
      (Measure.pi (fun _ : Fin T => gm n m)) (Measure.pi (fun _ : Fin T => gaussianReal 0 s.toNNReal)) :=
    measurePreserving_pi _ _ (fun _ => ⟨measurable_ipOf W, map_ip W⟩)
  have hmap : gaussianReal 0 s.toNNReal = γ1.map (fun x => Real.sqrt s * x) := by
    rw [γ1, gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt hs0, Real.coe_toNNReal _ hs0]
  have mp2 : MeasurePreserving (fun g : Fin T → ℝ => fun t => Real.sqrt s * g t) (gT T)
      (Measure.pi (fun _ : Fin T => gaussianReal 0 s.toNNReal)) :=
    measurePreserving_pi _ _ (fun _ => ⟨by fun_prop, hmap.symm⟩)
  set B : Set (Fin T → ℝ) := {x | u * s < |(T:ℝ)⁻¹ * (∑ t, x t ^ 2) - s|} with hB
  have hBm : MeasurableSet B := measurableSet_lt measurable_const (by fun_prop)
  have e1 : (Measure.pi (fun _ : Fin T => gm n m)).real
      {a | u * s < |(T:ℝ)⁻¹ * (∑ t, ip (Gm a t) W ^ 2) - s|}
      = (Measure.pi (fun _ : Fin T => gaussianReal 0 s.toNNReal)).real B :=
    mp1.measureReal_preimage hBm.nullMeasurableSet
  rw [e1, ← mp2.measureReal_preimage hBm.nullMeasurableSet]
  refine le_trans (measureReal_mono ?_) (chisq u h0 h1 hT)
  intro g hg
  simp only [hB, Set.preimage_setOf_eq, Set.mem_setOf_eq, mul_pow, Real.sq_sqrt hs0,
    ← Finset.mul_sum] at hg ⊢
  rw [mul_left_comm, show s * ((T:ℝ)⁻¹ * ∑ t, g t ^ 2) - s = s * ((T:ℝ)⁻¹ * (∑ t, g t ^ 2) - 1) by ring,
    abs_mul, abs_of_nonneg hs0, mul_comm u] at hg
  exact lt_of_mul_lt_mul_left hg hs0

lemma qf_bad (u u' : Fin n → ℝ) (v v' : Fin m → ℝ) (hu : nsq u = 1) (hu' : nsq u' = 1)
    (hv : nsq v = 1) (hv' : nsq v' = 1) (hT : 0 < T) :
    (Measure.pi (fun _ : Fin T => gm n m)).real {a | 1 / 32 < |Qf (Gm a) u u' v v'|}
      ≤ 4 * Real.exp (-((T:ℝ) / 8192)) := by
  set Wp := op1 u v + op1 u' v' with hWp
  set Wm := op1 u v - op1 u' v' with hWm
  set ρ := dt u u' * dt v v' with hρ
  have h11 : ip (op1 u v) (op1 u v) = 1 := by
    rw [ip_op1_op1, dt_self, dt_self, hu, hv, mul_one]
  have h22 : ip (op1 u' v') (op1 u' v') = 1 := by
    rw [ip_op1_op1, dt_self, dt_self, hu', hv', mul_one]
  have h12 : ip (op1 u v) (op1 u' v') = ρ := ip_op1_op1 _ _ _ _
  have sp : ip Wp Wp = 2 + 2 * ρ := by
    rw [hWp, ip_add_left, ip_comm (op1 u v), ip_comm (op1 u' v'), ip_add_left, ip_add_left,
      ip_comm (op1 u' v') (op1 u v), h11, h22, h12]; ring
  have sm : ip Wm Wm = 2 - 2 * ρ := by
    rw [hWm, ip_sub_left, ip_comm (op1 u v), ip_comm (op1 u' v'), ip_sub_left, ip_sub_left,
      ip_comm (op1 u' v') (op1 u v), h11, h22, h12]; ring
  have hsub : {a : Fin T → Fin n → Fin m → ℝ | 1 / 32 < |Qf (Gm a) u u' v v'|}
      ⊆ {a | 1 / 32 * ip Wp Wp < |(T:ℝ)⁻¹ * (∑ t, ip (Gm a t) Wp ^ 2) - ip Wp Wp|}
        ∪ {a | 1 / 32 * ip Wm Wm < |(T:ℝ)⁻¹ * (∑ t, ip (Gm a t) Wm ^ 2) - ip Wm Wm|} := by
    intro a ha
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at hc ha
    obtain ⟨c1, c2⟩ := hc
    have key : Qf (Gm a) u u' v v'
        = (((T:ℝ)⁻¹ * (∑ t, ip (Gm a t) Wp ^ 2) - ip Wp Wp)
          - ((T:ℝ)⁻¹ * (∑ t, ip (Gm a t) Wm ^ 2) - ip Wm Wm)) / 4 := by
      have e : ∑ t, ip (op1 u v) (Gm a t) * ip (op1 u' v') (Gm a t)
          = ((∑ t, ip (Gm a t) Wp ^ 2) - (∑ t, ip (Gm a t) Wm ^ 2)) / 4 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [ip_comm _ Wp, ip_comm _ Wm, hWp, hWm, ip_add_left, ip_sub_left]; ring
      rw [Qf, e, sp, sm, ← hρ]; ring
    rw [key] at ha
    have := abs_sub ((T:ℝ)⁻¹ * (∑ t, ip (Gm a t) Wp ^ 2) - ip Wp Wp)
      ((T:ℝ)⁻¹ * (∑ t, ip (Gm a t) Wm ^ 2) - ip Wm Wm)
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4), lt_div_iff₀ (by norm_num)] at ha
    rw [sp] at c1 this ha
    rw [sm] at c2 this ha
    linarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have a := chisq_ip (T := T) Wp (1/32) (by norm_num) (by norm_num) hT
  have b := chisq_ip (T := T) Wm (1/32) (by norm_num) (by norm_num) hT
  have e : Real.exp (-((1/32:ℝ) ^ 2 * T / 8)) = Real.exp (-((T:ℝ) / 8192)) := by
    congr 1; ring
  rw [e] at a b
  linarith

/-! ### The noise term -/

lemma lintegral_exp_prod_noise (σ lam : ℝ) (h : 0 < 1 - lam ^ 2 * σ ^ 2) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (lam * (p.2 * p.1))) ∂(γ1.prod (nl σ))
      = ENNReal.ofReal (Real.sqrt (1 - lam ^ 2 * σ ^ 2))⁻¹ := by
  rw [lintegral_prod_symm _ (by fun_prop)]
  have inner : ∀ e : ℝ, ∫⁻ x, ENNReal.ofReal (Real.exp (lam * (e * x))) ∂γ1
      = ENNReal.ofReal (Real.exp (lam ^ 2 / 2 * e ^ 2)) := by
    intro e
    have hi : Integrable (fun x => Real.exp ((lam * e) * x)) γ1 := integrable_exp_mul_gaussianReal _
    simp only [← mul_assoc]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.exp_nonneg _)]
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (lam * e)
    simp only [mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] at this
    rw [this]
    congr 2; ring
  simp only [inner]
  have hmap : nl σ = γ1.map (fun x => σ * x) := (nl_map σ).symm
  rw [hmap, lintegral_map (by fun_prop) (by fun_prop)]
  have e : ∀ x : ℝ, lam ^ 2 / 2 * (σ * x) ^ 2 = (lam ^ 2 * σ ^ 2 / 2) * x ^ 2 := fun x => by ring
  simp only [e]
  rw [lintegral_exp_sq_gauss _ (by linarith)]
  congr 3; ring

lemma noise_tail (σ r lam : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hlam : lam ^ 2 * σ ^ 2 = r ^ 2 / 16)
    (a : ℝ) :
    (Measure.pi (fun _ : Fin T => γ1.prod (nl σ))).real
        {p | a ≤ lam * ∑ t, (p t).2 * (p t).1} ≤ Real.exp (T * (r ^ 2 / 16) - a) := by
  refine exp_markov _ _ (by fun_prop) _ _ ?_
  have e : ∀ p : Fin T → ℝ × ℝ, ENNReal.ofReal (Real.exp (lam * ∑ t, (p t).2 * (p t).1))
      = ∏ t, ENNReal.ofReal (Real.exp (lam * ((p t).2 * (p t).1))) := by
    intro p
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum,
      Finset.mul_sum]
  simp only [e]
  have hz : r ^ 2 / 16 ≤ 1 / 16 := by
    have := pow_le_one₀ (n := 2) hr0 hr1
    linarith
  have h1 : 0 < 1 - lam ^ 2 * σ ^ 2 := by rw [hlam]; linarith
  rw [lintegral_pi_prod (fun _ : Fin T => γ1.prod (nl σ))
    (fun _ p => ENNReal.ofReal (Real.exp (lam * (p.2 * p.1)))) (fun _ => by fun_prop),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, lintegral_exp_prod_noise σ lam h1,
    ← ENNReal.ofReal_pow (by positivity), Real.exp_nat_mul]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ _)
  refine sqrt_inv_le_exp _ _ h1 ?_
  rw [hlam]
  have h2 := exp_le_one_sub (z := r ^ 2 / 16) (by positivity) (by linarith)
  refine le_trans (Real.exp_le_exp.2 ?_) h2
  have h3 : (r ^ 2 / 16) ^ 2 ≤ r ^ 2 / 16 * 1 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

lemma bf_bad (σ ν : ℝ) (hσ : 0 < σ) (hν : 0 ≤ ν) (W : Matrix (Fin n) (Fin m) ℝ) (hW : ip W W = 1)
    (hT : 0 < T) :
    (smp n m T σ).real {ω | ν < |(T:ℝ)⁻¹ * ∑ t, ω.2 t * ip (Gm ω.1 t) W|}
      ≤ 2 * Real.exp (-((T:ℝ) * (min (ν / σ) 1) ^ 2 / 16)) := by
  set r := min (ν / σ) 1 with hr
  have hr0 : 0 ≤ r := le_min (by positivity) zero_le_one
  have hr1 : r ≤ 1 := min_le_right _ _
  have hTr : (0:ℝ) < T := by exact_mod_cast hT
  have mp1 : MeasurePreserving
      (Prod.map (fun a : Fin T → Fin n → Fin m → ℝ => fun t => ip (Gm a t) W) (id : (Fin T → ℝ) → _))
      (smp n m T σ) ((gT T).prod (Measure.pi (fun _ : Fin T => nl σ))) := by
    refine MeasurePreserving.prod ?_ (MeasurePreserving.id _)
    refine measurePreserving_pi _ _ (fun _ => ⟨measurable_ipOf W, ?_⟩)
    refine (map_ip W).trans ?_
    rw [hW, Real.toNNReal_one]
  have mp2 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin T) (fun _ => γ1)
    (fun _ => nl σ))
  have mp3 := (mp2.symm _).comp mp1
  have key : ∀ s : ℝ, s = 1 ∨ s = -1 → (smp n m T σ).real
      {ω | ν * T ≤ s * ∑ t, ω.2 t * ip (Gm ω.1 t) W} ≤ Real.exp (-((T:ℝ) * r ^ 2 / 16)) := by
    intro s hs
    set lam := s * r / (4 * σ) with hlam
    have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    have hlam2 : lam ^ 2 * σ ^ 2 = r ^ 2 / 16 := by
      rw [hlam, div_pow, mul_pow, hs2]; field_simp; ring
    have h := noise_tail (T := T) σ r lam hr0 hr1 hlam2 (r / (4 * σ) * (ν * T))
    have hm : MeasurableSet {p : Fin T → ℝ × ℝ | r / (4 * σ) * (ν * T)
        ≤ lam * ∑ t, (p t).2 * (p t).1} := measurableSet_le measurable_const (by fun_prop)
    rw [← mp3.measureReal_preimage hm.nullMeasurableSet] at h
    refine le_trans (measureReal_mono ?_) (h.trans (Real.exp_le_exp.2 ?_))
    · intro ω hω
      have hω' : ν * T ≤ s * ∑ t, ω.2 t * ip (Gm ω.1 t) W := hω
      change r / (4 * σ) * (ν * T) ≤ lam * ∑ t, ω.2 t * ip (Gm ω.1 t) W
      have := mul_le_mul_of_nonneg_left hω' (show 0 ≤ r / (4 * σ) by positivity)
      refine this.trans (le_of_eq ?_)
      rw [hlam]; ring
    · have h1 : r ≤ ν / σ := min_le_left _ _
      have h2 : r ^ 2 / 4 ≤ r / (4 * σ) * ν := by
        have e : r / (4 * σ) * ν = r * (ν / σ) / 4 := by field_simp
        rw [e, sq]
        have := mul_le_mul_of_nonneg_left h1 hr0
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 hTr.le
      have h4 : (0:ℝ) ≤ r ^ 2 * T := by positivity
      have e : r / (4 * σ) * (ν * T) = r / (4 * σ) * ν * T := by ring
      rw [e]
      linarith
  have hsub : {ω : (Fin T → Fin n → Fin m → ℝ) × (Fin T → ℝ) |
        ν < |(T:ℝ)⁻¹ * ∑ t, ω.2 t * ip (Gm ω.1 t) W|}
      ⊆ {ω | ν * T ≤ 1 * ∑ t, ω.2 t * ip (Gm ω.1 t) W}
        ∪ {ω | ν * T ≤ (-1) * ∑ t, ω.2 t * ip (Gm ω.1 t) W} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Set.mem_union, one_mul, neg_one_mul] at hω ⊢
    rw [abs_mul, abs_of_pos (inv_pos.2 hTr), inv_mul_eq_div, lt_div_iff₀ hTr] at hω
    rcases lt_abs.1 hω with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have a := key 1 (Or.inl rfl)
  have b := key (-1) (Or.inr rfl)
  linarith

lemma noise_energy (σ : ℝ) :
    (Measure.pi (fun _ : Fin T => nl σ)).real {e | 2 * σ ^ 2 * T < ∑ t, e t ^ 2}
      ≤ Real.exp (-((T:ℝ) / 32)) := by
  have hmap : nl σ = γ1.map (fun x => σ * x) := (nl_map σ).symm
  have mp : MeasurePreserving (fun g : Fin T → ℝ => fun t => σ * g t) (gT T)
      (Measure.pi (fun _ : Fin T => nl σ)) :=
    measurePreserving_pi _ _ (fun _ => ⟨by fun_prop, hmap.symm⟩)
  have hm : MeasurableSet {e : Fin T → ℝ | 2 * σ ^ 2 * T < ∑ t, e t ^ 2} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [← mp.measureReal_preimage hm.nullMeasurableSet]
  have h := sumsq_upper (T := T) (1/2) (by norm_num) (by norm_num)
  have e : Real.exp (-((1/2:ℝ) ^ 2 * T / 8)) = Real.exp (-((T:ℝ) / 32)) := by congr 1; ring
  rw [e] at h
  refine le_trans (measureReal_mono ?_) h
  intro g hg
  simp only [Set.preimage_setOf_eq, Set.mem_setOf_eq, mul_pow, ← Finset.mul_sum] at hg ⊢
  have h1 : σ ^ 2 * (2 * T) < σ ^ 2 * ∑ t, g t ^ 2 := by linarith
  have h2 := lt_of_mul_lt_mul_left h1 (sq_nonneg σ)
  have : (0:ℝ) ≤ T := Nat.cast_nonneg _
  linarith

lemma seventeen_pow_le (k : ℕ) : (17:ℝ) ^ k ≤ Real.exp (3 * k) := by
  have h : (17:ℝ) ≤ Real.exp 3 := by
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    have := pow_le_pow_left₀ (by norm_num) (show (2.7:ℝ) ≤ Real.exp 1 by
      refine le_trans ?_ h1.le; norm_num) 3
    refine le_trans ?_ this
    norm_num
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) h k

/-- Failure probability of the good event. -/
theorem good_event (hn : 0 < n) (hm : 0 < m) (σ δ : ℝ) (hσ : 0 ≤ σ) (hδ : 0 < δ)
    (hT1 : 500000 * (max n m : ℝ) ≤ T) (hT2 : 500000 * (max n m : ℝ) * (σ ^ 2 / δ ^ 2) ≤ T) :
    ∃ bad : Set ((Fin T → Fin n → Fin m → ℝ) × (Fin T → ℝ)),
      (smp n m T σ).real bad ≤ 7 * Real.exp (-(max n m : ℝ)) ∧
      ∀ ω, ω ∉ bad → Rip (Gm ω.1) ∧ NoiseBound (Gm ω.1) ω.2 (δ / 32) ∧
        ∑ t, ω.2 t ^ 2 ≤ 2 * σ ^ 2 * T := by
  set N : ℝ := (max n m : ℝ) with hN
  have hnN : (n:ℝ) ≤ N := le_max_left _ _
  have hmN : (m:ℝ) ≤ N := le_max_right _ _
  have hN1 : (1:ℝ) ≤ N := le_trans (by exact_mod_cast hn) hnN
  have hTr : (0:ℝ) < T := lt_of_lt_of_le (by linarith) hT1
  have hT : 0 < T := by exact_mod_cast hTr
  obtain ⟨S, hSc, hS1, hS⟩ := net hn
  obtain ⟨R, hRc, hR1, hR⟩ := net hm
  have cardS : (S.card : ℝ) ≤ Real.exp (3 * N) := by
    have : (S.card : ℝ) ≤ 17 ^ n := by exact_mod_cast hSc
    exact this.trans ((seventeen_pow_le n).trans (Real.exp_le_exp.2 (by linarith)))
  have cardR : (R.card : ℝ) ≤ Real.exp (3 * N) := by
    have : (R.card : ℝ) ≤ 17 ^ m := by exact_mod_cast hRc
    exact this.trans ((seventeen_pow_le m).trans (Real.exp_le_exp.2 (by linarith)))
  -- the three bad events
  let B1 : Set ((Fin T → Fin n → Fin m → ℝ) × (Fin T → ℝ)) :=
    ⋃ p ∈ (S ×ˢ S) ×ˢ (R ×ˢ R), {ω | 1 / 32 < |Qf (Gm ω.1) p.1.1 p.1.2 p.2.1 p.2.2|}
  let B2 : Set ((Fin T → Fin n → Fin m → ℝ) × (Fin T → ℝ)) :=
    ⋃ p ∈ S ×ˢ R, {ω | 0 < σ ∧ δ / 64 < |Bf (Gm ω.1) ω.2 p.1 p.2|}
  let B3 : Set ((Fin T → Fin n → Fin m → ℝ) × (Fin T → ℝ)) :=
    {ω | 2 * σ ^ 2 * T < ∑ t, ω.2 t ^ 2}
  have h1 : (smp n m T σ).real B1 ≤ 4 * Real.exp (-N) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have each : ∀ p ∈ (S ×ˢ S) ×ˢ (R ×ˢ R),
        (smp n m T σ).real {ω | 1 / 32 < |Qf (Gm ω.1) p.1.1 p.1.2 p.2.1 p.2.2|}
          ≤ 4 * Real.exp (-(13 * N)) := by
      intro p hp
      simp only [Finset.mem_product] at hp
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := hp
      have e : {ω : (Fin T → Fin n → Fin m → ℝ) × (Fin T → ℝ) |
            1 / 32 < |Qf (Gm ω.1) p.1.1 p.1.2 p.2.1 p.2.2|}
          = {a | 1 / 32 < |Qf (Gm a) p.1.1 p.1.2 p.2.1 p.2.2|} ×ˢ Set.univ := by
        ext ω; simp
      rw [e, smp, measureReal_prod_prod, probReal_univ, mul_one]
      refine (qf_bad _ _ _ _ (hS1 _ a) (hS1 _ b) (hR1 _ c) (hR1 _ d) hT).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
      linarith
    refine (Finset.sum_le_sum each).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (((S ×ˢ S) ×ˢ (R ×ˢ R)).card : ℝ) ≤ Real.exp (12 * N) := by
      rw [Finset.card_product, Finset.card_product, Finset.card_product]
      push_cast
      have e : Real.exp (12 * N)
          = (Real.exp (3 * N) * Real.exp (3 * N)) * (Real.exp (3 * N) * Real.exp (3 * N)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [e]
      gcongr
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    exact le_of_eq (by congr 2; ring)
  have h2 : (smp n m T σ).real B2 ≤ 2 * Real.exp (-N) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have each : ∀ p ∈ S ×ˢ R,
        (smp n m T σ).real {ω | 0 < σ ∧ δ / 64 < |Bf (Gm ω.1) ω.2 p.1 p.2|}
          ≤ 2 * Real.exp (-(7 * N)) := by
      intro p hp
      simp only [Finset.mem_product] at hp
      obtain ⟨a, b⟩ := hp
      rcases eq_or_lt_of_le hσ with h0 | h0
      · have : {ω : (Fin T → Fin n → Fin m → ℝ) × (Fin T → ℝ) |
            0 < σ ∧ δ / 64 < |Bf (Gm ω.1) ω.2 p.1 p.2|} = ∅ := by
          ext ω; simp [← h0]
        rw [this, measureReal_empty]; positivity
      have hW : ip (op1 p.1 p.2) (op1 p.1 p.2) = 1 := by
        rw [ip_op1_op1, dt_self, dt_self, hS1 _ a, hR1 _ b, mul_one]
      have e : ∀ ω : (Fin T → Fin n → Fin m → ℝ) × (Fin T → ℝ), Bf (Gm ω.1) ω.2 p.1 p.2
          = (T:ℝ)⁻¹ * ∑ t, ω.2 t * ip (Gm ω.1 t) (op1 p.1 p.2) := by
        intro ω
        unfold Bf
        simp only [ip_comm (op1 p.1 p.2)]
      refine (measureReal_mono (s₂ := {ω | δ / 64 < |(T:ℝ)⁻¹ * ∑ t, ω.2 t * ip (Gm ω.1 t)
        (op1 p.1 p.2)|}) (fun ω hω => ?_)).trans ?_
      · have := hω.2
        rwa [e] at this
      refine (bf_bad σ (δ / 64) h0 (by positivity) _ hW hT).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
      have key : 112 * N ≤ T * (min (δ / 64 / σ) 1) ^ 2 := by
        rcases min_choice (δ / 64 / σ) 1 with h | h
        · rw [h]
          have h3 := mul_le_mul_of_nonneg_right hT2 (sq_nonneg (δ / 64 / σ))
          have e1 : 500000 * N * (σ ^ 2 / δ ^ 2) * (δ / 64 / σ) ^ 2 = 500000 / 4096 * N := by
            field_simp
            ring
          rw [e1] at h3
          linarith
        · rw [h, one_pow, mul_one]; linarith
      linarith
    refine (Finset.sum_le_sum each).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((S ×ˢ R).card : ℝ) ≤ Real.exp (6 * N) := by
      rw [Finset.card_product]
      push_cast
      have e : Real.exp (6 * N) = Real.exp (3 * N) * Real.exp (3 * N) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e]; gcongr
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    exact le_of_eq (by congr 2; ring)
  have h3 : (smp n m T σ).real B3 ≤ Real.exp (-N) := by
    have e : B3 = Set.univ ×ˢ {e : Fin T → ℝ | 2 * σ ^ 2 * T < ∑ t, e t ^ 2} := by
      ext ω; simp [B3]
    rw [e, smp, measureReal_prod_prod, probReal_univ, one_mul]
    refine (noise_energy σ).trans (Real.exp_le_exp.2 ?_)
    linarith
  refine ⟨B1 ∪ B2 ∪ B3, ?_, ?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    have := measureReal_union_le (μ := smp n m T σ) B1 B2
    linarith
  · intro ω hω
    simp only [Set.mem_union, not_or] at hω
    obtain ⟨⟨n1, n2⟩, n3⟩ := hω
    have e3 : ∑ t, ω.2 t ^ 2 ≤ 2 * σ ^ 2 * T := not_lt.1 n3
    refine ⟨?_, ?_, e3⟩
    · refine rip_of_net hn hm _ S R hS1 hR1 hS hR fun a ha a' ha' b hb b' hb' => ?_
      refine not_lt.1 fun hc => n1 ?_
      refine Set.mem_biUnion (x := ((a, a'), (b, b'))) ?_ hc
      exact Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨ha, ha'⟩, Finset.mem_product.2 ⟨hb, hb'⟩⟩
    · have hnet : ∀ a ∈ S, ∀ b ∈ R, |Bf (Gm ω.1) ω.2 a b| ≤ δ / 64 := by
        intro a ha b hb
        rcases eq_or_lt_of_le hσ with h0 | h0
        · have : ∀ t, ω.2 t = 0 := by
            intro t
            rw [← h0] at e3
            norm_num at e3
            have h5 : ω.2 t ^ 2 ≤ 0 :=
              (Finset.single_le_sum (f := fun t => ω.2 t ^ 2) (fun _ _ => sq_nonneg _)
                (Finset.mem_univ t)).trans e3
            exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _))
          have : Bf (Gm ω.1) ω.2 a b = 0 := by simp [Bf, this]
          rw [this, abs_zero]; positivity
        · refine not_lt.1 fun hc => n2 ?_
          refine Set.mem_biUnion (x := (a, b)) ?_ ⟨h0, hc⟩
          exact Finset.mem_product.2 ⟨ha, hb⟩
      have := noise_of_net hn hm (Gm ω.1) ω.2 S R hS1 hS hR (δ / 64) (by positivity) hnet
      have e : 2 * (δ / 64) = δ / 32 := by ring
      rwa [e] at this

end MatrixSenseRank.Testing.Supplement.Dev.Rec
end

section
/-! Two memory kernels: a strided matrix product and a strided `A + α B`. -/

set_option autoImplicit false
open scoped BigOperators

namespace MatrixSenseRank.Testing.Supplement.Dev.Rec

def mmInner (sak sbk : ℕ) : Stmt :=
  .op (.load 1 46) ;; .op (.load 2 48) ;; .op (.mul 3 1 2) ;; .op (.add 0 0 3) ;;
  .op (.padd 46 46 sak) ;; .op (.padd 48 48 sbk)

def mmMid (dK sak sbk sbj scj : ℕ) : Stmt :=
  .op (.const 0 0) ;; .op (.pcopy 46 45) ;; .op (.pcopy 48 47) ;; .op (.pset 44 0) ;;
  .loop 44 dK (mmInner sak sbk) ;; .op (.store 50 0) ;; .op (.padd 47 47 sbj) ;;
  .op (.padd 50 50 scj)

def mmOut (dJ dK sai sak b0 sbk sbj sci scj : ℕ) : Stmt :=
  .op (.pset 43 0) ;; .op (.pcopy 47 b0) ;; .op (.pcopy 50 49) ;;
  .loop 43 dJ (mmMid dK sak sbk sbj scj) ;; .op (.padd 45 45 sai) ;; .op (.padd 49 49 sci)

/-- `C[i,j] := ∑ k < K, A[i,k] * B[k,j]`, all arguments being pointer registers. -/
def mm (dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj : ℕ) : Stmt :=
  .op (.pcopy 45 a0) ;; .op (.pcopy 49 c0) ;; .op (.pset 42 0) ;;
  .loop 42 dI (mmOut dJ dK sai sak b0 sbk sbj sci scj)

def linBody (α sa sb sc : ℕ) : Stmt :=
  .op (.load 1 46) ;; .op (.load 2 48) ;; .op (.mul 3 α 2) ;; .op (.add 0 1 3) ;;
  .op (.store 50 0) ;; .op (.padd 46 46 sa) ;; .op (.padd 48 48 sb) ;; .op (.padd 50 50 sc)

/-- `C[i] := A[i] + r[α] * B[i]`. -/
def lin (dI a0 sa b0 sb c0 sc α : ℕ) : Stmt :=
  .op (.pcopy 46 a0) ;; .op (.pcopy 48 b0) ;; .op (.pcopy 50 c0) ;; .op (.pset 42 0) ;;
  .loop 42 dI (linBody α sa sb sc)

lemma regne (q x : ℕ) (hq : q < 42) (hx : 42 ≤ x) : (x == q) = false := by
  simp only [beq_eq_false_iff_ne]; omega

lemma mm_wf (dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj : ℕ) (hI : dI < 42) (hJ : dJ < 42)
    (hK : dK < 42) : (mm dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj).WF := by
  have e1 : ((43:ℕ) == dI) = false ∧ ((44:ℕ) == dI) = false ∧ ((45:ℕ) == dI) = false
      ∧ ((46:ℕ) == dI) = false ∧ ((47:ℕ) == dI) = false ∧ ((48:ℕ) == dI) = false
      ∧ ((49:ℕ) == dI) = false ∧ ((50:ℕ) == dI) = false :=
    ⟨regne _ _ hI (by norm_num), regne _ _ hI (by norm_num), regne _ _ hI (by norm_num),
      regne _ _ hI (by norm_num), regne _ _ hI (by norm_num), regne _ _ hI (by norm_num),
      regne _ _ hI (by norm_num), regne _ _ hI (by norm_num)⟩
  have e2 : ((44:ℕ) == dJ) = false ∧ ((46:ℕ) == dJ) = false ∧ ((47:ℕ) == dJ) = false
      ∧ ((48:ℕ) == dJ) = false ∧ ((50:ℕ) == dJ) = false :=
    ⟨regne _ _ hJ (by norm_num), regne _ _ hJ (by norm_num), regne _ _ hJ (by norm_num),
      regne _ _ hJ (by norm_num), regne _ _ hJ (by norm_num)⟩
  have e3 : ((46:ℕ) == dK) = false ∧ ((48:ℕ) == dK) = false :=
    ⟨regne _ _ hK (by norm_num), regne _ _ hK (by norm_num)⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := e1
  obtain ⟨b1, b2, b3, b4, b5⟩ := e2
  obtain ⟨c1, c2⟩ := e3
  have inner : (mmInner sak sbk).writesP 44 = false ∧ (mmInner sak sbk).writesP dK = false :=
    ⟨rfl, by simp only [mmInner, Stmt.writesP, Op.writesP, c1, c2, Bool.or_self]⟩
  have mid : (mmMid dK sak sbk sbj scj).writesP 43 = false
      ∧ (mmMid dK sak sbk sbj scj).writesP dJ = false := by
    refine ⟨rfl, ?_⟩
    simp only [mmMid, mmInner, Stmt.writesP, Op.writesP, b1, b2, b3, b4, b5, Bool.or_self]
  have out : (mmOut dJ dK sai sak b0 sbk sbj sci scj).writesP 42 = false
      ∧ (mmOut dJ dK sai sak b0 sbk sbj sci scj).writesP dI = false := by
    refine ⟨rfl, ?_⟩
    simp only [mmOut, mmMid, mmInner, Stmt.writesP, Op.writesP, a1, a2, a3, a4, a5, a6, a7, a8,
      Bool.or_self]
  have wi : (mmInner sak sbk).WF := by
    simp only [mmInner, Stmt.WF, and_self]
  have wm : (mmMid dK sak sbk sbj scj).WF :=
    ⟨trivial, trivial, trivial, trivial, ⟨by omega, inner.1, inner.2, wi⟩, trivial, trivial,
      trivial⟩
  have wo : (mmOut dJ dK sai sak b0 sbk sbj sci scj).WF :=
    ⟨trivial, trivial, trivial, ⟨by omega, mid.1, mid.2, wm⟩, trivial, trivial⟩
  exact ⟨trivial, trivial, trivial, by omega, out.1, out.2, wo⟩

lemma lin_wf (dI a0 sa b0 sb c0 sc α : ℕ) (hI : dI < 42) : (lin dI a0 sa b0 sb c0 sc α).WF := by
  have a1 : ((46:ℕ) == dI) = false := regne _ _ hI (by norm_num)
  have a2 : ((48:ℕ) == dI) = false := regne _ _ hI (by norm_num)
  have a3 : ((50:ℕ) == dI) = false := regne _ _ hI (by norm_num)
  have b : (linBody α sa sb sc).writesP 42 = false ∧ (linBody α sa sb sc).writesP dI = false :=
    ⟨rfl, by simp only [linBody, Stmt.writesP, Op.writesP, a1, a2, a3, Bool.or_self]⟩
  have w : (linBody α sa sb sc).WF := by simp only [linBody, Stmt.WF, and_self]
  exact ⟨trivial, trivial, trivial, trivial, by omega, b.1, b.2, w⟩

/-! ### Costs (independent of memory contents) -/

lemma cost_loop_le {I : ℤ → ℤ} {i n : ℕ} {body : Stmt} {s : St} (J : St → Prop) (c : ℕ)
    (h0 : J s) (hstep : ∀ t, J t → J (incP i (eval I body t)) ∧ cost I body t ≤ c) :
    cost I (.loop i n body) s ≤ (s.p n - s.p i).toNat * (c + 3) + 1 :=
  (Spec.loop (I := I) (i := i) (n := n) (body := body) (s := s) (fun _ t => J t) _ c rfl h0
    (fun _ _ t ht => ⟨(hstep t ht).1, (hstep t ht).2⟩)).2

lemma mm_cost (I : ℤ → ℤ) (dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj : ℕ) (hI : dI < 42)
    (hJ : dJ < 42) (hK : dK < 42) (s : St) (ni nj nk : ℕ) (h1 : (s.p dI).toNat ≤ ni)
    (h2 : (s.p dJ).toNat ≤ nj) (h3 : (s.p dK).toNat ≤ nk) :
    cost I (mm dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj) s
      ≤ ni * (nj * (nk * 9 + 11) + 9) + 4 := by
  have fr : ∀ (st : Stmt) (q : ℕ), st.writesP q = false → ∀ t, (eval I st t).p q = t.p q :=
    fun st q h t => eval_p I st q h t
  have inner : ∀ t : St, t.p dK = s.p dK →
      cost I (.loop 44 dK (mmInner sak sbk)) (Op.exec I (.pset 44 0) t) ≤ nk * 9 + 1 := by
    intro t ht
    refine (cost_loop_le (fun u => u.p dK = s.p dK ∧ 0 ≤ u.p 44) 6 ?_ ?_).trans ?_
    · simp only [Op.exec]
      rw [Function.update_of_ne (by omega), Function.update_self]
      exact ⟨ht, le_rfl⟩
    · intro u hu
      refine ⟨⟨?_, ?_⟩, le_of_eq rfl⟩
      · simp only [incP, mmInner, eval, Op.exec]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hu.1
      · simp only [incP, mmInner, eval, Op.exec]
        rw [Function.update_self, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        have := hu.2
        omega
    · simp only [Op.exec]
      rw [Function.update_of_ne (by omega), Function.update_self, ht]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  have mid : ∀ t : St, t.p dK = s.p dK → cost I (mmMid dK sak sbk sbj scj) t ≤ nk * 9 + 8 := by
    intro t ht
    have := inner (Op.exec I (.pcopy 48 47) (Op.exec I (.pcopy 46 45) (Op.exec I (.const 0 0) t)))
      (by simp only [Op.exec]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact ht)
    simp only [mmMid, cost, eval] at this ⊢
    omega
  have midP : ∀ (t : St) (q : ℕ), q < 42 → (eval I (mmMid dK sak sbk sbj scj) t).p q = t.p q := by
    intro t q hq
    refine fr _ q ?_ t
    have : ∀ x : ℕ, 42 ≤ x → (x == q) = false := fun x hx => by
      simp only [beq_eq_false_iff_ne]; omega
    simp [mmMid, mmInner, Stmt.writesP, Op.writesP, this]
  have out : ∀ t : St, t.p dJ = s.p dJ → t.p dK = s.p dK →
      cost I (mmOut dJ dK sai sak b0 sbk sbj sci scj) t ≤ nj * (nk * 9 + 11) + 6 := by
    intro t ht1 ht2
    set t' := Op.exec I (.pcopy 50 49) (Op.exec I (.pcopy 47 b0) (Op.exec I (.pset 43 0) t))
      with ht'
    have e : ∀ q, q < 42 → t'.p q = t.p q := by
      intro q hq
      simp only [ht', Op.exec]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    have e43 : t'.p 43 = 0 := by
      simp only [ht', Op.exec]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
    have h4 : cost I (.loop 43 dJ (mmMid dK sak sbk sbj scj)) t' ≤ nj * (nk * 9 + 11) + 1 := by
      refine (cost_loop_le (fun u => u.p dJ = s.p dJ ∧ u.p dK = s.p dK ∧ 0 ≤ u.p 43)
        (nk * 9 + 8) ?_ ?_).trans ?_
      · exact ⟨(e dJ hJ).trans ht1, (e dK hK).trans ht2, le_of_eq e43.symm⟩
      · intro u hu
        refine ⟨⟨?_, ?_, ?_⟩, mid u hu.2.1⟩
        · simp only [incP]; rw [Function.update_of_ne (by omega), midP u dJ hJ]; exact hu.1
        · simp only [incP]; rw [Function.update_of_ne (by omega), midP u dK hK]; exact hu.2.1
        · simp only [incP]
          rw [Function.update_self]
          have : (eval I (mmMid dK sak sbk sbj scj) u).p 43 = u.p 43 := by
            refine fr _ 43 ?_ u
            simp [mmMid, mmInner, Stmt.writesP, Op.writesP]
          rw [this]
          have := hu.2.2
          omega
      · rw [e43, e dJ hJ, ht1]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    simp only [mmOut, cost, eval, ← ht'] at h4 ⊢
    omega
  have outP : ∀ (t : St) (q : ℕ), q < 42 →
      (eval I (mmOut dJ dK sai sak b0 sbk sbj sci scj) t).p q = t.p q := by
    intro t q hq
    refine fr _ q ?_ t
    have : ∀ x : ℕ, 42 ≤ x → (x == q) = false := fun x hx => by
      simp only [beq_eq_false_iff_ne]; omega
    simp [mmOut, mmMid, mmInner, Stmt.writesP, Op.writesP, this]
  set t' := Op.exec I (.pset 42 0) (Op.exec I (.pcopy 49 c0) (Op.exec I (.pcopy 45 a0) s)) with ht'
  have e : ∀ q, q < 42 → t'.p q = s.p q := by
    intro q hq
    simp only [ht', Op.exec]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have e42 : t'.p 42 = 0 := by simp only [ht', Op.exec, Function.update_self]
  have h4 : cost I (.loop 42 dI (mmOut dJ dK sai sak b0 sbk sbj sci scj)) t'
      ≤ ni * (nj * (nk * 9 + 11) + 9) + 1 := by
    refine (cost_loop_le (fun u => u.p dI = s.p dI ∧ u.p dJ = s.p dJ ∧ u.p dK = s.p dK ∧ 0 ≤ u.p 42)
      (nj * (nk * 9 + 11) + 6) ?_ ?_).trans ?_
    · exact ⟨e dI hI, e dJ hJ, e dK hK, le_of_eq e42.symm⟩
    · intro u hu
      refine ⟨⟨?_, ?_, ?_, ?_⟩, out u hu.2.1 hu.2.2.1⟩
      · simp only [incP]; rw [Function.update_of_ne (by omega), outP u dI hI]; exact hu.1
      · simp only [incP]; rw [Function.update_of_ne (by omega), outP u dJ hJ]; exact hu.2.1
      · simp only [incP]; rw [Function.update_of_ne (by omega), outP u dK hK]; exact hu.2.2.1
      · simp only [incP]
        rw [Function.update_self]
        have : (eval I (mmOut dJ dK sai sak b0 sbk sbj sci scj) u).p 42 = u.p 42 := by
          refine fr _ 42 ?_ u
          simp [mmOut, mmMid, mmInner, Stmt.writesP, Op.writesP]
        rw [this]
        have := hu.2.2.2
        omega
    · rw [e42, e dI hI]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  simp only [mm, cost, eval, ← ht'] at h4 ⊢
  omega

lemma lin_cost (I : ℤ → ℤ) (dI a0 sa b0 sb c0 sc α : ℕ) (hI : dI < 42) (s : St) (ni : ℕ)
    (h1 : (s.p dI).toNat ≤ ni) : cost I (lin dI a0 sa b0 sb c0 sc α) s ≤ ni * 11 + 5 := by
  set t' := Op.exec I (.pset 42 0) (Op.exec I (.pcopy 50 c0)
    (Op.exec I (.pcopy 48 b0) (Op.exec I (.pcopy 46 a0) s))) with ht'
  have e : t'.p dI = s.p dI := by
    simp only [ht', Op.exec]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have e42 : t'.p 42 = 0 := by simp only [ht', Op.exec, Function.update_self]
  have h4 : cost I (.loop 42 dI (linBody α sa sb sc)) t' ≤ ni * 11 + 1 := by
    refine (cost_loop_le (fun u => u.p dI = s.p dI ∧ 0 ≤ u.p 42) 8 ?_ ?_).trans ?_
    · exact ⟨e, le_of_eq e42.symm⟩
    · intro u hu
      refine ⟨⟨?_, ?_⟩, le_of_eq rfl⟩
      · simp only [incP, linBody, eval, Op.exec]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hu.1
      · simp only [incP, linBody, eval, Op.exec]
        rw [Function.update_self, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        have := hu.2
        omega
    · rw [e42, e]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  simp only [lin, cost, eval, ← ht'] at h4 ⊢
  omega

/-! ### Values -/

/-- The dot-product loop. -/
lemma dot_loop (I : ℤ → ℤ) (dK sak sbk : ℕ) (hK : dK < 42) (hsa : sak < 42) (hsb : sbk < 42)
    (s : St) (nk : ℕ) (qa qb va vb : ℤ) (h44 : s.p 44 = 0) (h46 : s.p 46 = qa) (h48 : s.p 48 = qb)
    (hnk : (s.p dK).toNat = nk) (ha : s.p sak = va) (hb : s.p sbk = vb) (h0 : s.r 0 = 0) :
    (eval I (.loop 44 dK (mmInner sak sbk)) s).r 0
        = ∑ k ∈ Finset.range nk, s.m (qa + k * va) * s.m (qb + k * vb) ∧
      (eval I (.loop 44 dK (mmInner sak sbk)) s).m = s.m := by
  have h := Spec.loop (I := I) (i := 44) (n := dK) (body := mmInner sak sbk) (s := s)
    (fun k t => t.m = s.m ∧ t.p 46 = qa + k * va ∧ t.p 48 = qb + k * vb ∧ t.p sak = va ∧
      t.p sbk = vb ∧ t.r 0 = ∑ j ∈ Finset.range k, s.m (qa + j * va) * s.m (qb + j * vb))
    nk 6 (by rw [h44, sub_zero, hnk]) ⟨rfl, by simp [h46], by simp [h48], ha, hb, by simp [h0]⟩
    (by
      intro k _ t ht
      obtain ⟨hm, h1, h2, h3, h4, h5⟩ := ht
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, le_of_eq rfl⟩
      · simpa [incP, mmInner, eval, Op.exec] using hm
      · simp only [incP, mmInner, eval, Op.exec]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self, h1, h3]
        push_cast; ring
      · simp only [incP, mmInner, eval, Op.exec]
        rw [Function.update_of_ne (by omega), Function.update_self,
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), h2, h4]
        push_cast; ring
      · simp only [incP, mmInner, eval, Op.exec]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact h3
      · simp only [incP, mmInner, eval, Op.exec]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact h4
      · simp only [incP, mmInner, eval, Op.exec]
        rw [Finset.sum_range_succ, ← h5, ← h1, ← h2, ← hm]
        simp [Function.update_apply])
  exact ⟨h.1.2.2.2.2.2, h.1.1⟩

/-- One `(i,j)` entry. -/
lemma mmMid_val (I : ℤ → ℤ) (dK sak sbk sbj scj : ℕ) (hK : dK < 42) (hsa : sak < 42)
    (hsb : sbk < 42) (hsbj : sbj < 42) (hscj : scj < 42) (s : St) (nk : ℕ) (ra rb qc va vb : ℤ)
    (h45 : s.p 45 = ra) (h47 : s.p 47 = rb) (h50 : s.p 50 = qc)
    (hnk : (s.p dK).toNat = nk) (ha : s.p sak = va) (hb : s.p sbk = vb) :
    let t := eval I (mmMid dK sak sbk sbj scj) s
    t.m = Function.update s.m qc
        (∑ k ∈ Finset.range nk, s.m (ra + k * va) * s.m (rb + k * vb)) ∧
      t.p 47 = rb + s.p sbj ∧ t.p 50 = qc + s.p scj ∧
      ∀ q, q ≠ 44 → q ≠ 46 → q ≠ 47 → q ≠ 48 → q ≠ 50 → t.p q = s.p q := by
  intro t
  set u := Op.exec I (.pset 44 0) (Op.exec I (.pcopy 48 47)
    (Op.exec I (.pcopy 46 45) (Op.exec I (.const 0 0) s))) with hu
  have up : ∀ q, q ≠ 44 → q ≠ 46 → q ≠ 48 → u.p q = s.p q := by
    intro q a b c
    simp only [hu, Op.exec]
    rw [Function.update_of_ne a, Function.update_of_ne c, Function.update_of_ne b]
  have um : u.m = s.m := rfl
  have d := dot_loop I dK sak sbk hK hsa hsb u nk ra rb va vb
    (by simp only [hu, Op.exec, Function.update_self])
    (by simp only [hu, Op.exec]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self, h45])
    (by simp only [hu, Op.exec]
        rw [Function.update_of_ne (by omega), Function.update_self,
          Function.update_of_ne (by omega), h47])
    (by rw [up dK (by omega) (by omega) (by omega), hnk])
    (by rw [up sak (by omega) (by omega) (by omega), ha])
    (by rw [up sbk (by omega) (by omega) (by omega), hb])
    (by simp [hu, Op.exec])
  set v := eval I (.loop 44 dK (mmInner sak sbk)) u with hv
  have vp : ∀ q, q ≠ 44 → q ≠ 46 → q ≠ 48 → v.p q = s.p q := by
    intro q a b c
    rw [hv, eval_p I _ q, up q a b c]
    simp [Stmt.writesP, mmInner, Op.writesP, a.symm, b.symm, c.symm]
  have et : t = Op.exec I (.padd 50 50 scj) (Op.exec I (.padd 47 47 sbj)
      (Op.exec I (.store 50 0) v)) := rfl
  have v50 : v.p 50 = qc := by rw [vp 50 (by omega) (by omega) (by omega), h50]
  have v47 : v.p 47 = rb := by rw [vp 47 (by omega) (by omega) (by omega), h47]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [et]
    simp only [Op.exec]
    rw [v50, d.1, d.2, um]
  · rw [et]
    simp only [Op.exec]
    rw [Function.update_of_ne (by omega), Function.update_self, v47,
      vp sbj (by omega) (by omega) (by omega)]
  · rw [et]
    simp only [Op.exec]
    rw [Function.update_self, Function.update_of_ne (by omega), v50,
      Function.update_of_ne (by omega), vp scj (by omega) (by omega) (by omega)]
  · intro q a b c d e
    rw [et]
    simp only [Op.exec]
    rw [Function.update_of_ne e, Function.update_of_ne c, vp q a b d]

/-- A `1 × 1` product needs no separation hypotheses. -/
lemma dot11 (I : ℤ → ℤ) (dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj : ℕ) (hI : dI < 42)
    (hJ : dJ < 42) (hK : dK < 42) (ha0 : a0 < 42) (hsai : sai < 42) (hsak : sak < 42)
    (hb0 : b0 < 42) (hsbk : sbk < 42) (hsbj : sbj < 42) (hc0 : c0 < 42) (hsci : sci < 42)
    (hscj : scj < 42) (s : St) (nk : ℕ) (h1 : s.p dI = 1) (h2 : s.p dJ = 1)
    (h3 : (s.p dK).toNat = nk) :
    (eval I (mm dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj) s).m
      = Function.update s.m (s.p c0) (∑ k ∈ Finset.range nk,
          s.m (s.p a0 + k * s.p sak) * s.m (s.p b0 + k * s.p sbk)) := by
  set t := Op.exec I (.pset 42 0) (Op.exec I (.pcopy 49 c0) (Op.exec I (.pcopy 45 a0) s)) with ht
  have tp : ∀ q, q ≠ 42 → q ≠ 45 → q ≠ 49 → t.p q = s.p q := by
    intro q a b c
    simp only [ht, Op.exec]
    rw [Function.update_of_ne a, Function.update_of_ne c, Function.update_of_ne b]
  have t42 : t.p 42 = 0 := by simp only [ht, Op.exec, Function.update_self]
  have t45 : t.p 45 = s.p a0 := by
    simp only [ht, Op.exec]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  have t49 : t.p 49 = s.p c0 := by
    simp only [ht, Op.exec]
    rw [Function.update_of_ne (by omega), Function.update_self,
      Function.update_of_ne (by omega)]
  have e1 : eval I (mm dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj) s
      = eval I (.loop 42 dI (mmOut dJ dK sai sak b0 sbk sbj sci scj)) t := rfl
  have c1 : (t.p dI - t.p 42).toNat = 1 := by
    rw [t42, tp dI (by omega) (by omega) (by omega), h1]; rfl
  have e2 : eval I (.loop 42 dI (mmOut dJ dK sai sak b0 sbk sbj sci scj)) t
      = incP 42 (eval I (mmOut dJ dK sai sak b0 sbk sbj sci scj) t) := by
    simp only [eval, c1, Function.iterate_one]
  rw [e1, e2]
  change (eval I (mmOut dJ dK sai sak b0 sbk sbj sci scj) t).m = _
  set u := Op.exec I (.pcopy 50 49) (Op.exec I (.pcopy 47 b0) (Op.exec I (.pset 43 0) t)) with hu
  have up : ∀ q, q ≠ 43 → q ≠ 47 → q ≠ 50 → u.p q = t.p q := by
    intro q a b c
    simp only [hu, Op.exec]
    rw [Function.update_of_ne c, Function.update_of_ne b, Function.update_of_ne a]
  have u43 : u.p 43 = 0 := by
    simp only [hu, Op.exec]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  have u47 : u.p 47 = s.p b0 := by
    simp only [hu, Op.exec]
    rw [Function.update_of_ne (by omega), Function.update_self,
      Function.update_of_ne (by omega), tp b0 (by omega) (by omega) (by omega)]
  have u50 : u.p 50 = s.p c0 := by
    simp only [hu, Op.exec]
    rw [Function.update_self, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      t49]
  have c2 : (u.p dJ - u.p 43).toNat = 1 := by
    rw [u43, up dJ (by omega) (by omega) (by omega), tp dJ (by omega) (by omega) (by omega), h2]
    rfl
  have e3 : (eval I (mmOut dJ dK sai sak b0 sbk sbj sci scj) t).m
      = (eval I (.loop 43 dJ (mmMid dK sak sbk sbj scj)) u).m := rfl
  have e4 : eval I (.loop 43 dJ (mmMid dK sak sbk sbj scj)) u
      = incP 43 (eval I (mmMid dK sak sbk sbj scj) u) := by
    simp only [eval, c2, Function.iterate_one]
  rw [e3, e4]
  change (eval I (mmMid dK sak sbk sbj scj) u).m = _
  have d := mmMid_val I dK sak sbk sbj scj hK hsak hsbk hsbj hscj u nk (s.p a0) (s.p b0) (s.p c0)
    (s.p sak) (s.p sbk)
    (by rw [up 45 (by omega) (by omega) (by omega), t45]) u47 u50
    (by rw [up dK (by omega) (by omega) (by omega), tp dK (by omega) (by omega) (by omega), h3])
    (by rw [up sak (by omega) (by omega) (by omega), tp sak (by omega) (by omega) (by omega)])
    (by rw [up sbk (by omega) (by omega) (by omega), tp sbk (by omega) (by omega) (by omega)])
  exact d.1

/-- Correctness of the matrix product. -/
lemma mm_val (I : ℤ → ℤ) (dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj : ℕ) (hI : dI < 42)
    (hJ : dJ < 42) (hK : dK < 42) (ha0 : a0 < 42) (hsai : sai < 42) (hsak : sak < 42)
    (hb0 : b0 < 42) (hsbk : sbk < 42) (hsbj : sbj < 42) (hc0 : c0 < 42) (hsci : sci < 42)
    (hscj : scj < 42) (s : St) (ni nj nk : ℕ) (h1 : (s.p dI).toNat = ni)
    (h2 : (s.p dJ).toNat = nj) (h3 : (s.p dK).toNat = nk)
    (A B C : ℕ → ℕ → ℤ)
    (hA : ∀ i k : ℕ, A i k = s.p a0 + i * s.p sai + k * s.p sak)
    (hB : ∀ k j : ℕ, B k j = s.p b0 + k * s.p sbk + j * s.p sbj)
    (hC : ∀ i j : ℕ, C i j = s.p c0 + i * s.p sci + j * s.p scj)
    (inj : ∀ i < ni, ∀ j < nj, ∀ i' < ni, ∀ j' < nj, C i j = C i' j' → i = i' ∧ j = j')
    (disA : ∀ i < ni, ∀ j < nj, ∀ i' < ni, ∀ k < nk, C i j ≠ A i' k)
    (disB : ∀ i < ni, ∀ j < nj, ∀ k < nk, ∀ j' < nj, C i j ≠ B k j') :
    let t := eval I (mm dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj) s
    (∀ i < ni, ∀ j < nj, t.m (C i j) = ∑ k ∈ Finset.range nk, s.m (A i k) * s.m (B k j)) ∧
      ∀ z, (∀ i < ni, ∀ j < nj, z ≠ C i j) → t.m z = s.m z := by
  intro t
  set t0 := Op.exec I (.pset 42 0) (Op.exec I (.pcopy 49 c0) (Op.exec I (.pcopy 45 a0) s)) with ht0
  have tp : ∀ q, q ≠ 42 → q ≠ 45 → q ≠ 49 → t0.p q = s.p q := by
    intro q a b c
    simp only [ht0, Op.exec]
    rw [Function.update_of_ne a, Function.update_of_ne c, Function.update_of_ne b]
  have t42 : t0.p 42 = 0 := by simp only [ht0, Op.exec, Function.update_self]
  have t45 : t0.p 45 = s.p a0 := by
    simp only [ht0, Op.exec]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  have t49 : t0.p 49 = s.p c0 := by
    simp only [ht0, Op.exec]
    rw [Function.update_of_ne (by omega), Function.update_self,
      Function.update_of_ne (by omega)]
  have et : t = eval I (.loop 42 dI (mmOut dJ dK sai sak b0 sbk sbj sci scj)) t0 := rfl
  set V : ℕ → ℕ → ℝ := fun i j => ∑ k ∈ Finset.range nk, s.m (A i k) * s.m (B k j) with hV
  -- memory with the first `i` rows and `j` further entries written
  let Done : ℕ → ℕ → (ℤ → ℝ) → Prop := fun i j μ =>
    (∀ i' < ni, ∀ j' < nj, i' < i ∨ (i' = i ∧ j' < j) → μ (C i' j') = V i' j') ∧
    (∀ z, (∀ i' < ni, ∀ j' < nj, i' < i ∨ (i' = i ∧ j' < j) → z ≠ C i' j') → μ z = s.m z)
  have outer := Spec.loop (I := I) (i := 42) (n := dI)
    (body := mmOut dJ dK sai sak b0 sbk sbj sci scj) (s := t0)
    (fun i u => Done i 0 u.m ∧ u.p 42 = i ∧ u.p 45 = s.p a0 + i * s.p sai ∧
      u.p 49 = s.p c0 + i * s.p sci ∧ ∀ q, q < 42 → u.p q = s.p q)
    ni (nj * (nk * 9 + 11) + 6)
    (by rw [t42, tp dI (by omega) (by omega) (by omega), sub_zero, h1])
    (by
      refine ⟨⟨fun i' _ j' _ h => ?_, fun _ _ => rfl⟩, t42, by simp [t45], by simp [t49],
        fun q hq => tp q (by omega) (by omega) (by omega)⟩
      omega)
    (by
      intro i hi u hu
      obtain ⟨hD, u42, u45, u49, up⟩ := hu
      refine ⟨?_, ?_⟩
      swap
      · -- cost
        have c := mm_cost I dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj hI hJ hK
        have fr : ∀ (st : Stmt) (q : ℕ), st.writesP q = false → ∀ t, (eval I st t).p q = t.p q :=
          fun st q h t => eval_p I st q h t
        -- bound of the row body
        have mid : ∀ w : St, w.p dK = s.p dK →
            cost I (mmMid dK sak sbk sbj scj) w ≤ nk * 9 + 8 := by
          intro w hw
          set w' := Op.exec I (.pset 44 0) (Op.exec I (.pcopy 48 47)
            (Op.exec I (.pcopy 46 45) (Op.exec I (.const 0 0) w))) with hw'
          have e1 : w'.p dK = s.p dK := by
            simp only [hw', Op.exec]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), hw]
          have e44 : w'.p 44 = 0 := by simp only [hw', Op.exec, Function.update_self]
          have h4 : cost I (.loop 44 dK (mmInner sak sbk)) w' ≤ nk * 9 + 1 := by
            refine (cost_loop_le (fun u => u.p dK = s.p dK ∧ 0 ≤ u.p 44) 6 ?_ ?_).trans ?_
            · exact ⟨e1, le_of_eq e44.symm⟩
            · intro v hv
              refine ⟨⟨?_, ?_⟩, le_of_eq rfl⟩
              · simp only [incP, mmInner, eval, Op.exec]
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega)]
                exact hv.1
              · simp only [incP, mmInner, eval, Op.exec]
                rw [Function.update_self, Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega)]
                have := hv.2
                omega
            · rw [e44, e1]
              exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
          simp only [mmMid, cost, eval, ← hw'] at h4 ⊢
          omega
        have midP : ∀ (w : St) (q : ℕ), q < 42 →
            (eval I (mmMid dK sak sbk sbj scj) w).p q = w.p q := by
          intro w q hq
          refine fr _ q ?_ w
          have : ∀ x : ℕ, 42 ≤ x → (x == q) = false := fun x hx => by
            simp only [beq_eq_false_iff_ne]; omega
          simp [mmMid, mmInner, Stmt.writesP, Op.writesP, this]
        set w' := Op.exec I (.pcopy 50 49) (Op.exec I (.pcopy 47 b0) (Op.exec I (.pset 43 0) u))
          with hw'
        have e : ∀ q, q < 42 → w'.p q = s.p q := by
          intro q hq
          simp only [hw', Op.exec]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), up q hq]
        have e43 : w'.p 43 = 0 := by
          simp only [hw', Op.exec]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]
        have h4 : cost I (.loop 43 dJ (mmMid dK sak sbk sbj scj)) w'
            ≤ nj * (nk * 9 + 11) + 1 := by
          refine (cost_loop_le (fun v => v.p dJ = s.p dJ ∧ v.p dK = s.p dK ∧ 0 ≤ v.p 43)
            (nk * 9 + 8) ?_ ?_).trans ?_
          · exact ⟨e dJ hJ, e dK hK, le_of_eq e43.symm⟩
          · intro v hv
            refine ⟨⟨?_, ?_, ?_⟩, mid v hv.2.1⟩
            · simp only [incP]; rw [Function.update_of_ne (by omega), midP v dJ hJ]; exact hv.1
            · simp only [incP]; rw [Function.update_of_ne (by omega), midP v dK hK]; exact hv.2.1
            · simp only [incP]
              rw [Function.update_self]
              have : (eval I (mmMid dK sak sbk sbj scj) v).p 43 = v.p 43 := by
                refine fr _ 43 ?_ v
                simp [mmMid, mmInner, Stmt.writesP, Op.writesP]
              rw [this]
              have := hv.2.2
              omega
          · rw [e43, e dJ hJ, sub_zero, h2]
        simp only [mmOut, cost, eval, ← hw'] at h4 ⊢
        omega
      -- value
      set w := Op.exec I (.pcopy 50 49) (Op.exec I (.pcopy 47 b0) (Op.exec I (.pset 43 0) u))
        with hw
      have wp : ∀ q, q ≠ 43 → q ≠ 47 → q ≠ 50 → w.p q = u.p q := by
        intro q a b c
        simp only [hw, Op.exec]
        rw [Function.update_of_ne c, Function.update_of_ne b, Function.update_of_ne a]
      have w43 : w.p 43 = 0 := by
        simp only [hw, Op.exec]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      have w47 : w.p 47 = s.p b0 := by
        simp only [hw, Op.exec]
        rw [Function.update_of_ne (by omega), Function.update_self,
          Function.update_of_ne (by omega), up b0 hb0]
      have w50 : w.p 50 = s.p c0 + i * s.p sci := by
        simp only [hw, Op.exec]
        rw [Function.update_self, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), u49]
      have mid := Spec.loop (I := I) (i := 43) (n := dJ)
        (body := mmMid dK sak sbk sbj scj) (s := w)
        (fun j v => Done i j v.m ∧ v.p 43 = j ∧ v.p 45 = s.p a0 + i * s.p sai ∧
          v.p 49 = s.p c0 + i * s.p sci ∧ v.p 47 = s.p b0 + j * s.p sbj ∧
          v.p 50 = s.p c0 + i * s.p sci + j * s.p scj ∧ ∀ q, q < 42 → v.p q = s.p q)
        nj (cost I (mmMid dK sak sbk sbj scj) w + (nk * 9 + 8))
        (by rw [w43, wp dJ (by omega) (by omega) (by omega), up dJ hJ, sub_zero, h2])
        ⟨hD, w43, by rw [wp 45 (by omega) (by omega) (by omega), u45],
          by rw [wp 49 (by omega) (by omega) (by omega), u49], by simp [w47], by simp [w50],
          fun q hq => by rw [wp q (by omega) (by omega) (by omega), up q hq]⟩
        (by
          intro j hj v hv
          obtain ⟨hD', v43, v45, v49, v47, v50, vp⟩ := hv
          have d := mmMid_val I dK sak sbk sbj scj hK hsak hsbk hsbj hscj v nk
            (s.p a0 + i * s.p sai) (s.p b0 + j * s.p sbj)
            (s.p c0 + i * s.p sci + j * s.p scj) (s.p sak) (s.p sbk) v45 v47 v50
            (by rw [vp dK hK, h3]) (vp sak hsak) (vp sbk hsbk)
          obtain ⟨dm, d47, d50, dp⟩ := d
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
          · -- memory
            have hsum : ∑ k ∈ Finset.range nk,
                v.m (s.p a0 + i * s.p sai + k * s.p sak) *
                  v.m (s.p b0 + j * s.p sbj + k * s.p sbk) = V i j := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hk' := Finset.mem_range.1 hk
              have ea : s.p a0 + i * s.p sai + k * s.p sak = A i k := (hA i k).symm
              have eb : s.p b0 + j * s.p sbj + k * s.p sbk = B k j := by rw [hB]; ring
              rw [ea, eb, hD'.2 (A i k), hD'.2 (B k j)]
              · intro i' hi' j' hj' _
                exact (disB i' hi' j' hj' k hk' j hj).symm
              · intro i' hi' j' hj' _
                exact (disA i' hi' j' hj' i hi k hk').symm
            have ec : s.p c0 + i * s.p sci + j * s.p scj = C i j := (hC i j).symm
            change Done i (j+1) (eval I (mmMid dK sak sbk sbj scj) v).m
            rw [dm, hsum, ec]
            constructor
            · intro i' hi' j' hj' hlt
              by_cases he : C i' j' = C i j
              · obtain ⟨rfl, rfl⟩ := inj i' hi' j' hj' i hi j hj he
                rw [Function.update_self]
              · rw [Function.update_of_ne he]
                refine hD'.1 i' hi' j' hj' ?_
                rcases hlt with h | ⟨h, h'⟩
                · exact Or.inl h
                · rcases Nat.lt_succ_iff_lt_or_eq.1 h' with h' | h'
                  · exact Or.inr ⟨h, h'⟩
                  · exact absurd (by rw [h, h']) he
            · intro z hz
              rw [Function.update_of_ne (hz i hi j hj (Or.inr ⟨rfl, Nat.lt_succ_self j⟩))]
              refine hD'.2 z fun i' hi' j' hj' hlt => hz i' hi' j' hj' ?_
              rcases hlt with h | ⟨h, h'⟩
              · exact Or.inl h
              · exact Or.inr ⟨h, Nat.lt_succ_of_lt h'⟩
          · simp only [incP, Function.update_self]
            rw [dp 43 (by omega) (by omega) (by omega) (by omega) (by omega), v43]
            push_cast; ring
          · simp only [incP]
            rw [Function.update_of_ne (by omega),
              dp 45 (by omega) (by omega) (by omega) (by omega) (by omega), v45]
          · simp only [incP]
            rw [Function.update_of_ne (by omega),
              dp 49 (by omega) (by omega) (by omega) (by omega) (by omega), v49]
          · simp only [incP]
            rw [Function.update_of_ne (by omega), d47, vp sbj hsbj]
            push_cast; ring
          · simp only [incP]
            rw [Function.update_of_ne (by omega), d50, vp scj hscj]
            push_cast; ring
          · intro q hq
            simp only [incP]
            rw [Function.update_of_ne (by omega),
              dp q (by omega) (by omega) (by omega) (by omega) (by omega), vp q hq]
          · -- cost of the entry is independent of the state
            have : cost I (mmMid dK sak sbk sbj scj) v ≤ nk * 9 + 8 := by
              set w2 := Op.exec I (.pset 44 0) (Op.exec I (.pcopy 48 47)
                (Op.exec I (.pcopy 46 45) (Op.exec I (.const 0 0) v))) with hw2
              have e1 : w2.p dK = s.p dK := by
                simp only [hw2, Op.exec]
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), vp dK hK]
              have e44 : w2.p 44 = 0 := by simp only [hw2, Op.exec, Function.update_self]
              have h4 : cost I (.loop 44 dK (mmInner sak sbk)) w2 ≤ nk * 9 + 1 := by
                refine (cost_loop_le (fun u => u.p dK = s.p dK ∧ 0 ≤ u.p 44) 6 ?_ ?_).trans ?_
                · exact ⟨e1, le_of_eq e44.symm⟩
                · intro x hx
                  refine ⟨⟨?_, ?_⟩, le_of_eq rfl⟩
                  · simp only [incP, mmInner, eval, Op.exec]
                    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                      Function.update_of_ne (by omega)]
                    exact hx.1
                  · simp only [incP, mmInner, eval, Op.exec]
                    rw [Function.update_self, Function.update_of_ne (by omega),
                      Function.update_of_ne (by omega)]
                    have := hx.2
                    omega
                · rw [e44, e1, sub_zero, h3]
              simp only [mmMid, cost, eval, ← hw2] at h4 ⊢
              omega
            omega)
      -- end of the row
      obtain ⟨⟨hD2, v43, v45, v49, v47, v50, vp⟩, -⟩ := mid
      set v := eval I (.loop 43 dJ (mmMid dK sak sbk sbj scj)) w with hv
      have ee : eval I (mmOut dJ dK sai sak b0 sbk sbj sci scj) u
          = Op.exec I (.padd 49 49 sci) (Op.exec I (.padd 45 45 sai) v) := rfl
      rw [ee]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change Done (i+1) 0 v.m
        constructor
        · intro i' hi' j' hj' hlt
          refine hD2.1 i' hi' j' hj' ?_
          rcases hlt with h | ⟨_, h⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
            · exact Or.inl h
            · exact Or.inr ⟨h, hj'⟩
          · omega
        · intro z hz
          refine hD2.2 z fun i' hi' j' hj' hlt => hz i' hi' j' hj' (Or.inl ?_)
          rcases hlt with h | ⟨h, _⟩ <;> omega
      · simp only [incP, Op.exec, Function.update_self]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          eval_p I (.loop 43 dJ _) 42 (by simp [Stmt.writesP, mmMid, mmInner, Op.writesP]) w,
          wp 42 (by omega) (by omega) (by omega), u42]
        push_cast; ring
      · simp only [incP, Op.exec]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self, v45, vp sai hsai]
        push_cast; ring
      · simp only [incP, Op.exec]
        rw [Function.update_of_ne (by omega), Function.update_self,
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), v49, vp sci hsci]
        push_cast; ring
      · intro q hq
        simp only [incP, Op.exec]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), vp q hq])
  have final : Done ni 0 t.m := by rw [et]; exact outer.1.1
  constructor
  · intro i hi j hj
    exact final.1 i hi j hj (Or.inl hi)
  · intro z hz
    exact final.2 z fun i hi j hj _ => hz i hi j hj

/-- Correctness of `C = A + α B`. -/
lemma lin_val (I : ℤ → ℤ) (dI a0 sa b0 sb c0 sc α : ℕ) (hI : dI < 42) (ha0 : a0 < 42)
    (hsa : sa < 42) (hb0 : b0 < 42) (hsb : sb < 42) (hc0 : c0 < 42) (hsc : sc < 42) (hα : 4 ≤ α)
    (s : St) (ni : ℕ) (h1 : (s.p dI).toNat = ni) (A B C : ℕ → ℤ)
    (hA : ∀ i : ℕ, A i = s.p a0 + i * s.p sa) (hB : ∀ i : ℕ, B i = s.p b0 + i * s.p sb)
    (hC : ∀ i : ℕ, C i = s.p c0 + i * s.p sc)
    (inj : ∀ i < ni, ∀ i' < ni, C i = C i' → i = i')
    (disA : ∀ i < ni, ∀ i' < ni, i ≠ i' → C i ≠ A i')
    (disB : ∀ i < ni, ∀ i' < ni, i ≠ i' → C i ≠ B i') :
    let t := eval I (lin dI a0 sa b0 sb c0 sc α) s
    (∀ i < ni, t.m (C i) = s.m (A i) + s.r α * s.m (B i)) ∧
      ∀ z, (∀ i < ni, z ≠ C i) → t.m z = s.m z := by
  intro t
  set t0 := Op.exec I (.pset 42 0) (Op.exec I (.pcopy 50 c0)
    (Op.exec I (.pcopy 48 b0) (Op.exec I (.pcopy 46 a0) s))) with ht0
  have tp : ∀ q, q ≠ 42 → q ≠ 46 → q ≠ 48 → q ≠ 50 → t0.p q = s.p q := by
    intro q a b c d
    simp only [ht0, Op.exec]
    rw [Function.update_of_ne a, Function.update_of_ne d, Function.update_of_ne c,
      Function.update_of_ne b]
  have t42 : t0.p 42 = 0 := by simp only [ht0, Op.exec, Function.update_self]
  have t46 : t0.p 46 = s.p a0 := by
    simp only [ht0, Op.exec]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self]
  have t48 : t0.p 48 = s.p b0 := by
    simp only [ht0, Op.exec]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self, Function.update_of_ne (by omega)]
  have t50 : t0.p 50 = s.p c0 := by
    simp only [ht0, Op.exec]
    rw [Function.update_of_ne (by omega), Function.update_self,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have et : t = eval I (.loop 42 dI (linBody α sa sb sc)) t0 := rfl
  have loop := Spec.loop (I := I) (i := 42) (n := dI) (body := linBody α sa sb sc) (s := t0)
    (fun i u => (∀ i' < ni, i' < i → u.m (C i') = s.m (A i') + s.r α * s.m (B i')) ∧
      (∀ z, (∀ i' < ni, i' < i → z ≠ C i') → u.m z = s.m z) ∧
      u.p 46 = s.p a0 + i * s.p sa ∧ u.p 48 = s.p b0 + i * s.p sb ∧
      u.p 50 = s.p c0 + i * s.p sc ∧ u.r α = s.r α ∧ ∀ q, q < 42 → u.p q = s.p q)
    ni 8 (by rw [t42, tp dI (by omega) (by omega) (by omega) (by omega), sub_zero, h1])
    ⟨fun _ _ h => absurd h (by omega), fun _ _ => rfl, by simp [t46], by simp [t48], by simp [t50],
      rfl, fun q hq => tp q (by omega) (by omega) (by omega) (by omega)⟩
    (by
      intro i hi u hu
      obtain ⟨m1, m2, u46, u48, u50, uα, up⟩ := hu
      refine ⟨?_, le_of_eq rfl⟩
      have ea : u.p 46 = A i := by rw [u46, hA]
      have eb : u.p 48 = B i := by rw [u48, hB]
      have ec : u.p 50 = C i := by rw [u50, hC]
      have ra : u.m (A i) = s.m (A i) :=
        m2 _ fun i' hi' hlt => (disA i' hi' i hi (by omega)).symm
      have rb : u.m (B i) = s.m (B i) :=
        m2 _ fun i' hi' hlt => (disB i' hi' i hi (by omega)).symm
      have em : (incP 42 (eval I (linBody α sa sb sc) u)).m
          = Function.update u.m (C i) (s.m (A i) + s.r α * s.m (B i)) := by
        have h3 : α ≠ 1 ∧ α ≠ 2 := by omega
        simp only [incP, linBody, eval, Op.exec]
        simp only [Function.update_of_ne h3.1, Function.update_of_ne h3.2, Function.update_self,
          Function.update_of_ne (show (1:ℕ) ≠ 2 by decide),
          Function.update_of_ne (show (1:ℕ) ≠ 3 by decide)]
        rw [ec, ea, eb, ra, rb, uα]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i' hi' hlt
        rw [em]
        by_cases he : C i' = C i
        · have := inj i' hi' i hi he
          subst this
          rw [Function.update_self]
        · rw [Function.update_of_ne he]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
          · exact m1 i' hi' h
          · exact absurd (by rw [h]) he
      · intro z hz
        rw [em, Function.update_of_ne (hz i hi (Nat.lt_succ_self i))]
        exact m2 z fun i' hi' hlt => hz i' hi' (Nat.lt_succ_of_lt hlt)
      · simp only [incP, linBody, eval, Op.exec]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self, u46, up sa hsa]
        push_cast; ring
      · simp only [incP, linBody, eval, Op.exec]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), u48, up sb hsb]
        push_cast; ring
      · simp only [incP, linBody, eval, Op.exec]
        rw [Function.update_of_ne (by omega), Function.update_self,
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), u50, up sc hsc]
        push_cast; ring
      · have : (eval I (linBody α sa sb sc) u).r α = u.r α := by
          refine eval_r I _ α ?_ u
          simp only [linBody, Stmt.writesR, Op.writesR, Bool.or_false, Bool.or_eq_false_iff,
            beq_eq_false_iff_ne]
          omega
        change (eval I (linBody α sa sb sc) u).r α = s.r α
        rw [this, uα]
      · intro q hq
        simp only [incP, linBody, eval, Op.exec]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), up q hq])
  rw [et]
  exact ⟨fun i hi => loop.1.1 i hi hi, fun z hz => loop.1.2.1 z fun i hi _ => hz i hi⟩

end MatrixSenseRank.Testing.Supplement.Dev.Rec
end

section
/-! The rank-one routine: program, correctness on a good memory layout, and cost. -/

set_option autoImplicit false
open scoped BigOperators
open Matrix

namespace MatrixSenseRank.Testing.Supplement.Dev.Rec

/-! ### The code -/

def setupDims : Stmt :=
  .op (.pset 56 0) ;; .op (.iload 1 56) ;; .op (.pset 56 1) ;; .op (.iload 2 56) ;;
  .op (.pset 56 2) ;; .op (.iload 3 56) ;; .op (.pset 9 1) ;; .op (.pset 8 (-1)) ;;
  .op (.pset 4 0) ;; .op (.pset 56 0) ;; .loop 56 1 (.op (.padd 4 4 2)) ;;
  .op (.pset 5 0) ;; .op (.pset 56 0) ;; .loop 56 2 (.op (.padd 5 5 2)) ;;
  .op (.padd 6 4 9) ;; .op (.psub 7 0 2)

def setupBases : Stmt :=
  .op (.psub 10 0 57) ;; .op (.psub 10 10 4) ;; .op (.psub 11 10 5) ;; .op (.psub 12 11 5) ;;
  .op (.psub 13 12 5) ;; .op (.psub 14 13 2) ;; .op (.psub 15 14 2) ;; .op (.psub 16 15 1) ;;
  .op (.psub 17 16 3) ;; .op (.psub 21 17 9) ;; .op (.psub 22 21 9) ;; .op (.psub 24 22 9) ;;
  .op (.pset 20 (-1)) ;; .op (.pset 18 3) ;; .op (.padd 19 18 4) ;; .op (.const 15 0) ;;
  .op (.const 16 1) ;; .op (.const 17 (-1))

def colBody (zr : ℕ) : Stmt :=
  lin 2 30 2 30 2 14 9 15 ;;
  mm 1 9 2 zr 2 9 14 9 0 16 9 0 ;;
  mm 9 9 1 16 0 9 16 9 0 21 0 0 ;;
  mm 9 9 2 14 0 9 14 9 0 22 0 0 ;;
  .op (.load 19 21) ;; .op (.load 20 22) ;; .op (.div 21 19 20) ;; .op (.sub 22 21 18) ;;
  .ifPos 22 (.op (.add 18 21 15) ;; lin 2 14 9 14 9 15 9 15) ;;
  .op (.padd 30 30 9)

def sqBody : Stmt :=
  mm 2 2 2 12 2 9 12 2 9 13 2 9 ;; lin 5 13 9 13 9 12 9 15

def rankStep (zr : ℕ) : Stmt :=
  mm 2 2 1 zr 9 2 zr 2 9 11 2 9 ;;
  lin 5 11 9 11 9 12 9 15 ;;
  .op (.pset 53 0) ;; .loop 53 51 sqBody ;;
  lin 2 15 9 15 9 15 9 17 ;;
  .op (.const 18 0) ;; .op (.pset 54 0) ;; .op (.pcopy 30 12) ;;
  .loop 54 2 (colBody zr) ;;
  mm 1 9 2 zr 2 9 15 9 0 16 9 0 ;;
  mm 9 9 2 15 0 9 15 9 0 22 0 0 ;;
  .op (.load 20 22) ;; .op (.const 19 1) ;; .op (.div 19 19 20) ;; .op (.sub 19 19 16) ;;
  lin 1 16 9 16 9 16 9 19

/-! ### Layout -/

/-- Values of the dimension, stride, base and constant registers. `R` is the size of the
output block just below address zero. -/
structure Lay (n m T R : ℕ) (s : St) : Prop where
  p0 : s.p 0 = 0
  p1 : s.p 1 = n
  p2 : s.p 2 = m
  p3 : s.p 3 = T
  p4 : s.p 4 = (n * m : ℕ)
  p5 : s.p 5 = (m * m : ℕ)
  p6 : s.p 6 = (n * m : ℕ) + 1
  p7 : s.p 7 = -(m : ℤ)
  p8 : s.p 8 = -1
  p9 : s.p 9 = 1
  p10 : s.p 10 = -(R : ℤ) - (n * m : ℕ)
  p11 : s.p 11 = -(R : ℤ) - (n * m : ℕ) - (m * m : ℕ)
  p12 : s.p 12 = -(R : ℤ) - (n * m : ℕ) - 2 * (m * m : ℕ)
  p13 : s.p 13 = -(R : ℤ) - (n * m : ℕ) - 3 * (m * m : ℕ)
  p14 : s.p 14 = -(R : ℤ) - (n * m : ℕ) - 3 * (m * m : ℕ) - m
  p15 : s.p 15 = -(R : ℤ) - (n * m : ℕ) - 3 * (m * m : ℕ) - 2 * m
  p16 : s.p 16 = -(R : ℤ) - (n * m : ℕ) - 3 * (m * m : ℕ) - 2 * m - n
  p17 : s.p 17 = -(R : ℤ) - (n * m : ℕ) - 3 * (m * m : ℕ) - 2 * m - n - T
  p21 : s.p 21 = -(R : ℤ) - (n * m : ℕ) - 3 * (m * m : ℕ) - 2 * m - n - T - 1
  p22 : s.p 22 = -(R : ℤ) - (n * m : ℕ) - 3 * (m * m : ℕ) - 2 * m - n - T - 2
  p24 : s.p 24 = -(R : ℤ) - (n * m : ℕ) - 3 * (m * m : ℕ) - 2 * m - n - T - 3
  p20 : s.p 20 = -1
  p18 : s.p 18 = 3
  p19 : s.p 19 = 3 + (n * m : ℕ)
  r15 : s.r 15 = 0
  r16 : s.r 16 = 1
  r17 : s.r 17 = -1

def layRegs : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24]

lemma Lay.frame {n m T R : ℕ} {s : St} (h : Lay n m T R s) (I : ℤ → ℤ) (st : Stmt)
    (hp : ∀ q ∈ layRegs, st.writesP q = false)
    (hr : st.writesR 15 = false ∧ st.writesR 16 = false ∧ st.writesR 17 = false) :
    Lay n m T R (eval I st s) := by
  have P : ∀ q ∈ layRegs, (eval I st s).p q = s.p q := fun q hq => eval_p I st q (hp q hq) s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [eval_r I st 15 hr.1]; exact h.r15)
    | (rw [eval_r I st 16 hr.2.1]; exact h.r16)
    | (rw [eval_r I st 17 hr.2.2]; exact h.r17)
    | (rw [P _ (by decide)]; first
        | exact h.p0 | exact h.p1 | exact h.p2 | exact h.p3 | exact h.p4 | exact h.p5
        | exact h.p6 | exact h.p7 | exact h.p8 | exact h.p9 | exact h.p10 | exact h.p11
        | exact h.p12 | exact h.p13 | exact h.p14 | exact h.p15 | exact h.p16 | exact h.p17
        | exact h.p18 | exact h.p19 | exact h.p20 | exact h.p21 | exact h.p22 | exact h.p24)

/-- Writing a pointer outside the layout registers. -/
lemma Lay.op {n m T R : ℕ} {s : St} (h : Lay n m T R s) (I : ℤ → ℤ) (o : Op)
    (hp : ∀ q ∈ layRegs, o.writesP q = false)
    (hr : o.writesR 15 = false ∧ o.writesR 16 = false ∧ o.writesR 17 = false) :
    Lay n m T R (Op.exec I o s) := h.frame I (.op o) hp hr

/-! ### Row-major wrappers for the kernels -/

lemma idx_lt {i a j b : ℕ} (hi : i < a) (hj : j < b) : i * b + j < a * b := by
  calc i * b + j < i * b + b := by lia
    _ = (i + 1) * b := by ring
    _ ≤ a * b := Nat.mul_le_mul_right _ hi

lemma idx_inj {i j i' j' b : ℕ} (hj : j < b) (hj' : j' < b) (h : i * b + j = i' * b + j') :
    i = i' ∧ j = j' := by
  have hb : 0 < b := by lia
  have d : ∀ i j : ℕ, j < b → (i * b + j) / b = i ∧ (i * b + j) % b = j := by
    intro i j hj
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.add_mul_mod_self_right,
      Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
    simp
  exact ⟨by rw [← (d i j hj).1, h, (d i' j' hj').1], by rw [← (d i j hj).2, h, (d i' j' hj').2]⟩

/-- Matrix product with a contiguous output block `cb + σ·(i·nj + j)`. -/
lemma mm_rm (I : ℤ → ℤ) (dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj : ℕ)
    (hreg : dI < 42 ∧ dJ < 42 ∧ dK < 42 ∧ a0 < 42 ∧ sai < 42 ∧ sak < 42 ∧ b0 < 42 ∧ sbk < 42 ∧
      sbj < 42 ∧ c0 < 42 ∧ sci < 42 ∧ scj < 42)
    (s : St) (ni nj nk : ℕ) (h1 : s.p dI = ni) (h2 : s.p dJ = nj) (h3 : s.p dK = nk)
    (cb σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hC : ∀ i < ni, ∀ j < nj,
      s.p c0 + i * s.p sci + j * s.p scj = cb + σ * ((i * nj + j : ℕ) : ℤ))
    (A B : ℕ → ℕ → ℝ)
    (hA : ∀ i < ni, ∀ k < nk, s.m (s.p a0 + i * s.p sai + k * s.p sak) = A i k)
    (hB : ∀ k < nk, ∀ j < nj, s.m (s.p b0 + k * s.p sbk + j * s.p sbj) = B k j)
    (dA : ∀ i < ni, ∀ k < nk, ∀ e < ni * nj, s.p a0 + i * s.p sai + k * s.p sak ≠ cb + σ * (e:ℕ))
    (dB : ∀ k < nk, ∀ j < nj, ∀ e < ni * nj, s.p b0 + k * s.p sbk + j * s.p sbj ≠ cb + σ * (e:ℕ)) :
    let t := eval I (mm dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj) s
    (∀ i < ni, ∀ j < nj, t.m (cb + σ * ((i * nj + j : ℕ) : ℤ))
        = ∑ k ∈ Finset.range nk, A i k * B k j) ∧
      ∀ z, (∀ e < ni * nj, z ≠ cb + σ * (e:ℕ)) → t.m z = s.m z := by
  intro t
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := hreg
  have key := mm_val I dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
    r12 s ni nj nk (by rw [h1]; simp) (by rw [h2]; simp) (by rw [h3]; simp)
    (fun i k => s.p a0 + i * s.p sai + k * s.p sak)
    (fun k j => s.p b0 + k * s.p sbk + j * s.p sbj)
    (fun i j => s.p c0 + i * s.p sci + j * s.p scj)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (by
      intro i hi j hj i' hi' j' hj' h
      rw [hC i hi j hj, hC i' hi' j' hj'] at h
      have : (i * nj + j : ℕ) = i' * nj + j' := by
        rcases hσ with h' | h' <;> rw [h'] at h <;> lia
      exact idx_inj hj hj' this)
    (by
      intro i hi j hj i' hi' k hk
      rw [hC i hi j hj]
      exact (dA i' hi' k hk _ (idx_lt hi hj)).symm)
    (by
      intro i hi j hj k hk j' hj'
      rw [hC i hi j hj]
      exact (dB k hk j' hj' _ (idx_lt hi hj)).symm)
  constructor
  · intro i hi j hj
    rw [← hC i hi j hj, key.1 i hi j hj]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [hA i hi k hk', hB k hk' j hj]
  · intro z hz
    refine key.2 z fun i hi j hj => ?_
    rw [hC i hi j hj]
    exact hz _ (idx_lt hi hj)

/-- `C = A + α B` with a contiguous output block `cb + σ·i`. -/
lemma lin_rm (I : ℤ → ℤ) (dI a0 sa b0 sb c0 sc α : ℕ)
    (hreg : dI < 42 ∧ a0 < 42 ∧ sa < 42 ∧ b0 < 42 ∧ sb < 42 ∧ c0 < 42 ∧ sc < 42 ∧ 4 ≤ α)
    (s : St) (ni : ℕ) (h1 : s.p dI = ni) (cb σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hC : ∀ i < ni, s.p c0 + i * s.p sc = cb + σ * (i:ℕ))
    (A B : ℕ → ℝ) (hA : ∀ i < ni, s.m (s.p a0 + i * s.p sa) = A i)
    (hB : ∀ i < ni, s.m (s.p b0 + i * s.p sb) = B i)
    (dA : ∀ i < ni, ∀ i' < ni, i ≠ i' → cb + σ * (i:ℕ) ≠ s.p a0 + i' * s.p sa)
    (dB : ∀ i < ni, ∀ i' < ni, i ≠ i' → cb + σ * (i:ℕ) ≠ s.p b0 + i' * s.p sb) :
    let t := eval I (lin dI a0 sa b0 sb c0 sc α) s
    (∀ i < ni, t.m (cb + σ * (i:ℕ)) = A i + s.r α * B i) ∧
      ∀ z, (∀ i < ni, z ≠ cb + σ * (i:ℕ)) → t.m z = s.m z := by
  intro t
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := hreg
  have key := lin_val I dI a0 sa b0 sb c0 sc α r1 r2 r3 r4 r5 r6 r7 r8 s ni (by rw [h1]; simp)
    (fun i => s.p a0 + i * s.p sa) (fun i => s.p b0 + i * s.p sb) (fun i => s.p c0 + i * s.p sc)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (by
      intro i hi i' hi' h
      rw [hC i hi, hC i' hi'] at h
      rcases hσ with h' | h' <;> rw [h'] at h <;> lia)
    (by intro i hi i' hi' hne; rw [hC i hi]; exact dA i hi i' hi' hne)
    (by intro i hi i' hi' hne; rw [hC i hi]; exact dB i hi i' hi' hne)
  constructor
  · intro i hi
    rw [← hC i hi, key.1 i hi, hA i hi, hB i hi]
  · intro z hz
    refine key.2 z fun i hi => ?_
    rw [hC i hi]
    exact hz _ hi

/-- A matrix stored row-major at `b`. -/
def MatAt {n m : ℕ} (μ : ℤ → ℝ) (b : ℤ) (Z : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ (i : Fin n) (j : Fin m), μ (b + ((i.val * m + j.val : ℕ) : ℤ)) = Z i j

/-- A vector stored at `b`. -/
def VecAt {d : ℕ} (μ : ℤ → ℝ) (b : ℤ) (v : Fin d → ℝ) : Prop :=
  ∀ i : Fin d, μ (b + (i.val : ℤ)) = v i

/-- Read a vector / matrix given as a function of naturals. -/
def ext1 {d : ℕ} (v : Fin d → ℝ) (i : ℕ) : ℝ := if h : i < d then v ⟨i, h⟩ else 0
def ext2 {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) (i j : ℕ) : ℝ :=
  if h : i < n then if h' : j < m then Z ⟨i, h⟩ ⟨j, h'⟩ else 0 else 0

lemma ext1_fin {d : ℕ} (v : Fin d → ℝ) (i : Fin d) : ext1 v i.val = v i := by simp [ext1]
lemma ext2_fin {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    ext2 Z i.val j.val = Z i j := by simp [ext2]

lemma VecAt.nat {d : ℕ} {μ : ℤ → ℝ} {b : ℤ} {v : Fin d → ℝ} (h : VecAt μ b v) (i : ℕ) (hi : i < d) :
    μ (b + (i : ℤ)) = ext1 v i := by
  rw [ext1, dif_pos hi]; exact h ⟨i, hi⟩

lemma MatAt.nat {n m : ℕ} {μ : ℤ → ℝ} {b : ℤ} {Z : Matrix (Fin n) (Fin m) ℝ} (h : MatAt μ b Z)
    (i j : ℕ) (hi : i < n) (hj : j < m) : μ (b + ((i * m + j : ℕ) : ℤ)) = ext2 Z i j := by
  rw [ext2, dif_pos hi, dif_pos hj]; exact h ⟨i, hi⟩ ⟨j, hj⟩

lemma sum_range_ext {d : ℕ} (f : ℕ → ℝ) (g : Fin d → ℝ) (h : ∀ i : Fin d, f i.val = g i) :
    ∑ k ∈ Finset.range d, f k = ∑ i, g i := by
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => h i

/-! ### Correctness of the column loop and the squaring loop -/

variable {n m T R : ℕ}

/-- Lowest and highest address (exclusive) of the scratch block used by `rankStep`. -/
def scLo (n m T R : ℕ) : ℤ := -(R : ℤ) - (n * m : ℕ) - 3 * (m * m : ℕ) - 2 * m - n - T - 2
def scHi (n m R : ℕ) : ℤ := -(R : ℤ) - (n * m : ℕ)

/-- `t` agrees with `s` outside the scratch block. -/
def Outside (n m T R : ℕ) (μ ν : ℤ → ℝ) : Prop :=
  ∀ z, z < scLo n m T R ∨ scHi n m R ≤ z → ν z = μ z

lemma Outside.trans {μ ν ξ : ℤ → ℝ} (h : Outside n m T R μ ν) (h' : Outside n m T R ν ξ) :
    Outside n m T R μ ξ := fun z hz => (h' z hz).trans (h z hz)


lemma lay_mm {s : St} (h : Lay n m T R s) (I : ℤ → ℤ) (a b c d e f g i j k l o : ℕ) :
    Lay n m T R (eval I (mm a b c d e f g i j k l o) s) :=
  h.frame I _ (fun q hq => by fin_cases hq <;> rfl) ⟨rfl, rfl, rfl⟩

lemma lay_lin {s : St} (h : Lay n m T R s) (I : ℤ → ℤ) (a b c d e f g i : ℕ) :
    Lay n m T R (eval I (lin a b c d e f g i) s) :=
  h.frame I _ (fun q hq => by fin_cases hq <;> rfl) ⟨rfl, rfl, rfl⟩

/-- One squaring step. -/
lemma sq_val (I : ℤ → ℤ) (s : St) (lay : Lay n m T R s) (X : Matrix (Fin m) (Fin m) ℝ)
    (hX : MatAt s.m (s.p 12) X) :
    let t := eval I sqBody s
    MatAt t.m (s.p 12) (X * X) ∧ Outside n m T R s.m t.m ∧ Lay n m T R t := by
  intro t
  obtain ⟨MM, hMM⟩ : ∃ M, m * m = M := ⟨_, rfl⟩
  have e12 := lay.p12
  have e13 := lay.p13
  rw [hMM] at e12 e13
  obtain ⟨s1, h1⟩ : ∃ x, x = eval I (mm 2 2 2 12 2 9 12 2 9 13 2 9) s := ⟨_, rfl⟩
  have lay1 : Lay n m T R s1 := h1 ▸ lay_mm lay I _ _ _ _ _ _ _ _ _ _ _ _
  have v1 := mm_rm I 2 2 2 12 2 9 12 2 9 13 2 9 (by lia) s m m m lay.p2 lay.p2 lay.p2
    (s.p 13) 1 (Or.inl rfl)
    (by intro i _ j _; rw [lay.p2, lay.p9]; push_cast; ring)
    (fun i k => ext2 X i k) (fun k j => ext2 X k j)
    (by
      intro i hi k hk
      rw [← hX.nat i k hi hk, lay.p2, lay.p9]; congr 1; push_cast; ring)
    (by
      intro k hk j hj
      rw [← hX.nat k j hk hj, lay.p2, lay.p9]; congr 1; push_cast; ring)
    (by
      intro i hi k hk e he
      have a := idx_lt hi hk
      rw [hMM] at a he
      rw [lay.p2, lay.p9, e12, e13]
      push_cast; lia)
    (by
      intro k hk j hj e he
      have a := idx_lt hk hj
      rw [hMM] at a he
      rw [lay.p2, lay.p9, e12, e13]
      push_cast; lia)
  rw [← h1] at v1
  have p12 : s1.p 12 = s.p 12 := by rw [lay1.p12, lay.p12]
  have p13 : s1.p 13 = s.p 13 := by rw [lay1.p13, lay.p13]
  have W : ∀ i < m, ∀ j < m, s1.m (s.p 13 + ((i * m + j : ℕ) : ℤ))
      = ∑ k ∈ Finset.range m, ext2 X i k * ext2 X k j := by
    intro i hi j hj
    have := v1.1 i hi j hj
    rwa [one_mul] at this
  have O1 : Outside n m T R s.m s1.m := by
    intro z hz
    refine v1.2 z fun e he => ?_
    rw [hMM] at he
    unfold scLo scHi at hz
    rw [hMM] at hz
    rw [e13, one_mul]; lia
  have v2 := lin_rm I 5 13 9 13 9 12 9 15 (by lia) s1 MM (by rw [lay1.p5, hMM]) (s.p 12) 1
    (Or.inl rfl)
    (by intro i _; rw [lay1.p9, p12]; ring)
    (fun i => s1.m (s.p 13 + (i:ℤ))) (fun i => s1.m (s.p 13 + (i:ℤ)))
    (by intro i _; rw [p13, lay1.p9, mul_one])
    (by intro i _; rw [p13, lay1.p9, mul_one])
    (by
      intro i hi i' hi' _
      rw [p13, lay1.p9, e12, e13]; lia)
    (by
      intro i hi i' hi' _
      rw [p13, lay1.p9, e12, e13]; lia)
  have et : t = eval I (lin 5 13 9 13 9 12 9 15) s1 := by rw [h1]; rfl
  rw [← et] at v2
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have hlt := idx_lt i.isLt j.isLt
    rw [hMM] at hlt
    have a := v2.1 _ hlt
    rw [one_mul] at a
    rw [a, lay1.r15, zero_mul, add_zero, W i.val i.isLt j.val j.isLt, Matrix.mul_apply]
    exact sum_range_ext _ _ fun k => by rw [ext2_fin, ext2_fin]
  · refine O1.trans fun z hz => v2.2 z fun i hi => ?_
    unfold scLo scHi at hz
    rw [hMM] at hz
    rw [e12, one_mul]; lia
  · rw [et]; exact lay_lin lay1 I _ _ _ _ _ _ _ _

set_option maxHeartbeats 1000000 in
/-- One iteration of the column loop. -/
lemma col_val (I : ℤ → ℤ) (zr : ℕ) (hzr : zr < 42) (s : St) (lay : Lay n m T R s)
    (Z : Matrix (Fin n) (Fin m) ℝ) (zz : ℤ) (hzz : s.p zr = zz) (hzpos : scHi n m R ≤ zz)
    (hzw : ∀ st : Stmt, st = colBody zr → st.writesP zr = false)
    (hZ : MatAt s.m zz Z) (L j : ℕ) (hj : j < m) (hP : MatAt s.m (s.p 12) (pw Z L))
    (h55 : s.p 30 = s.p 12 + j) (hbv : VecAt s.m (s.p 15) (sel Z L j).2)
    (h18 : s.r 18 = (sel Z L j).1) :
    let t := eval I (colBody zr) s
    t.p 30 = s.p 12 + (j + 1 : ℕ) ∧ VecAt t.m (s.p 15) (sel Z L (j+1)).2 ∧
      t.r 18 = (sel Z L (j+1)).1 ∧ MatAt t.m (s.p 12) (pw Z L) ∧ Outside n m T R s.m t.m ∧
      Lay n m T R t := by
  intro t
  obtain ⟨MM, hMM⟩ : ∃ M, m * m = M := ⟨_, rfl⟩
  obtain ⟨NN, hNN⟩ : ∃ M, n * m = M := ⟨_, rfl⟩
  have e10 := lay.p10
  have e12 := lay.p12
  have e14 := lay.p14
  have e15 := lay.p15
  have e16 := lay.p16
  have e21 := lay.p21
  have e22 := lay.p22
  rw [hMM, hNN] at e12 e14 e15 e16 e21 e22
  rw [hNN] at e10
  have hz' : -(R:ℤ) - (NN:ℤ) ≤ zz := by
    have h := hzpos
    unfold scHi at h
    rwa [hNN] at h
  have lo : scLo n m T R = -(R : ℤ) - (NN : ℕ) - 3 * (MM : ℕ) - 2 * m - n - T - 2 := by
    unfold scLo; rw [hMM, hNN]
  have hi' : scHi n m R = -(R : ℤ) - (NN : ℕ) := by unfold scHi; rw [hNN]
  -- v := column j
  obtain ⟨s1, h1⟩ : ∃ x, x = eval I (lin 2 30 2 30 2 14 9 15) s := ⟨_, rfl⟩
  have lay1 : Lay n m T R s1 := h1 ▸ lay_lin lay I _ _ _ _ _ _ _ _
  have v1 := lin_rm I 2 30 2 30 2 14 9 15 (by lia) s m lay.p2 (s.p 14) 1 (Or.inl rfl)
    (by intro i _; rw [lay.p9]; ring)
    (fun i => ext1 (colv Z L ⟨j, hj⟩) i) (fun i => ext1 (colv Z L ⟨j, hj⟩) i)
    (by
      intro i hi
      rw [ext1, dif_pos hi, h55, lay.p2]
      have := hP ⟨i, hi⟩ ⟨j, hj⟩
      rw [colv, ← this]; congr 1; push_cast; ring)
    (by
      intro i hi
      rw [ext1, dif_pos hi, h55, lay.p2]
      have := hP ⟨i, hi⟩ ⟨j, hj⟩
      rw [colv, ← this]; congr 1; push_cast; ring)
    (by
      intro i hi i2 hi2 _
      have a := idx_lt hi2 hj
      rw [hMM] at a
      have e : s.p 30 + (i2:ℤ) * s.p 2 = s.p 12 + ((i2 * m + j : ℕ) : ℤ) := by
        rw [h55, lay.p2]; push_cast; ring
      rw [e, e12, e14]; lia)
    (by
      intro i hi i2 hi2 _
      have a := idx_lt hi2 hj
      rw [hMM] at a
      have e : s.p 30 + (i2:ℤ) * s.p 2 = s.p 12 + ((i2 * m + j : ℕ) : ℤ) := by
        rw [h55, lay.p2]; push_cast; ring
      rw [e, e12, e14]; lia)
  rw [← h1] at v1
  set v : Fin m → ℝ := colv Z L ⟨j, hj⟩ with hv
  have V1 : VecAt s1.m (s.p 14) v := by
    intro i
    have := v1.1 i.val i.isLt
    rw [one_mul] at this
    rw [this, lay.r15, zero_mul, add_zero, ext1_fin]
  have O1 : ∀ z, (z < s.p 14 ∨ s.p 14 + (m:ℤ) ≤ z) → s1.m z = s.m z := by
    intro z hz
    refine v1.2 z fun i hi => ?_
    rw [one_mul]; lia
  have Z1 : MatAt s1.m zz Z := by
    intro a b
    rw [O1 _ (Or.inr (by rw [e14]; lia))]; exact hZ a b
  have z1 : s1.p zr = zz := by
    rw [h1, eval_p I _ zr (by
      have h46 : ((46:ℕ) == zr) = false := regne _ _ hzr (by norm_num)
      have h48 : ((48:ℕ) == zr) = false := regne _ _ hzr (by norm_num)
      have h50 : ((50:ℕ) == zr) = false := regne _ _ hzr (by norm_num)
      have h42 : ((42:ℕ) == zr) = false := regne _ _ hzr (by norm_num)
      simp only [lin, linBody, Stmt.writesP, Op.writesP, h46, h48, h50, h42, Bool.or_self]), hzz]
  have zkeep : ∀ (a b c d e f g i j k l o : ℕ) (w : St),
      (eval I (mm a b c d e f g i j k l o) w).p zr = w.p zr := by
    intro a b c d e f g i j k l o w
    refine eval_p I _ zr ?_ w
    have h : ∀ x : ℕ, 42 ≤ x → (x == zr) = false := fun x hx => regne _ _ hzr hx
    simp [mm, mmOut, mmMid, mmInner, Stmt.writesP, Op.writesP, h]
  -- w := Z v
  obtain ⟨s2, h2⟩ : ∃ x, x = eval I (mm 1 9 2 zr 2 9 14 9 0 16 9 0) s1 := ⟨_, rfl⟩
  have lay2 : Lay n m T R s2 := h2 ▸ lay_mm lay1 I _ _ _ _ _ _ _ _ _ _ _ _
  have q14 : s1.p 14 = s.p 14 := by rw [lay1.p14, lay.p14]
  have q16 : s1.p 16 = s.p 16 := by rw [lay1.p16, lay.p16]
  have v2 := mm_rm I 1 9 2 zr 2 9 14 9 0 16 9 0 (by lia) s1 n 1 m lay1.p1
    (by rw [lay1.p9]; rfl) lay1.p2 (s.p 16) 1 (Or.inl rfl)
    (by
      intro a _ b hb
      have : b = 0 := by lia
      subst this
      rw [q16, lay1.p9, lay1.p0]; push_cast; ring)
    (fun a k => ext2 Z a k) (fun k _ => ext1 v k)
    (by
      intro a ha k hk
      rw [z1, lay1.p2, lay1.p9, ← Z1.nat a k ha hk]; congr 1; push_cast; ring)
    (by
      intro k hk b hb
      have : b = 0 := by lia
      subst this
      rw [q14, lay1.p9, lay1.p0, ← V1.nat k hk]; congr 1; push_cast; ring)
    (by
      intro a ha k hk e he
      have b := idx_lt ha hk
      rw [hNN] at b
      rw [mul_one] at he
      have e' : s1.p zr + (a:ℤ) * s1.p 2 + (k:ℤ) * s1.p 9 = zz + ((a * m + k : ℕ) : ℤ) := by
        rw [z1, lay1.p2, lay1.p9]; push_cast; ring
      rw [e', e16, one_mul]; lia)
    (by
      intro k hk b hb e he
      have : b = 0 := by lia
      subst this
      rw [mul_one] at he
      rw [q14, lay1.p9, lay1.p0, e14, e16, one_mul]; push_cast; lia)
  rw [← h2] at v2
  have W2 : VecAt s2.m (s.p 16) (mv Z v) := by
    intro a
    have := v2.1 a.val a.isLt 0 (by lia)
    rw [one_mul] at this
    have e : ((a.val * 1 + 0 : ℕ) : ℤ) = (a.val : ℤ) := by push_cast; ring
    rw [e] at this
    rw [this, mv]
    exact sum_range_ext _ _ fun k => by rw [ext2_fin, ext1_fin]
  have O2 : ∀ z, (z < s.p 16 ∨ s.p 16 + (n:ℤ) ≤ z) → s2.m z = s1.m z := by
    intro z hz
    refine v2.2 z fun e he => ?_
    rw [mul_one] at he
    rw [one_mul]; lia
  have V2 : VecAt s2.m (s.p 14) v := by
    intro a
    have := a.isLt
    rw [O2 _ (Or.inr (by rw [e14, e16]; lia))]; exact V1 a
  -- num := |w|²
  obtain ⟨s3, h3⟩ : ∃ x, x = eval I (mm 9 9 1 16 0 9 16 9 0 21 0 0) s2 := ⟨_, rfl⟩
  have lay3 : Lay n m T R s3 := h3 ▸ lay_mm lay2 I _ _ _ _ _ _ _ _ _ _ _ _
  have r16 : s2.p 16 = s.p 16 := by rw [lay2.p16, lay.p16]
  have r21 : s2.p 21 = s.p 21 := by rw [lay2.p21, lay.p21]
  have m3 := dot11 I 9 9 1 16 0 9 16 9 0 21 0 0 (by lia) (by lia) (by lia) (by lia)
    (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)
    s2 n lay2.p9 lay2.p9 (by rw [lay2.p1]; simp)
  rw [← h3] at m3
  have N3 : s3.m (s.p 21) = nsq (mv Z v) := by
    rw [m3, r21, Function.update_self, r16, nsq]
    refine sum_range_ext _ _ fun k => ?_
    rw [lay2.p9, mul_one, W2 k, sq]
  have O3 : ∀ z, z ≠ s.p 21 → s3.m z = s2.m z := by
    intro z hz
    rw [m3, r21, Function.update_of_ne hz]
  have V3 : VecAt s3.m (s.p 14) v := by
    intro a
    rw [O3 _ (by rw [e14, e21]; lia)]; exact V2 a
  -- den := |v|²
  obtain ⟨s4, h4⟩ : ∃ x, x = eval I (mm 9 9 2 14 0 9 14 9 0 22 0 0) s3 := ⟨_, rfl⟩
  have lay4 : Lay n m T R s4 := h4 ▸ lay_mm lay3 I _ _ _ _ _ _ _ _ _ _ _ _
  have t14 : s3.p 14 = s.p 14 := by rw [lay3.p14, lay.p14]
  have t22 : s3.p 22 = s.p 22 := by rw [lay3.p22, lay.p22]
  have m4 := dot11 I 9 9 2 14 0 9 14 9 0 22 0 0 (by lia) (by lia) (by lia) (by lia)
    (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)
    s3 m lay3.p9 lay3.p9 (by rw [lay3.p2]; simp)
  rw [← h4] at m4
  have D4 : s4.m (s.p 22) = nsq v := by
    rw [m4, t22, Function.update_self, t14, nsq]
    refine sum_range_ext _ _ fun k => ?_
    rw [lay3.p9, mul_one, V3 k, sq]
  have N4 : s4.m (s.p 21) = nsq (mv Z v) := by
    rw [m4, t22, Function.update_of_ne (by rw [e21, e22]; lia)]; exact N3
  have O4 : ∀ z, z ≠ s.p 22 → s4.m z = s3.m z := by
    intro z hz
    rw [m4, t22, Function.update_of_ne hz]
  -- everything so far outside the scratch block is untouched
  have O14 : Outside n m T R s.m s4.m := by
    intro z hz
    rw [lo, hi'] at hz
    rw [O4 z (by rw [e22]; lia), O3 z (by rw [e21]; lia), O2 z (by rw [e16]; lia),
      O1 z (by rw [e14]; lia)]
  have keepP : MatAt s4.m (s.p 12) (pw Z L) := by
    intro a b
    have c := idx_lt a.isLt b.isLt
    rw [hMM] at c
    rw [O4 _ (by rw [e12, e22]; lia), O3 _ (by rw [e12, e21]; lia),
      O2 _ (Or.inr (by rw [e12, e16]; lia)), O1 _ (Or.inr (by rw [e12, e14]; lia))]
    exact hP a b
  have keepV : VecAt s4.m (s.p 14) v := by
    intro a
    rw [O4 _ (by rw [e14, e22]; lia)]; exact V3 a
  have keepB : VecAt s4.m (s.p 15) (sel Z L j).2 := by
    intro a
    have := a.isLt
    rw [O4 _ (by rw [e15, e22]; lia), O3 _ (by rw [e15, e21]; lia),
      O2 _ (Or.inr (by rw [e15, e16]; lia)), O1 _ (Or.inl (by rw [e15, e14]; lia))]
    exact hbv a
  have reg18 : s4.r 18 = (sel Z L j).1 := by
    rw [h4, eval_r I _ 18 rfl, h3, eval_r I _ 18 rfl, h2, eval_r I _ 18 rfl, h1,
      eval_r I _ 18 rfl, h18]
  have p30_4 : s4.p 30 = s.p 30 := by
    rw [h4, eval_p I _ 30 rfl, h3, eval_p I _ 30 rfl, h2, eval_p I _ 30 rfl, h1,
      eval_p I _ 30 rfl]
  -- score and comparison
  obtain ⟨s5, h5⟩ : ∃ x, x = Op.exec I (.sub 22 21 18) (Op.exec I (.div 21 19 20)
    (Op.exec I (.load 20 22) (Op.exec I (.load 19 21) s4))) := ⟨_, rfl⟩
  have u22 : s4.p 22 = s.p 22 := by rw [lay4.p22, lay.p22]
  have u21 : s4.p 21 = s.p 21 := by rw [lay4.p21, lay.p21]
  have m5 : s5.m = s4.m := by rw [h5]; rfl
  have p5 : s5.p = s4.p := by rw [h5]; rfl
  have r21_5 : s5.r 21 = score Z v := by
    rw [h5]
    simp only [Op.exec, Function.update_apply]
    norm_num
    rw [u21, u22, N4, D4, score]
  have r22_5 : s5.r 22 = score Z v - (sel Z L j).1 := by
    have : s5.r 22 = s5.r 21 - s4.r 18 := by
      rw [h5]
      simp only [Op.exec, Function.update_apply]
      norm_num
    rw [this, r21_5, reg18]
  have r18_5 : s5.r 18 = (sel Z L j).1 := by
    rw [← reg18, h5]
    simp only [Op.exec, Function.update_apply]
    norm_num
  have lay5 : Lay n m T R s5 := by
    rw [h5]
    refine (((lay4.op I _ ?_ ?_).op I _ ?_ ?_).op I _ ?_ ?_).op I _ ?_ ?_
    all_goals first
      | exact ⟨rfl, rfl, rfl⟩
      | exact fun q hq => by fin_cases hq <;> rfl
  have sel_succ : sel Z L (j+1)
      = if 0 < score Z v - (sel Z L j).1 then (score Z v, v) else sel Z L j := by
    simp only [sel, dif_pos hj, ← hv]
  set body : Stmt := .op (.add 18 21 15) ;; lin 2 14 9 14 9 15 9 15 with hbody
  obtain ⟨s6, h6⟩ : ∃ x, x = eval I (.ifPos 22 body) s5 := ⟨_, rfl⟩
  have et : t = Op.exec I (.padd 30 30 9) s6 := by
    rw [h6, h5, h4, h3, h2, h1]; rfl
  have main6 : VecAt s6.m (s.p 15) (sel Z L (j+1)).2 ∧ s6.r 18 = (sel Z L (j+1)).1 ∧
      (∀ z, (z < s.p 15 ∨ s.p 15 + (m:ℤ) ≤ z) → s6.m z = s5.m z) ∧ Lay n m T R s6 ∧
      s6.p 30 = s5.p 30 := by
    by_cases hc : 0 < score Z v - (sel Z L j).1
    · have hc' : 0 < s5.r 22 := by rw [r22_5]; exact hc
      have e6 : s6 = eval I (lin 2 14 9 14 9 15 9 15) (Op.exec I (.add 18 21 15) s5) := by
        rw [h6]; simp only [eval, if_pos hc', hbody]
      obtain ⟨s7, h7⟩ : ∃ x, x = Op.exec I (.add 18 21 15) s5 := ⟨_, rfl⟩
      rw [← h7] at e6
      have lay7 : Lay n m T R s7 := by
        rw [h7]
        exact lay5.op I _ (fun q hq => by fin_cases hq <;> rfl) ⟨rfl, rfl, rfl⟩
      have m7 : s7.m = s5.m := by rw [h7]; rfl
      have r18_7 : s7.r 18 = score Z v := by
        rw [h7]
        simp only [Op.exec, Function.update_self]
        rw [r21_5, lay5.r15, add_zero]
      have w14 : s7.p 14 = s.p 14 := by rw [lay7.p14, lay.p14]
      have w15 : s7.p 15 = s.p 15 := by rw [lay7.p15, lay.p15]
      have V7 : VecAt s7.m (s.p 14) v := by rw [m7, m5]; exact keepV
      have v6 := lin_rm I 2 14 9 14 9 15 9 15 (by lia) s7 m lay7.p2 (s.p 15) 1 (Or.inl rfl)
        (by intro i _; rw [w15, lay7.p9]; ring)
        (fun i => ext1 v i) (fun i => ext1 v i)
        (by intro i hi; rw [w14, lay7.p9, mul_one, V7.nat i hi])
        (by intro i hi; rw [w14, lay7.p9, mul_one, V7.nat i hi])
        (by intro i hi i2 hi2 _; rw [w14, lay7.p9, e14, e15]; lia)
        (by intro i hi i2 hi2 _; rw [w14, lay7.p9, e14, e15]; lia)
      rw [← e6] at v6
      rw [sel_succ, if_pos hc]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro a
        have := v6.1 a.val a.isLt
        rw [one_mul] at this
        rw [this, lay7.r15, zero_mul, add_zero, ext1_fin]
      · rw [e6, eval_r I _ 18 rfl, r18_7]
      · intro z hz
        rw [← m7]
        refine v6.2 z fun i hi => ?_
        rw [one_mul]; lia
      · rw [e6]; exact lay_lin lay7 I _ _ _ _ _ _ _ _
      · rw [e6, eval_p I _ 30 rfl, h7]; rfl
    · have hc' : ¬ 0 < s5.r 22 := by rw [r22_5]; exact hc
      have e6 : s6 = s5 := by rw [h6]; simp only [eval, if_neg hc']
      rw [sel_succ, if_neg hc, e6]
      exact ⟨by rw [m5]; exact keepB, r18_5, fun _ _ => rfl, lay5, rfl⟩
  obtain ⟨V6, R6, O6, lay6, p6⟩ := main6
  have tm : t.m = s6.m := by rw [et]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [et]
    simp only [Op.exec, Function.update_self]
    rw [p6, p5, p30_4, h55, lay6.p9]; push_cast; ring
  · rw [tm]; exact V6
  · rw [et]; exact R6
  · intro a b
    have c := idx_lt a.isLt b.isLt
    rw [hMM] at c
    rw [tm, O6 _ (Or.inr (by rw [e12, e15]; lia)), m5]
    exact keepP a b
  · intro z hz
    have hz2 := hz
    rw [lo, hi'] at hz2
    rw [tm, O6 z (by rw [e15]; lia), m5]
    exact O14 z hz
  · rw [et]
    exact lay6.op I _ (fun q hq => by fin_cases hq <;> rfl) ⟨rfl, rfl, rfl⟩

end MatrixSenseRank.Testing.Supplement.Dev.Rec
end

section
/-! The whole rank-one routine: value and cost. -/

set_option autoImplicit false
open scoped BigOperators
open Matrix

namespace MatrixSenseRank.Testing.Supplement.Dev.Rec

variable {n m T R : ℕ}

/-- Value-only loop rule. -/
lemma loop_val {I : ℤ → ℤ} {i nn : ℕ} {body : Stmt} {s : St} (J : ℕ → St → Prop) (N : ℕ)
    (hN : (s.p nn - s.p i).toNat = N) (h0 : J 0 s)
    (hstep : ∀ k < N, ∀ t, J k t → J (k+1) (incP i (eval I body t))) :
    J N (eval I (.loop i nn body) s) := by
  have hJ : ∀ k, k ≤ N → J k ((fun t => incP i (eval I body t))^[k] s) := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply']
      exact hstep k (by lia) _ (ih (by lia))
  simp only [eval, hN]
  exact hJ N le_rfl

lemma noWrite {zr : ℕ} (hzr : zr < 42) : ∀ x : ℕ, 42 ≤ x → (x == zr) = false :=
  fun x hx => regne _ _ hzr hx

set_option maxHeartbeats 2000000 in
lemma rankStep_val (I : ℤ → ℤ) (zr : ℕ) (hzr : zr < 30) (s : St) (lay : Lay n m T R s)
    (Z : Matrix (Fin n) (Fin m) ℝ) (zz : ℤ) (hzz : s.p zr = zz) (hzpos : scHi n m R ≤ zz)
    (hZ : MatAt s.m zz Z) (L : ℕ) (hL : s.p 51 = L) :
    let t := eval I (rankStep zr) s
    VecAt t.m (s.p 15) (bestv Z L) ∧ VecAt t.m (s.p 16) (leftv Z L) ∧
      Outside n m T R s.m t.m ∧ Lay n m T R t ∧ t.p 51 = L := by
  intro t
  have hzr42 : zr < 42 := by lia
  have zkeep : ∀ (st : Stmt) (w : St), st.writesP zr = false → (eval I st w).p zr = w.p zr :=
    fun st w h => eval_p I st zr h w
  have wmm : ∀ a b c d e f g i j k l o : ℕ, (mm a b c d e f g i j k l o).writesP zr = false := by
    intro a b c d e f g i j k l o
    have h : ∀ x : ℕ, 42 ≤ x → (x == zr) = false := noWrite hzr42
    simp [mm, mmOut, mmMid, mmInner, Stmt.writesP, Op.writesP, h]
  have wlin : ∀ a b c d e f g i : ℕ, (lin a b c d e f g i).writesP zr = false := by
    intro a b c d e f g i
    have h : ∀ x : ℕ, 42 ≤ x → (x == zr) = false := noWrite hzr42
    simp [lin, linBody, Stmt.writesP, Op.writesP, h]
  have h30 : ((30:ℕ) == zr) = false := by simp only [beq_eq_false_iff_ne]; lia
  have wcol : (colBody zr).writesP zr = false := by
    have h : ∀ x : ℕ, 42 ≤ x → (x == zr) = false := noWrite hzr42
    simp only [colBody, Stmt.writesP, wmm, wlin, Op.writesP, h30, Bool.or_self]
  have wsq : sqBody.writesP zr = false := by
    simp only [sqBody, Stmt.writesP, wmm, wlin, Bool.or_self]
  obtain ⟨MM, hMM⟩ : ∃ M, m * m = M := ⟨_, rfl⟩
  obtain ⟨NN, hNN⟩ : ∃ M, n * m = M := ⟨_, rfl⟩
  have e10 := lay.p10
  have e11 := lay.p11
  have e12 := lay.p12
  have e14 := lay.p14
  have e15 := lay.p15
  have e16 := lay.p16
  have e22 := lay.p22
  rw [hMM, hNN] at e11 e12 e14 e15 e16 e22
  rw [hNN] at e10
  have hz' : -(R:ℤ) - (NN:ℤ) ≤ zz := by
    have h := hzpos
    unfold scHi at h
    rwa [hNN] at h
  have lo : scLo n m T R = -(R : ℤ) - (NN : ℕ) - 3 * (MM : ℕ) - 2 * m - n - T - 2 := by
    unfold scLo; rw [hMM, hNN]
  have hi' : scHi n m R = -(R : ℤ) - (NN : ℕ) := by unfold scHi; rw [hNN]
  have zsame : ∀ μ : ℤ → ℝ, Outside n m T R s.m μ → MatAt μ zz Z := by
    intro μ h a b
    rw [h _ (Or.inr (by rw [hi']; lia))]; exact hZ a b
  -- the Gram matrix
  obtain ⟨s1, h1⟩ : ∃ x, x = eval I (mm 2 2 1 zr 9 2 zr 2 9 11 2 9) s := ⟨_, rfl⟩
  have lay1 : Lay n m T R s1 := h1 ▸ lay_mm lay I _ _ _ _ _ _ _ _ _ _ _ _
  have v1 := mm_rm I 2 2 1 zr 9 2 zr 2 9 11 2 9 (by lia) s m m n lay.p2 lay.p2 lay.p1
    (s.p 11) 1 (Or.inl rfl)
    (by intro i _ j _; rw [lay.p2, lay.p9]; push_cast; ring)
    (fun i k => ext2 Z k i) (fun k j => ext2 Z k j)
    (by
      intro i hi k hk
      rw [hzz, ← hZ.nat k i hk hi, lay.p9, lay.p2]; congr 1; push_cast; ring)
    (by
      intro k hk j hj
      rw [hzz, ← hZ.nat k j hk hj, lay.p2, lay.p9]; congr 1; push_cast; ring)
    (by
      intro i hi k hk e he
      have a := idx_lt hk hi
      rw [hNN] at a
      rw [hMM] at he
      have e' : s.p zr + (i:ℤ) * s.p 9 + (k:ℤ) * s.p 2 = zz + ((k * m + i : ℕ) : ℤ) := by
        rw [hzz, lay.p2, lay.p9]; push_cast; ring
      rw [e', e11, one_mul]; lia)
    (by
      intro k hk j hj e he
      have a := idx_lt hk hj
      rw [hNN] at a
      rw [hMM] at he
      have e' : s.p zr + (k:ℤ) * s.p 2 + (j:ℤ) * s.p 9 = zz + ((k * m + j : ℕ) : ℤ) := by
        rw [hzz, lay.p2, lay.p9]; push_cast; ring
      rw [e', e11, one_mul]; lia)
  rw [← h1] at v1
  have M1 : MatAt s1.m (s.p 11) (gram Z) := by
    intro i j
    have := v1.1 i.val i.isLt j.val j.isLt
    rw [one_mul] at this
    rw [this, gram, Matrix.mul_apply]
    exact sum_range_ext _ _ fun k => by rw [ext2_fin, ext2_fin, Matrix.transpose_apply]
  have O1 : Outside n m T R s.m s1.m := by
    intro z hz
    rw [lo, hi'] at hz
    refine v1.2 z fun e he => ?_
    rw [hMM] at he
    rw [one_mul, e11]; lia
  -- P := M
  obtain ⟨s2, h2⟩ : ∃ x, x = eval I (lin 5 11 9 11 9 12 9 15) s1 := ⟨_, rfl⟩
  have lay2 : Lay n m T R s2 := h2 ▸ lay_lin lay1 I _ _ _ _ _ _ _ _
  have q11 : s1.p 11 = s.p 11 := by rw [lay1.p11, lay.p11]
  have q12 : s1.p 12 = s.p 12 := by rw [lay1.p12, lay.p12]
  have v2 := lin_rm I 5 11 9 11 9 12 9 15 (by lia) s1 MM (by rw [lay1.p5, hMM]) (s.p 12) 1
    (Or.inl rfl) (by intro i _; rw [q12, lay1.p9]; ring)
    (fun i => s1.m (s.p 11 + (i:ℤ))) (fun i => s1.m (s.p 11 + (i:ℤ)))
    (by intro i _; rw [q11, lay1.p9, mul_one]) (by intro i _; rw [q11, lay1.p9, mul_one])
    (by intro i hi i2 hi2 _; rw [q11, lay1.p9, e11, e12]; lia)
    (by intro i hi i2 hi2 _; rw [q11, lay1.p9, e11, e12]; lia)
  rw [← h2] at v2
  have P2 : MatAt s2.m (s.p 12) (gram Z) := by
    intro i j
    have c := idx_lt i.isLt j.isLt
    rw [hMM] at c
    have := v2.1 _ c
    rw [one_mul] at this
    rw [this, lay1.r15, zero_mul, add_zero]; exact M1 i j
  have O2 : Outside n m T R s.m s2.m := by
    refine O1.trans fun z hz => ?_
    rw [lo, hi'] at hz
    refine v2.2 z fun i hi => ?_
    rw [one_mul, e12]; lia
  have z2 : s2.p zr = zz := by
    rw [h2, zkeep _ _ (wlin _ _ _ _ _ _ _ _), h1, zkeep _ _ (wmm _ _ _ _ _ _ _ _ _ _ _ _), hzz]
  have L2 : s2.p 51 = L := by
    rw [h2, eval_p I _ 51 rfl, h1, eval_p I _ 51 rfl, hL]
  -- squarings
  obtain ⟨s2', h2'⟩ : ∃ x, x = Op.exec I (.pset 53 0) s2 := ⟨_, rfl⟩
  obtain ⟨s3, h3⟩ : ∃ x, x = eval I (.loop 53 51 sqBody) s2' := ⟨_, rfl⟩
  have sq := loop_val (I := I) (i := 53) (nn := 51) (body := sqBody) (s := s2')
    (fun k u => MatAt u.m (s.p 12) (gram Z ^ (2 ^ k)) ∧ Outside n m T R s.m u.m ∧
      Lay n m T R u ∧ u.p zr = zz ∧ u.p 51 = L) L
    (by
      have a : s2'.p 51 = L := by
        rw [h2']; simp only [Op.exec]; rw [Function.update_of_ne (by lia), L2]
      have b : s2'.p 53 = 0 := by rw [h2']; simp only [Op.exec, Function.update_self]
      rw [a, b, sub_zero, Int.toNat_natCast])
    (by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [h2', pow_zero, pow_one]; exact P2
      · rw [h2']; exact O2
      · rw [h2']; exact lay2.op I _ (fun q hq => by fin_cases hq <;> rfl) ⟨rfl, rfl, rfl⟩
      · rw [h2']; simp only [Op.exec]; rw [Function.update_of_ne (by lia), z2]
      · rw [h2']; simp only [Op.exec]; rw [Function.update_of_ne (by lia), L2])
    (by
      intro k _ u hu
      obtain ⟨u1, u2, u3, u4, u5⟩ := hu
      have e : u.p 12 = s.p 12 := by rw [u3.p12, lay.p12]
      have v := sq_val I u u3 (gram Z ^ (2 ^ k)) (by rw [e]; exact u1)
      obtain ⟨w1, w2, w3⟩ := v
      refine ⟨?_, u2.trans w2, ?_, ?_, ?_⟩
      · have : gram Z ^ (2 ^ (k+1)) = gram Z ^ (2 ^ k) * gram Z ^ (2 ^ k) := by
          rw [← pow_add, pow_succ, mul_two]
        rw [this, ← e]; exact w1
      · exact w3.frame I (.op (.pinc 53)) (fun q hq => by fin_cases hq <;> rfl) ⟨rfl, rfl, rfl⟩
      · simp only [incP]
        rw [Function.update_of_ne (by lia), zkeep _ _ wsq, u4]
      · simp only [incP]
        rw [Function.update_of_ne (by lia), eval_p I _ 51 rfl, u5])
  rw [← h3] at sq
  obtain ⟨P3, O3, lay3, z3, L3⟩ := sq
  -- best := 0
  obtain ⟨s4, h4⟩ : ∃ x, x = eval I (lin 2 15 9 15 9 15 9 17) s3 := ⟨_, rfl⟩
  have lay4 : Lay n m T R s4 := h4 ▸ lay_lin lay3 I _ _ _ _ _ _ _ _
  have t15 : s3.p 15 = s.p 15 := by rw [lay3.p15, lay.p15]
  have v4 := lin_rm I 2 15 9 15 9 15 9 17 (by lia) s3 m lay3.p2 (s.p 15) 1 (Or.inl rfl)
    (by intro i _; rw [t15, lay3.p9]; ring)
    (fun i => s3.m (s.p 15 + (i:ℤ))) (fun i => s3.m (s.p 15 + (i:ℤ)))
    (by intro i _; rw [t15, lay3.p9, mul_one]) (by intro i _; rw [t15, lay3.p9, mul_one])
    (by intro i hi i2 hi2 h; rw [t15, lay3.p9]; lia)
    (by intro i hi i2 hi2 h; rw [t15, lay3.p9]; lia)
  rw [← h4] at v4
  have B4 : VecAt s4.m (s.p 15) (0 : Fin m → ℝ) := by
    intro i
    have := v4.1 i.val i.isLt
    rw [one_mul] at this
    rw [this, lay3.r17, Pi.zero_apply]; ring
  have O4 : ∀ z, (z < s.p 15 ∨ s.p 15 + (m:ℤ) ≤ z) → s4.m z = s3.m z := by
    intro z hz
    refine v4.2 z fun i hi => ?_
    rw [one_mul]; lia
  obtain ⟨s5, h5⟩ : ∃ x, x = Op.exec I (.pcopy 30 12) (Op.exec I (.pset 54 0)
    (Op.exec I (.const 18 0) s4)) := ⟨_, rfl⟩
  have m5 : s5.m = s4.m := by rw [h5]; rfl
  have lay5 : Lay n m T R s5 := by
    rw [h5]
    refine ((lay4.op I _ ?_ ?_).op I _ ?_ ?_).op I _ ?_ ?_
    all_goals first
      | exact ⟨rfl, rfl, rfl⟩
      | exact fun q hq => by fin_cases hq <;> rfl
  have p5 : ∀ q, q ≠ 30 → q ≠ 54 → s5.p q = s4.p q := by
    intro q a b
    rw [h5]; simp only [Op.exec]
    rw [Function.update_of_ne a, Function.update_of_ne b]
  have z4 : s4.p zr = zz := by rw [h4, zkeep _ _ (wlin _ _ _ _ _ _ _ _), z3]
  have L4 : s4.p 51 = L := by rw [h4, eval_p I _ 51 rfl, L3]
  have O5 : Outside n m T R s.m s5.m := by
    intro z hz
    have hz2 := hz
    rw [lo, hi'] at hz2
    rw [m5, O4 z (by rw [e15]; lia)]; exact O3 z hz
  have P5 : MatAt s5.m (s.p 12) (pw Z L) := by
    intro a b
    have c := idx_lt a.isLt b.isLt
    rw [hMM] at c
    rw [m5, O4 _ (Or.inr (by rw [e12, e15]; lia))]; exact P3 a b
  obtain ⟨s6, h6⟩ : ∃ x, x = eval I (.loop 54 2 (colBody zr)) s5 := ⟨_, rfl⟩
  have cl := loop_val (I := I) (i := 54) (nn := 2) (body := colBody zr) (s := s5)
    (fun j u => u.p 30 = s.p 12 + (j:ℕ) ∧ VecAt u.m (s.p 15) (sel Z L j).2 ∧
      u.r 18 = (sel Z L j).1 ∧ MatAt u.m (s.p 12) (pw Z L) ∧ Outside n m T R s.m u.m ∧
      Lay n m T R u ∧ u.p zr = zz ∧ u.p 51 = L) m
    (by
      have a : s5.p 2 = m := lay5.p2
      have b : s5.p 54 = 0 := by
        rw [h5]; simp only [Op.exec]
        rw [Function.update_of_ne (by lia), Function.update_self]
      rw [a, b, sub_zero, Int.toNat_natCast])
    (by
      refine ⟨?_, ?_, ?_, P5, O5, lay5, ?_, ?_⟩
      · rw [h5]; simp only [Op.exec, Function.update_self, Nat.cast_zero, add_zero]
        rw [Function.update_of_ne (by lia), lay4.p12, lay.p12]
      · rw [m5]; exact B4
      · rw [h5]; simp [Op.exec, sel]
      · rw [p5 zr (by lia) (by lia), z4]
      · rw [p5 51 (by lia) (by lia), L4])
    (by
      intro j hj u hu
      obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩ := hu
      have e12' : u.p 12 = s.p 12 := by rw [u5.p12, lay.p12]
      have e15' : u.p 15 = s.p 15 := by rw [u5.p15, lay.p15]
      have v := col_val I zr hzr42 u u5 Z zz u6 hzpos (fun st h => h ▸ wcol) (zsame _ u4) L j hj
        (by rw [e12']; exact u3) (by rw [e12']; exact u0) (by rw [e15']; exact u1) u2
      obtain ⟨w1, w2, w3, w4, w5, w6⟩ := v
      refine ⟨?_, ?_, ?_, ?_, u4.trans w5, ?_, ?_, ?_⟩
      · simp only [incP]; rw [Function.update_of_ne (by lia), w1, e12']
      · rw [← e15']; exact w2
      · exact w3
      · rw [← e12']; exact w4
      · exact w6.frame I (.op (.pinc 54)) (fun q hq => by fin_cases hq <;> rfl) ⟨rfl, rfl, rfl⟩
      · simp only [incP]
        rw [Function.update_of_ne (by lia), zkeep _ _ wcol, u6]
      · simp only [incP]
        rw [Function.update_of_ne (by lia), eval_p I _ 51 rfl, u7])
  rw [← h6] at cl
  obtain ⟨-, B6, -, -, O6, lay6, z6, L6⟩ := cl
  change VecAt s6.m (s.p 15) (bestv Z L) at B6
  have Z6 := zsame _ O6
  -- w := Z bv, scaled
  obtain ⟨s7, h7⟩ : ∃ x, x = eval I (mm 1 9 2 zr 2 9 15 9 0 16 9 0) s6 := ⟨_, rfl⟩
  have lay7 : Lay n m T R s7 := h7 ▸ lay_mm lay6 I _ _ _ _ _ _ _ _ _ _ _ _
  have q15 : s6.p 15 = s.p 15 := by rw [lay6.p15, lay.p15]
  have q16 : s6.p 16 = s.p 16 := by rw [lay6.p16, lay.p16]
  have v7 := mm_rm I 1 9 2 zr 2 9 15 9 0 16 9 0 (by lia) s6 n 1 m lay6.p1
    (by rw [lay6.p9]; rfl) lay6.p2 (s.p 16) 1 (Or.inl rfl)
    (by
      intro a _ b hb
      have : b = 0 := by lia
      subst this
      rw [q16, lay6.p9, lay6.p0]; push_cast; ring)
    (fun a k => ext2 Z a k) (fun k _ => ext1 (bestv Z L) k)
    (by
      intro a ha k hk
      rw [z6, lay6.p2, lay6.p9, ← Z6.nat a k ha hk]; congr 1; push_cast; ring)
    (by
      intro k hk b hb
      have : b = 0 := by lia
      subst this
      rw [q15, lay6.p9, lay6.p0, ← B6.nat k hk]; congr 1; push_cast; ring)
    (by
      intro a ha k hk e he
      have b := idx_lt ha hk
      rw [hNN] at b
      rw [mul_one] at he
      have e' : s6.p zr + (a:ℤ) * s6.p 2 + (k:ℤ) * s6.p 9 = zz + ((a * m + k : ℕ) : ℤ) := by
        rw [z6, lay6.p2, lay6.p9]; push_cast; ring
      rw [e', e16, one_mul]; lia)
    (by
      intro k hk b hb e he
      have : b = 0 := by lia
      subst this
      rw [mul_one] at he
      rw [q15, lay6.p9, lay6.p0, e15, e16, one_mul]; push_cast; lia)
  rw [← h7] at v7
  have W7 : VecAt s7.m (s.p 16) (mv Z (bestv Z L)) := by
    intro a
    have := v7.1 a.val a.isLt 0 (by lia)
    rw [one_mul] at this
    have e : ((a.val * 1 + 0 : ℕ) : ℤ) = (a.val : ℤ) := by push_cast; ring
    rw [e] at this
    rw [this, mv]
    exact sum_range_ext _ _ fun k => by rw [ext2_fin, ext1_fin]
  have O7 : ∀ z, (z < s.p 16 ∨ s.p 16 + (n:ℤ) ≤ z) → s7.m z = s6.m z := by
    intro z hz
    refine v7.2 z fun e he => ?_
    rw [mul_one] at he
    rw [one_mul]; lia
  have B7 : VecAt s7.m (s.p 15) (bestv Z L) := by
    intro a
    have := a.isLt
    rw [O7 _ (Or.inr (by rw [e15, e16]; lia))]; exact B6 a
  obtain ⟨s8, h8⟩ : ∃ x, x = eval I (mm 9 9 2 15 0 9 15 9 0 22 0 0) s7 := ⟨_, rfl⟩
  have lay8 : Lay n m T R s8 := h8 ▸ lay_mm lay7 I _ _ _ _ _ _ _ _ _ _ _ _
  have r15' : s7.p 15 = s.p 15 := by rw [lay7.p15, lay.p15]
  have r22' : s7.p 22 = s.p 22 := by rw [lay7.p22, lay.p22]
  have m8 := dot11 I 9 9 2 15 0 9 15 9 0 22 0 0 (by lia) (by lia) (by lia) (by lia)
    (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)
    s7 m lay7.p9 lay7.p9 (by rw [lay7.p2]; simp)
  rw [← h8] at m8
  have D8 : s8.m (s.p 22) = nsq (bestv Z L) := by
    rw [m8, r22', Function.update_self, r15', nsq]
    refine sum_range_ext _ _ fun k => ?_
    rw [lay7.p9, mul_one, B7 k, sq]
  have O8 : ∀ z, z ≠ s.p 22 → s8.m z = s7.m z := by
    intro z hz
    rw [m8, r22', Function.update_of_ne hz]
  obtain ⟨s9, h9⟩ : ∃ x, x = Op.exec I (.sub 19 19 16) (Op.exec I (.div 19 19 20)
    (Op.exec I (.const 19 1) (Op.exec I (.load 20 22) s8))) := ⟨_, rfl⟩
  have m9 : s9.m = s8.m := by rw [h9]; rfl
  have p9' : s9.p = s8.p := by rw [h9]; rfl
  have lay9 : Lay n m T R s9 := by
    rw [h9]
    refine (((lay8.op I _ ?_ ?_).op I _ ?_ ?_).op I _ ?_ ?_).op I _ ?_ ?_
    all_goals first
      | exact ⟨rfl, rfl, rfl⟩
      | exact fun q hq => by fin_cases hq <;> rfl
  have r19 : s9.r 19 = (nsq (bestv Z L))⁻¹ - 1 := by
    have u22 : s8.p 22 = s.p 22 := by rw [lay8.p22, lay.p22]
    rw [h9]
    simp only [Op.exec, Function.update_apply]
    norm_num
    rw [u22, D8, lay8.r16]
  have q9_16 : s9.p 16 = s.p 16 := by rw [lay9.p16, lay.p16]
  have W9 : VecAt s9.m (s.p 16) (mv Z (bestv Z L)) := by
    intro a
    have := a.isLt
    rw [m9, O8 _ (by rw [e16, e22]; lia)]; exact W7 a
  obtain ⟨s10, h10⟩ : ∃ x, x = eval I (lin 1 16 9 16 9 16 9 19) s9 := ⟨_, rfl⟩
  have lay10 : Lay n m T R s10 := h10 ▸ lay_lin lay9 I _ _ _ _ _ _ _ _
  have v10 := lin_rm I 1 16 9 16 9 16 9 19 (by lia) s9 n lay9.p1 (s.p 16) 1 (Or.inl rfl)
    (by intro i _; rw [q9_16, lay9.p9]; ring)
    (fun i => ext1 (mv Z (bestv Z L)) i) (fun i => ext1 (mv Z (bestv Z L)) i)
    (by intro i hi; rw [q9_16, lay9.p9, mul_one, W9.nat i hi])
    (by intro i hi; rw [q9_16, lay9.p9, mul_one, W9.nat i hi])
    (by intro i hi i2 hi2 h; rw [q9_16, lay9.p9]; lia)
    (by intro i hi i2 hi2 h; rw [q9_16, lay9.p9]; lia)
  rw [← h10] at v10
  have et : t = s10 := by rw [h10, h9, h8, h7, h6, h5, h4, h3, h2', h2, h1]; rfl
  have O10 : ∀ z, (z < s.p 16 ∨ s.p 16 + (n:ℤ) ≤ z) → s10.m z = s9.m z := by
    intro z hz
    refine v10.2 z fun i hi => ?_
    rw [one_mul]; lia
  rw [et]
  refine ⟨?_, ?_, ?_, lay10, ?_⟩
  · intro a
    have := a.isLt
    rw [O10 _ (Or.inr (by rw [e15, e16]; lia)), m9, O8 _ (by rw [e15, e22]; lia)]
    exact B7 a
  · intro a
    have := v10.1 a.val a.isLt
    rw [one_mul] at this
    rw [this, ext1_fin, r19, leftv, Pi.smul_apply, smul_eq_mul]; ring
  · intro z hz
    have hz2 := hz
    rw [lo, hi'] at hz2
    rw [O10 z (by rw [e16]; lia), m9, O8 z (by rw [e22]; lia), O7 z (by rw [e16]; lia)]
    exact O6 z hz
  · rw [h10, eval_p I _ 51 rfl, p9', h8, eval_p I _ 51 rfl, h7, eval_p I _ 51 rfl, L6]

end MatrixSenseRank.Testing.Supplement.Dev.Rec
end

section
/-! The two programs: input layout, cost on all inputs, and value on legitimate inputs. -/

set_option autoImplicit false
open scoped BigOperators
open Matrix

namespace MatrixSenseRank.Testing.Supplement.Dev.Rec

/-! ### Cost combinators -/

structure Good (K Lb : ℕ) (s : St) : Prop where
  g1 : (s.p 1).toNat ≤ K
  g2 : (s.p 2).toNat ≤ K
  g3 : (s.p 3).toNat ≤ K
  g4 : (s.p 4).toNat ≤ K
  g5 : (s.p 5).toNat ≤ K
  g9 : (s.p 9).toNat ≤ K
  gL : (s.p 51).toNat ≤ Lb

def goodRegs : List ℕ := [1, 2, 3, 4, 5, 9, 51]

def CB (I : ℤ → ℤ) (K Lb : ℕ) (st : Stmt) (c : ℕ) : Prop :=
  (∀ q ∈ goodRegs, st.writesP q = false) ∧ ∀ s, Good K Lb s → cost I st s ≤ c

variable {I : ℤ → ℤ} {K Lb : ℕ}

lemma Good.keep {s : St} (h : Good K Lb s) (st : Stmt) (hw : ∀ q ∈ goodRegs, st.writesP q = false) :
    Good K Lb (eval I st s) := by
  have P : ∀ q ∈ goodRegs, (eval I st s).p q = s.p q := fun q hq => eval_p I st q (hw q hq) s
  exact ⟨by rw [P 1 (by decide)]; exact h.g1, by rw [P 2 (by decide)]; exact h.g2,
    by rw [P 3 (by decide)]; exact h.g3, by rw [P 4 (by decide)]; exact h.g4,
    by rw [P 5 (by decide)]; exact h.g5, by rw [P 9 (by decide)]; exact h.g9,
    by rw [P 51 (by decide)]; exact h.gL⟩

lemma CB.seq {a b : Stmt} {c d : ℕ} (ha : CB I K Lb a c) (hb : CB I K Lb b d) :
    CB I K Lb (a ;; b) (c + d) := by
  refine ⟨fun q hq => ?_, fun s hs => ?_⟩
  · simp only [Stmt.writesP, ha.1 q hq, hb.1 q hq, Bool.or_self]
  · exact Nat.add_le_add (ha.2 s hs) (hb.2 _ (hs.keep a ha.1))

lemma CB.mono {a : Stmt} {c d : ℕ} (ha : CB I K Lb a c) (h : c ≤ d) : CB I K Lb a d :=
  ⟨ha.1, fun s hs => (ha.2 s hs).trans h⟩

lemma CB.op (o : Op) (h : ∀ q ∈ goodRegs, o.writesP q = false) : CB I K Lb (.op o) 1 :=
  ⟨h, fun _ _ => le_rfl⟩

lemma regs_ge (x : ℕ) (hx : 18 ≤ x) (hx' : x ≠ 51) : ∀ q ∈ goodRegs, (x == q) = false := by
  intro q hq
  simp only [goodRegs, List.mem_cons, List.not_mem_nil, or_false] at hq
  simp only [beq_eq_false_iff_ne]
  lia

lemma mm_nw (a b c d e f g i j k l o : ℕ) : ∀ q ∈ goodRegs, (mm a b c d e f g i j k l o).writesP q = false := by
  intro q hq
  have h : ∀ x : ℕ, 18 ≤ x → x ≠ 51 → (x == q) = false := fun x a b => regs_ge x a b q hq
  simp only [mm, mmOut, mmMid, mmInner, Stmt.writesP, Op.writesP, h 42 (by lia) (by lia),
    h 43 (by lia) (by lia), h 44 (by lia) (by lia), h 45 (by lia) (by lia),
    h 46 (by lia) (by lia), h 47 (by lia) (by lia), h 48 (by lia) (by lia),
    h 49 (by lia) (by lia), h 50 (by lia) (by lia), Bool.or_self]

lemma lin_nw (a b c d e f g i : ℕ) : ∀ q ∈ goodRegs, (lin a b c d e f g i).writesP q = false := by
  intro q hq
  have h : ∀ x : ℕ, 18 ≤ x → x ≠ 51 → (x == q) = false := fun x a b => regs_ge x a b q hq
  simp only [lin, linBody, Stmt.writesP, Op.writesP, h 42 (by lia) (by lia),
    h 46 (by lia) (by lia), h 48 (by lia) (by lia), h 50 (by lia) (by lia),
    Bool.or_self]

lemma Good.dim {s : St} (h : Good K Lb s) {q : ℕ} (hq : q ∈ [1, 2, 3, 4, 5, 9]) :
    (s.p q).toNat ≤ K := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h.g1, h.g2, h.g3, h.g4, h.g5, h.g9]

lemma CB.mm (hK : 1 ≤ K) (dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj : ℕ)
    (hI : dI ∈ [1, 2, 3, 4, 5, 9]) (hJ : dJ ∈ [1, 2, 3, 4, 5, 9]) (hK' : dK ∈ [1, 2, 3, 4, 5, 9]) :
    CB I K Lb (mm dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj) (33 * K ^ 3) := by
  have small : ∀ q ∈ [1, 2, 3, 4, 5, 9], q < 42 := by decide
  refine ⟨mm_nw _ _ _ _ _ _ _ _ _ _ _ _, fun s hs => ?_⟩
  refine (mm_cost I dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj (small _ hI) (small _ hJ)
    (small _ hK') s K K K (hs.dim hI) (hs.dim hJ) (hs.dim hK')).trans ?_
  have h1 : K ≤ K ^ 3 := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ 3 := Nat.pow_le_pow_right hK (by lia)
  have h2 : K ^ 2 ≤ K ^ 3 := Nat.pow_le_pow_right hK (by lia)
  have e : K * (K * (K * 9 + 11) + 9) + 4 = 9 * K ^ 3 + 11 * K ^ 2 + 9 * K + 4 := by ring
  rw [e]
  lia

lemma CB.lin (hK : 1 ≤ K) (dI a0 sa b0 sb c0 sc α : ℕ) (hI : dI ∈ [1, 2, 3, 4, 5, 9]) :
    CB I K Lb (lin dI a0 sa b0 sb c0 sc α) (16 * K) := by
  have small : ∀ q ∈ [1, 2, 3, 4, 5, 9], q < 42 := by decide
  refine ⟨lin_nw _ _ _ _ _ _ _ _, fun s hs => ?_⟩
  refine (lin_cost I dI a0 sa b0 sb c0 sc α (small _ hI) s K (hs.dim hI)).trans ?_
  lia

/-- `p[i] := 0; while p[i] < p[nn] do body`. -/
lemma CB.loop {i nn : ℕ} {body : Stmt} {c N : ℕ} (hb : CB I K Lb body c)
    (hi : ∀ q ∈ goodRegs, (i == q) = false) (hin : i ≠ nn) (hbi : body.writesP i = false)
    (hbn : body.writesP nn = false) (hN : ∀ s, Good K Lb s → (s.p nn).toNat ≤ N) :
    CB I K Lb (.op (.pset i 0) ;; .loop i nn body) (N * (c + 3) + 2) := by
  refine ⟨fun q hq => ?_, fun s hs => ?_⟩
  · simp only [Stmt.writesP, Op.writesP, hi q hq, hb.1 q hq, Bool.or_self]
  have hs' : Good K Lb (Op.exec I (.pset i 0) s) := hs.keep (I := I) (.op (.pset i 0)) hi
  set s' := Op.exec I (.pset i 0) s with hs'e
  have e0 : s'.p i = 0 := by simp only [hs'e, Op.exec, Function.update_self]
  have en : s'.p nn = s.p nn := by
    simp only [hs'e, Op.exec, Function.update_of_ne (Ne.symm hin)]
  have h := cost_loop_le (I := I) (i := i) (n := nn) (body := body) (s := s')
    (fun t => Good K Lb t ∧ t.p nn = s.p nn ∧ 0 ≤ t.p i) c ⟨hs', en, le_of_eq e0.symm⟩ (by
      intro t ht
      refine ⟨⟨?_, ?_, ?_⟩, hb.2 t ht.1⟩
      · have : incP i (eval I body t) = eval I (body ;; .op (.pinc i)) t := rfl
        rw [this]
        refine ht.1.keep _ fun q hq => ?_
        simp only [Stmt.writesP, Op.writesP, hb.1 q hq, hi q hq, Bool.or_self]
      · simp only [incP]
        rw [Function.update_of_ne (Ne.symm hin), eval_p I body nn hbn]
        exact ht.2.1
      · simp only [incP]
        rw [Function.update_self, eval_p I body i hbi]
        have := ht.2.2
        lia)
  have hn := hN s hs
  have : (s'.p nn - s'.p i).toNat ≤ N := by
    rw [en, e0, sub_zero]; exact hn
  have h2 := h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (c + 3) this) 1)
  change 1 + cost I (.loop i nn body) s' ≤ _
  lia

lemma CB.ifPos {x : ℕ} {body : Stmt} {c : ℕ} (hb : CB I K Lb body c) :
    CB I K Lb (.ifPos x body) (c + 1) := by
  refine ⟨hb.1, fun s hs => ?_⟩
  simp only [cost]
  split
  · exact Nat.add_le_add_right (hb.2 s hs) 1
  · lia

set_option maxHeartbeats 1000000 in
lemma rank_cost (hK : 1 ≤ K) (zr : ℕ) : CB I K Lb (rankStep zr) (400 * K ^ 4 * (Lb + 1)) := by
  have nw : ∀ x : ℕ, 18 ≤ x → x ≠ 51 → ∀ q ∈ goodRegs, (x == q) = false := regs_ge
  have M : ∀ dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj : ℕ,
      dI ∈ [1, 2, 3, 4, 5, 9] → dJ ∈ [1, 2, 3, 4, 5, 9] → dK ∈ [1, 2, 3, 4, 5, 9] →
      CB I K Lb (mm dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj) (33 * K ^ 3) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ a b c => CB.mm hK _ _ _ _ _ _ _ _ _ _ _ _ a b c
  have Li : ∀ dI a0 sa b0 sb c0 sc α : ℕ, dI ∈ [1, 2, 3, 4, 5, 9] →
      CB I K Lb (lin dI a0 sa b0 sb c0 sc α) (16 * K) := fun _ _ _ _ _ _ _ _ a => CB.lin hK _ _ _ _ _ _ _ _ a
  have sq : CB I K Lb sqBody (33 * K ^ 3 + 16 * K) :=
    (M _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)).seq
      (Li _ _ _ _ _ _ _ _ (by decide))
  have sqL : CB I K Lb (.op (.pset 53 0) ;; .loop 53 51 sqBody)
      (Lb * (33 * K ^ 3 + 16 * K + 3) + 2) :=
    CB.loop sq (nw 53 (by lia) (by lia)) (by lia) rfl rfl (fun s hs => hs.gL)
  have op1 : ∀ o : Op, (∀ q ∈ goodRegs, o.writesP q = false) → CB I K Lb (.op o) 1 :=
    fun o h => CB.op o h
  have wr : ∀ q ∈ goodRegs, (Op.const 0 0).writesP q = false := fun _ _ => rfl
  have col : CB I K Lb (colBody zr) (16 * K + (33 * K ^ 3 + (33 * K ^ 3 + (33 * K ^ 3 +
      (1 + (1 + (1 + (1 + ((1 + 16 * K + 1) + 1))))))))) := by
    refine (Li _ _ _ _ _ _ _ _ (by decide)).seq
      ((M _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)).seq
      ((M _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)).seq
      ((M _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)).seq
      ((op1 (.load 19 21) (fun _ _ => rfl)).seq
      ((op1 (.load 20 22) (fun _ _ => rfl)).seq
      ((op1 (.div 21 19 20) (fun _ _ => rfl)).seq
      ((op1 (.sub 22 21 18) (fun _ _ => rfl)).seq
      ((CB.ifPos ((op1 (.add 18 21 15) (fun _ _ => rfl)).seq
        (Li _ _ _ _ _ _ _ _ (by decide)))).seq
      (op1 (.padd 30 30 9) (fun q hq => nw 30 (by lia) (by lia) q hq))))))))))
  have w30 : (colBody zr).writesP 54 = false ∧ (colBody zr).writesP 2 = false := ⟨rfl, rfl⟩
  have colL : CB I K Lb (.op (.pset 54 0) ;; .loop 54 2 (colBody zr))
      (K * ((16 * K + (33 * K ^ 3 + (33 * K ^ 3 + (33 * K ^ 3 +
        (1 + (1 + (1 + (1 + ((1 + 16 * K + 1) + 1))))))))) + 3) + 2) :=
    CB.loop col (nw 54 (by lia) (by lia)) (by lia) w30.1 w30.2 (fun s hs => hs.g2)
  have h1 : 1 ≤ K ^ 4 := Nat.one_le_pow _ _ hK
  have h2 : K ≤ K ^ 4 := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ 4 := Nat.pow_le_pow_right hK (by lia)
  have h3 : K ^ 2 ≤ K ^ 4 := Nat.pow_le_pow_right hK (by lia)
  have h4 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right hK (by lia)
  have h5 : K ≤ K ^ 3 := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ 3 := Nat.pow_le_pow_right hK (by lia)
  -- assemble, splitting the two loops off their initialisation
  refine ⟨fun q hq => ?_, fun s hs => ?_⟩
  · have a := (M 2 2 1 zr 9 2 zr 2 9 11 2 9 (by decide) (by decide) (by decide)).1 q hq
    have b := lin_nw 5 11 9 11 9 12 9 15 q hq
    have c := sqL.1 q hq
    have d := lin_nw 2 15 9 15 9 15 9 17 q hq
    have e := colL.1 q hq
    have f := mm_nw 1 9 2 zr 2 9 15 9 0 16 9 0 q hq
    have g := mm_nw 9 9 2 15 0 9 15 9 0 22 0 0 q hq
    have h := lin_nw 1 16 9 16 9 16 9 19 q hq
    simp only [Stmt.writesP, Bool.or_eq_false_iff] at c e
    have i := nw 30 (by lia) (by lia) q hq
    simp only [rankStep, Stmt.writesP, a, b, c.1, c.2, d, e.1, e.2, f, g, h, i, Op.writesP,
      Bool.or_self]
  have m1 := M 2 2 1 zr 9 2 zr 2 9 11 2 9 (by decide) (by decide) (by decide)
  have l1 := Li 5 11 9 11 9 12 9 15 (by decide)
  have l2 := Li 2 15 9 15 9 15 9 17 (by decide)
  have m2 := M 1 9 2 zr 2 9 15 9 0 16 9 0 (by decide) (by decide) (by decide)
  have m3 := M 9 9 2 15 0 9 15 9 0 22 0 0 (by decide) (by decide) (by decide)
  have l3 := Li 1 16 9 16 9 16 9 19 (by decide)
  have c1 := m1.2 s hs
  have s1 := hs.keep (I := I) _ m1.1
  set t1 := eval I (mm 2 2 1 zr 9 2 zr 2 9 11 2 9) s with ht1
  have c2 := l1.2 t1 s1
  have s2 := s1.keep (I := I) _ l1.1
  set t2 := eval I (lin 5 11 9 11 9 12 9 15) t1 with ht2
  have c3 := sqL.2 t2 s2
  have s3 := s2.keep (I := I) _ sqL.1
  set t3 := eval I (.op (.pset 53 0) ;; .loop 53 51 sqBody) t2 with ht3
  have c4 := l2.2 t3 s3
  have s4 := s3.keep (I := I) _ l2.1
  set t4 := eval I (lin 2 15 9 15 9 15 9 17) t3 with ht4
  set t5 := Op.exec I (.const 18 0) t4 with ht5
  have s5 : Good K Lb t5 := s4.keep (I := I) (.op (.const 18 0)) (fun _ _ => rfl)
  -- the column loop, whose initialisation also sets the column pointer
  set t6 := Op.exec I (.pset 54 0) t5 with ht6
  have s6 : Good K Lb t6 := s5.keep (I := I) (.op (.pset 54 0)) (nw 54 (by lia) (by lia))
  set t7 := Op.exec I (.pcopy 30 12) t6 with ht7
  have s7 : Good K Lb t7 := s6.keep (I := I) (.op (.pcopy 30 12)) (nw 30 (by lia) (by lia))
  have e754 : t7.p 54 = 0 := by
    simp only [ht7, ht6, Op.exec]
    rw [Function.update_of_ne (by lia), Function.update_self]
  have c6 : cost I (.loop 54 2 (colBody zr)) t7 ≤ K * ((16 * K + (33 * K ^ 3 + (33 * K ^ 3 +
      (33 * K ^ 3 + (1 + (1 + (1 + (1 + ((1 + 16 * K + 1) + 1))))))))) + 3) + 1 := by
    have h := cost_loop_le (I := I) (i := 54) (n := 2) (body := colBody zr) (s := t7)
      (fun t => Good K Lb t ∧ t.p 2 = t7.p 2 ∧ 0 ≤ t.p 54) _ ⟨s7, rfl, le_of_eq e754.symm⟩ (by
        intro t ht
        refine ⟨⟨?_, ?_, ?_⟩, col.2 t ht.1⟩
        · have : incP 54 (eval I (colBody zr) t) = eval I (colBody zr ;; .op (.pinc 54)) t := rfl
          rw [this]
          refine ht.1.keep _ fun q hq => ?_
          simp only [Stmt.writesP, Op.writesP, col.1 q hq, nw 54 (by lia) (by lia) q hq,
            Bool.or_self]
        · simp only [incP]
          rw [Function.update_of_ne (by lia), eval_p I _ 2 w30.2]
          exact ht.2.1
        · simp only [incP]
          rw [Function.update_self, eval_p I _ 54 w30.1]
          have := ht.2.2
          lia)
    refine h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) 1)
    rw [e754, sub_zero]; exact s7.g2
  have w7 : ∀ q ∈ goodRegs, (Stmt.loop 54 2 (colBody zr)).writesP q = false := by
    intro q hq
    simp only [Stmt.writesP, col.1 q hq, nw 54 (by lia) (by lia) q hq, Bool.or_self]
  have s8 := s7.keep (I := I) _ w7
  set t8 := eval I (.loop 54 2 (colBody zr)) t7 with ht8
  have c7 := m2.2 t8 s8
  have s9 := s8.keep (I := I) _ m2.1
  set t9 := eval I (Rec.mm 1 9 2 zr 2 9 15 9 0 16 9 0) t8 with ht9
  have c8 := m3.2 t9 s9
  have s10 := s9.keep (I := I) _ m3.1
  set t10 := eval I (Rec.mm 9 9 2 15 0 9 15 9 0 22 0 0) t9 with ht10
  set t11 := Op.exec I (.sub 19 19 16) (Op.exec I (.div 19 19 20)
    (Op.exec I (.const 19 1) (Op.exec I (.load 20 22) t10))) with ht11
  have s11 : Good K Lb t11 := by
    have : t11 = eval I (.op (.load 20 22) ;; .op (.const 19 1) ;; .op (.div 19 19 20) ;;
        .op (.sub 19 19 16)) t10 := rfl
    rw [this]
    exact s10.keep _ (fun _ _ => rfl)
  have c9 := l3.2 t11 s11
  have total : cost I (rankStep zr) s
      = cost I (Rec.mm 2 2 1 zr 9 2 zr 2 9 11 2 9) s + (cost I (Rec.lin 5 11 9 11 9 12 9 15) t1 +
        (1 + (cost I (.loop 53 51 sqBody) (Op.exec I (.pset 53 0) t2) +
        (cost I (Rec.lin 2 15 9 15 9 15 9 17) t3 + (1 + (1 + (1 +
        (cost I (.loop 54 2 (colBody zr)) t7 + (cost I (Rec.mm 1 9 2 zr 2 9 15 9 0 16 9 0) t8 +
        (cost I (Rec.mm 9 9 2 15 0 9 15 9 0 22 0 0) t9 + (1 + (1 + (1 + (1 +
        cost I (Rec.lin 1 16 9 16 9 16 9 19) t11)))))))))))))) := by
    rfl
  have c3' : 1 + cost I (.loop 53 51 sqBody) (Op.exec I (.pset 53 0) t2)
      ≤ Lb * (33 * K ^ 3 + 16 * K + 3) + 2 := c3
  have b1 : Lb * (33 * K ^ 3 + 16 * K + 3) ≤ Lb * (52 * K ^ 4) :=
    Nat.mul_le_mul_left _ (by lia)
  have b2 : K * ((16 * K + (33 * K ^ 3 + (33 * K ^ 3 + (33 * K ^ 3 +
      (1 + (1 + (1 + (1 + ((1 + 16 * K + 1) + 1))))))))) + 3) ≤ 145 * K ^ 4 := by
    have : (16 * K + (33 * K ^ 3 + (33 * K ^ 3 + (33 * K ^ 3 +
        (1 + (1 + (1 + (1 + ((1 + 16 * K + 1) + 1))))))))) + 3 ≤ 145 * K ^ 3 := by
      have : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ hK
      lia
    calc K * _ ≤ K * (145 * K ^ 3) := Nat.mul_le_mul_left _ this
      _ = 145 * K ^ 4 := by ring
  have goal : 400 * K ^ 4 * (Lb + 1) = Lb * (52 * K ^ 4) + 348 * (K ^ 4 * Lb) + 400 * K ^ 4 := by
    ring
  rw [total, goal]
  lia

end MatrixSenseRank.Testing.Supplement.Dev.Rec
end

section
/-! The recovery program `PS` and the truncation program `QS`. -/

set_option autoImplicit false
open scoped BigOperators
open Matrix MeasureTheory

namespace MatrixSenseRank.Testing.Supplement.Dev.Rec

def preambleP : Stmt :=
  .op (.preal 4 3) ;; .op (.const 5 1) ;; .op (.div 5 5 4) ;; mm 9 9 3 19 0 6 19 6 0 24 0 0 ;;
  .op (.load 6 24) ;; .op (.mul 6 6 5) ;; .op (.pset 56 0) ;; .op (.load 7 56) ;; .op (.mul 7 7 7) ;;
  .op (.pset 56 1) ;; .op (.load 8 56) ;; .op (.mul 8 8 8) ;; .op (.pset 56 2) ;; .op (.load 9 56) ;;
  .op (.add 6 6 7) ;; .op (.add 6 6 8) ;; .op (.const 10 16) ;; .op (.mul 6 6 10) ;;
  .op (.preal 11 2) ;; .op (.const 12 131072) ;; .op (.mul 12 12 11) ;; .op (.mul 12 12 6) ;;
  .op (.mul 12 12 6) ;; .op (.mul 9 9 9) ;; .op (.mul 9 9 9) ;; .op (.mul 12 12 9)

def iterBody : Stmt :=
  mm 3 9 4 18 6 9 20 8 0 17 9 0 ;; lin 3 19 6 17 9 17 9 17 ;; mm 4 9 3 18 9 6 17 9 0 10 9 0 ;;
  lin 4 20 8 10 9 10 9 5 ;; rankStep 10 ;; mm 1 2 9 16 9 0 15 0 9 20 7 8

def PS : Stmt :=
  setupDims ;; .op (.pcopy 57 4) ;; setupBases ;; preambleP ;; .dbl 13 12 14 51 ;;
  (.op (.pset 52 0) ;; .loop 52 51 iterBody)

def preambleQ : Stmt :=
  .op (.psub 25 8 1) ;; .op (.pset 23 2) ;; mm 9 9 4 23 0 9 23 9 0 24 0 0 ;; .op (.load 6 24) ;;
  .op (.pset 56 1) ;; .op (.load 9 56) ;; .op (.preal 11 2) ;; .op (.add 11 11 11) ;;
  .op (.add 6 6 16) ;; .op (.mul 6 6 6) ;; .op (.mul 9 9 9) ;; .op (.mul 9 9 9) ;;
  .op (.mul 6 6 9) ;; .op (.mul 6 6 11) ;; .op (.add 12 6 11)

def QS : Stmt :=
  setupDims ;; .op (.padd 57 1 2) ;; setupBases ;; preambleQ ;; .dbl 13 12 14 51 ;;
  rankStep 23 ;; lin 1 16 9 16 9 20 8 15 ;; lin 2 15 9 15 9 25 8 15

/-! ### Well-formedness -/

lemma rank_wf (zr : ℕ) : (rankStep zr).WF := by
  have a : ∀ dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj : ℕ, dI < 42 → dJ < 42 → dK < 42 →
      (mm dI dJ dK a0 sai sak b0 sbk sbj c0 sci scj).WF :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ x y z => mm_wf _ _ _ _ _ _ _ _ _ _ _ _ x y z
  have b : ∀ dI a0 sa b0 sb c0 sc α : ℕ, dI < 42 → (lin dI a0 sa b0 sb c0 sc α).WF :=
    fun _ _ _ _ _ _ _ _ x => lin_wf _ _ _ _ _ _ _ _ x
  have sqw : sqBody.WF := ⟨a _ _ _ _ _ _ _ _ _ _ _ _ (by lia) (by lia) (by lia),
    b _ _ _ _ _ _ _ _ (by lia)⟩
  have colw : (colBody zr).WF :=
    ⟨b _ _ _ _ _ _ _ _ (by lia), a _ _ _ _ _ _ _ _ _ _ _ _ (by lia) (by lia) (by lia),
      a _ _ _ _ _ _ _ _ _ _ _ _ (by lia) (by lia) (by lia),
      a _ _ _ _ _ _ _ _ _ _ _ _ (by lia) (by lia) (by lia),
      trivial, trivial, trivial, trivial, ⟨trivial, b _ _ _ _ _ _ _ _ (by lia)⟩, trivial⟩
  have l1 : (Stmt.loop 53 51 sqBody).WF := ⟨by lia, rfl, rfl, sqw⟩
  have l2 : (Stmt.loop 54 2 (colBody zr)).WF := ⟨by lia, rfl, rfl, colw⟩
  exact ⟨a _ _ _ _ _ _ _ _ _ _ _ _ (by lia) (by lia) (by lia),
    b _ _ _ _ _ _ _ _ (by lia), trivial, l1, b _ _ _ _ _ _ _ _ (by lia), trivial, trivial,
    trivial, l2, a _ _ _ _ _ _ _ _ _ _ _ _ (by lia) (by lia) (by lia),
    a _ _ _ _ _ _ _ _ _ _ _ _ (by lia) (by lia) (by lia), trivial, trivial, trivial,
    trivial, b _ _ _ _ _ _ _ _ (by lia)⟩

lemma setupDims_wf : setupDims.WF := by
  simp only [setupDims, Stmt.WF, Stmt.writesP, Op.writesP, true_and, and_true]
  decide

lemma setupBases_wf : setupBases.WF := by
  simp only [setupBases, Stmt.WF, and_self]

lemma iter_wf : iterBody.WF :=
  ⟨mm_wf _ _ _ _ _ _ _ _ _ _ _ _ (by lia) (by lia) (by lia), lin_wf _ _ _ _ _ _ _ _ (by lia),
    mm_wf _ _ _ _ _ _ _ _ _ _ _ _ (by lia) (by lia) (by lia),
    lin_wf _ _ _ _ _ _ _ _ (by lia), rank_wf _,
    mm_wf _ _ _ _ _ _ _ _ _ _ _ _ (by lia) (by lia) (by lia)⟩

lemma iter_nw (q : ℕ) (hq : q = 52 ∨ q = 51) : iterBody.writesP q = false := by
  rcases hq with rfl | rfl <;> rfl

lemma PS_wf : PS.WF := by
  have pre : preambleP.WF := by
    have := mm_wf 9 9 3 19 0 6 19 6 0 24 0 0 (by lia) (by lia) (by lia)
    simp only [preambleP, Stmt.WF, this, and_self]
  have d : (Stmt.dbl 13 12 14 51).WF := ⟨by lia, by lia, by lia⟩
  have l : (Stmt.loop 52 51 iterBody).WF :=
    ⟨by lia, iter_nw _ (Or.inl rfl), iter_nw _ (Or.inr rfl), iter_wf⟩
  exact ⟨setupDims_wf, trivial, setupBases_wf, pre, d, trivial, l⟩

lemma QS_wf : QS.WF := by
  have pre : preambleQ.WF := by
    have := mm_wf 9 9 4 23 0 9 23 9 0 24 0 0 (by lia) (by lia) (by lia)
    simp only [preambleQ, Stmt.WF, this, and_self]
  have d : (Stmt.dbl 13 12 14 51).WF := ⟨by lia, by lia, by lia⟩
  exact ⟨setupDims_wf, trivial, setupBases_wf, pre, d, rank_wf _, lin_wf _ _ _ _ _ _ _ _ (by lia),
    lin_wf _ _ _ _ _ _ _ _ (by lia)⟩

/-! ### Setup -/

lemma setupDims_val (I : ℤ → ℤ) (s : St) (h0 : s.p 0 = 0) :
    let t := eval I setupDims s
    t.p 1 = I 0 ∧ t.p 2 = I 1 ∧ t.p 3 = I 2 ∧ t.p 9 = 1 ∧ t.p 8 = -1 ∧
      t.p 4 = ((I 0).toNat : ℤ) * I 1 ∧ t.p 5 = ((I 1).toNat : ℤ) * I 1 ∧
      t.p 6 = ((I 0).toNat : ℤ) * I 1 + 1 ∧ t.p 7 = -(I 1) ∧ t.p 0 = 0 ∧ t.m = s.m := by
  intro t
  obtain ⟨a, ha⟩ : ∃ a, a = eval I (.op (.pset 56 0) ;; .op (.iload 1 56) ;; .op (.pset 56 1) ;;
    .op (.iload 2 56) ;; .op (.pset 56 2) ;; .op (.iload 3 56) ;; .op (.pset 9 1) ;;
    .op (.pset 8 (-1)) ;; .op (.pset 4 0) ;; .op (.pset 56 0)) s := ⟨_, rfl⟩
  have a1 : a.p 1 = I 0 ∧ a.p 2 = I 1 ∧ a.p 3 = I 2 ∧ a.p 9 = 1 ∧ a.p 8 = -1 ∧ a.p 4 = 0 ∧
      a.p 56 = 0 ∧ a.p 0 = 0 ∧ a.m = s.m := by
    rw [ha]
    simp [eval, Op.exec, Function.update_apply, h0]
  obtain ⟨b, hb⟩ : ∃ b, b = eval I (.loop 56 1 (.op (.padd 4 4 2))) a := ⟨_, rfl⟩
  have b1 := loop_val (I := I) (i := 56) (nn := 1) (body := .op (.padd 4 4 2)) (s := a)
    (fun k u => u.p 4 = (k:ℤ) * I 1 ∧ u.p 56 = k ∧ u.m = s.m ∧ ∀ q, q ≠ 4 → q ≠ 56 → u.p q = a.p q)
    (I 0).toNat (by rw [a1.1, a1.2.2.2.2.2.2.1, sub_zero])
    ⟨by rw [a1.2.2.2.2.2.1]; simp, by rw [a1.2.2.2.2.2.2.1]; rfl, a1.2.2.2.2.2.2.2.2,
      fun _ _ _ => rfl⟩
    (by
      intro k _ u hu
      obtain ⟨u4, u56, um, uo⟩ := hu
      refine ⟨?_, ?_, um, ?_⟩
      · simp only [incP, eval, Op.exec]
        rw [Function.update_of_ne (by lia), Function.update_self, u4,
          uo 2 (by lia) (by lia), a1.2.1]
        push_cast; ring
      · simp only [incP, eval, Op.exec, Function.update_self]
        rw [Function.update_of_ne (by lia), u56]; push_cast; ring
      · intro q h4 h56
        simp only [incP, eval, Op.exec]
        rw [Function.update_of_ne h56, Function.update_of_ne h4]
        exact uo q h4 h56)
  rw [← hb] at b1
  obtain ⟨b4, -, bm, bo⟩ := b1
  obtain ⟨c, hc⟩ : ∃ c, c = eval I (.op (.pset 5 0) ;; .op (.pset 56 0)) b := ⟨_, rfl⟩
  have c1 : c.p 5 = 0 ∧ c.p 56 = 0 ∧ c.m = s.m ∧ ∀ q, q ≠ 5 → q ≠ 56 → c.p q = b.p q := by
    rw [hc]
    refine ⟨?_, ?_, bm, ?_⟩
    · simp [eval, Op.exec, Function.update_apply]
    · simp [eval, Op.exec]
    · intro q h5 h56
      simp only [eval, Op.exec]
      rw [Function.update_of_ne h56, Function.update_of_ne h5]
  have cq : ∀ q, q ≠ 4 → q ≠ 5 → q ≠ 56 → c.p q = a.p q := fun q x y z =>
    (c1.2.2.2 q y z).trans (bo q x z)
  obtain ⟨d, hd⟩ : ∃ d, d = eval I (.loop 56 2 (.op (.padd 5 5 2))) c := ⟨_, rfl⟩
  have d1 := loop_val (I := I) (i := 56) (nn := 2) (body := .op (.padd 5 5 2)) (s := c)
    (fun k u => u.p 5 = (k:ℤ) * I 1 ∧ u.p 56 = k ∧ u.m = s.m ∧ ∀ q, q ≠ 5 → q ≠ 56 → u.p q = c.p q)
    (I 1).toNat (by rw [cq 2 (by lia) (by lia) (by lia), a1.2.1, c1.2.1, sub_zero])
    ⟨by rw [c1.1]; simp, by rw [c1.2.1]; rfl, c1.2.2.1, fun _ _ _ => rfl⟩
    (by
      intro k _ u hu
      obtain ⟨u5, u56, um, uo⟩ := hu
      refine ⟨?_, ?_, um, ?_⟩
      · simp only [incP, eval, Op.exec]
        rw [Function.update_of_ne (by lia), Function.update_self, u5,
          uo 2 (by lia) (by lia), cq 2 (by lia) (by lia) (by lia), a1.2.1]
        push_cast; ring
      · simp only [incP, eval, Op.exec, Function.update_self]
        rw [Function.update_of_ne (by lia), u56]; push_cast; ring
      · intro q h5 h56
        simp only [incP, eval, Op.exec]
        rw [Function.update_of_ne h56, Function.update_of_ne h5]
        exact uo q h5 h56)
  rw [← hd] at d1
  obtain ⟨d5, -, dm, do'⟩ := d1
  have dq : ∀ q, q ≠ 4 → q ≠ 5 → q ≠ 56 → d.p q = a.p q := fun q x y z =>
    (do' q y z).trans (cq q x y z)
  have d4 : d.p 4 = ((I 0).toNat : ℤ) * I 1 := by
    rw [do' 4 (by lia) (by lia), c1.2.2.2 4 (by lia) (by lia), b4]
  have et : t = eval I (.op (.padd 6 4 9) ;; .op (.psub 7 0 2)) d := by
    rw [hd, hc, hb, ha]; rfl
  have d9 : d.p 9 = 1 := by rw [dq 9 (by lia) (by lia) (by lia), a1.2.2.2.1]
  have d0 : d.p 0 = 0 := by
    rw [dq 0 (by lia) (by lia) (by lia), a1.2.2.2.2.2.2.2.1]
  have d2 : d.p 2 = I 1 := by rw [dq 2 (by lia) (by lia) (by lia), a1.2.1]
  have tq : ∀ q, q ≠ 6 → q ≠ 7 → t.p q = d.p q := by
    intro q x y
    rw [et]; simp only [eval, Op.exec]
    rw [Function.update_of_ne y, Function.update_of_ne x]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tq 1 (by lia) (by lia), dq 1 (by lia) (by lia) (by lia), a1.1]
  · rw [tq 2 (by lia) (by lia), d2]
  · rw [tq 3 (by lia) (by lia), dq 3 (by lia) (by lia) (by lia), a1.2.2.1]
  · rw [tq 9 (by lia) (by lia), d9]
  · rw [tq 8 (by lia) (by lia), dq 8 (by lia) (by lia) (by lia), a1.2.2.2.2.1]
  · rw [tq 4 (by lia) (by lia), d4]
  · rw [tq 5 (by lia) (by lia), d5]
  · rw [et]; simp only [eval, Op.exec]
    rw [Function.update_of_ne (by lia), Function.update_self, d4, d9]
  · rw [et]; simp only [eval, Op.exec, Function.update_self]
    rw [Function.update_of_ne (by lia), Function.update_of_ne (by lia), d0, d2]; ring
  · rw [tq 0 (by lia) (by lia), d0]
  · rw [et]; exact dm

set_option maxHeartbeats 2000000 in
lemma setupBases_val (I : ℤ → ℤ) (s : St) (n m T R : ℕ) (h0 : s.p 0 = 0) (h1 : s.p 1 = n)
    (h2 : s.p 2 = m) (h3 : s.p 3 = T) (h4 : s.p 4 = (n * m : ℕ)) (h5 : s.p 5 = (m * m : ℕ))
    (h6 : s.p 6 = (n * m : ℕ) + 1) (h7 : s.p 7 = -(m : ℤ)) (h8 : s.p 8 = -1) (h9 : s.p 9 = 1)
    (hR : s.p 57 = R) :
    Lay n m T R (eval I setupBases s) ∧ (eval I setupBases s).m = s.m := by
  refine ⟨?_, rfl⟩
  constructor <;>
    simp [setupBases, eval, Op.exec, Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      hR] <;> ring

/-! ### Cost on all inputs -/

variable {I : ℤ → ℤ} {K Lb : ℕ}

lemma iter_cost (hK : 1 ≤ K) : CB I K Lb iterBody (600 * K ^ 4 * (Lb + 1)) := by
  have h := (CB.mm (I := I) (Lb := Lb) hK 3 9 4 18 6 9 20 8 0 17 9 0 (by decide) (by decide)
      (by decide)).seq
    ((CB.lin (I := I) (Lb := Lb) hK 3 19 6 17 9 17 9 17 (by decide)).seq
    ((CB.mm (I := I) (Lb := Lb) hK 4 9 3 18 9 6 17 9 0 10 9 0 (by decide) (by decide)
      (by decide)).seq
    ((CB.lin (I := I) (Lb := Lb) hK 4 20 8 10 9 10 9 5 (by decide)).seq
    ((rank_cost (I := I) (Lb := Lb) hK 10).seq
    (CB.mm (I := I) (Lb := Lb) hK 1 2 9 16 9 0 15 0 9 20 7 8 (by decide) (by decide)
      (by decide))))))
  refine h.mono ?_
  have h4 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right hK (by lia)
  have h2 : K ≤ K ^ 4 := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ 4 := Nat.pow_le_pow_right hK (by lia)
  have h3 : K ^ 4 ≤ K ^ 4 * (Lb + 1) := Nat.le_mul_of_pos_right _ (by lia)
  have e1 : 600 * K ^ 4 * (Lb + 1) = 600 * (K ^ 4 * (Lb + 1)) := by ring
  have e2 : 400 * K ^ 4 * (Lb + 1) = 400 * (K ^ 4 * (Lb + 1)) := by ring
  rw [e1, e2]
  lia

lemma setupDims_cost (s : St) (h0 : s.p 0 = 0) (h56 : True) (M : ℕ) (hI0 : (I 0).toNat ≤ M)
    (hI1 : (I 1).toNat ≤ M) : cost I setupDims s ≤ 8 * M + 18 := by
  have loopc : ∀ (nn acc : ℕ) (u : St), nn ≠ 56 → nn ≠ acc → u.p 56 = 0 → (u.p nn).toNat ≤ M →
      cost I (.loop 56 nn (.op (.padd acc acc 2))) u ≤ M * 4 + 1 := by
    intro nn acc u h1 h2 h3 h4
    by_cases ha : acc = 56
    · -- not used
      subst ha
      refine (cost_loop_le (I := I) (fun t => t.p nn = u.p nn ∧ 0 ≤ t.p 56 ∧ 0 ≤ t.p 2 ∨ True) 1
        (Or.inr trivial) (fun t _ => ⟨Or.inr trivial, le_rfl⟩)).trans ?_
      rw [h3, sub_zero]; lia
    · refine (cost_loop_le (I := I) (fun _ => True) 1 trivial
        (fun t _ => ⟨trivial, le_rfl⟩)).trans ?_
      rw [h3, sub_zero]; lia
  have key : cost I setupDims s
      = 10 + (cost I (.loop 56 1 (.op (.padd 4 4 2)))
          (eval I (.op (.pset 56 0) ;; .op (.iload 1 56) ;; .op (.pset 56 1) ;; .op (.iload 2 56) ;;
            .op (.pset 56 2) ;; .op (.iload 3 56) ;; .op (.pset 9 1) ;; .op (.pset 8 (-1)) ;;
            .op (.pset 4 0) ;; .op (.pset 56 0)) s)
        + (1 + (1 + (cost I (.loop 56 2 (.op (.padd 5 5 2)))
          (eval I (.op (.pset 56 0) ;; .op (.iload 1 56) ;; .op (.pset 56 1) ;; .op (.iload 2 56) ;;
            .op (.pset 56 2) ;; .op (.iload 3 56) ;; .op (.pset 9 1) ;; .op (.pset 8 (-1)) ;;
            .op (.pset 4 0) ;; .op (.pset 56 0) ;; .loop 56 1 (.op (.padd 4 4 2)) ;;
            .op (.pset 5 0) ;; .op (.pset 56 0)) s) + 2)))) := by
    simp only [setupDims, cost, eval]
    lia
  rw [key]
  have c1 := loopc 1 4 (eval I (.op (.pset 56 0) ;; .op (.iload 1 56) ;; .op (.pset 56 1) ;;
    .op (.iload 2 56) ;; .op (.pset 56 2) ;; .op (.iload 3 56) ;; .op (.pset 9 1) ;;
    .op (.pset 8 (-1)) ;; .op (.pset 4 0) ;; .op (.pset 56 0)) s) (by lia) (by lia)
    (by simp [eval, Op.exec]) (by simpa [eval, Op.exec, Function.update_apply] using hI0)
  have c2 := loopc 2 5 (eval I (.op (.pset 56 0) ;; .op (.iload 1 56) ;; .op (.pset 56 1) ;;
    .op (.iload 2 56) ;; .op (.pset 56 2) ;; .op (.iload 3 56) ;; .op (.pset 9 1) ;;
    .op (.pset 8 (-1)) ;; .op (.pset 4 0) ;; .op (.pset 56 0) ;; .loop 56 1 (.op (.padd 4 4 2)) ;;
    .op (.pset 5 0) ;; .op (.pset 56 0)) s) (by lia) (by lia)
    (by simp [eval, Op.exec]) (by
      set a := eval I (.op (.pset 56 0) ;; .op (.iload 1 56) ;; .op (.pset 56 1) ;;
        .op (.iload 2 56) ;; .op (.pset 56 2) ;; .op (.iload 3 56) ;; .op (.pset 9 1) ;;
        .op (.pset 8 (-1)) ;; .op (.pset 4 0) ;; .op (.pset 56 0)) s with ha
      have e : (eval I (.op (.pset 56 0) ;; .op (.iload 1 56) ;; .op (.pset 56 1) ;;
          .op (.iload 2 56) ;; .op (.pset 56 2) ;; .op (.iload 3 56) ;; .op (.pset 9 1) ;;
          .op (.pset 8 (-1)) ;; .op (.pset 4 0) ;; .op (.pset 56 0) ;;
          .loop 56 1 (.op (.padd 4 4 2)) ;; .op (.pset 5 0) ;; .op (.pset 56 0)) s).p 2
          = (eval I (.loop 56 1 (.op (.padd 4 4 2))) a).p 2 := by
        rw [ha]
        simp only [eval, Op.exec]
        rw [Function.update_of_ne (by lia), Function.update_of_ne (by lia)]
      rw [e, eval_p I (.loop 56 1 (.op (.padd 4 4 2))) 2 rfl, ha]
      simpa [eval, Op.exec, Function.update_apply] using hI1)
  lia

/-- Pointer registers after setup are bounded by the integer inputs. -/
lemma good_of_dims (s : St) (M : ℕ) (hM : 1 ≤ M) (a b c : ℤ) (ha : a.natAbs ≤ M)
    (hb : b.natAbs ≤ M) (hc : c.natAbs ≤ M) (h1 : s.p 1 = a) (h2 : s.p 2 = b) (h3 : s.p 3 = c)
    (h4 : s.p 4 = (a.toNat : ℤ) * b) (h5 : s.p 5 = (b.toNat : ℤ) * b) (h9 : s.p 9 = 1)
    (hL : (s.p 51).toNat ≤ Lb) : Good (M * M + 1) Lb s := by
  have hMM : M ≤ M * M + 1 := le_trans (Nat.le_mul_self M) (Nat.le_succ _)
  have prod : ∀ x y : ℤ, x.natAbs ≤ M → y.natAbs ≤ M → ((x.toNat : ℤ) * y).toNat ≤ M * M + 1 := by
    intro x y hx hy
    have h1 : x.toNat ≤ M := le_trans (by lia) hx
    have h2 : y.toNat ≤ M := le_trans (by lia) hy
    have : ((x.toNat : ℤ) * y).toNat ≤ x.toNat * y.toNat := by
      rw [Int.toNat_le]
      push_cast
      exact mul_le_mul_of_nonneg_left (by lia) (by positivity)
    exact this.trans ((Nat.mul_le_mul h1 h2).trans (Nat.le_succ _))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hL⟩
  · rw [h1]; lia
  · rw [h2]; lia
  · rw [h3]; lia
  · rw [h4]; exact prod a b ha hb
  · rw [h5]; exact prod b b hb hb
  · rw [h9]; simp

end MatrixSenseRank.Testing.Supplement.Dev.Rec
end

section
/-! Semantics of the two programs on legitimate inputs, halting on all inputs, measurability. -/

set_option autoImplicit false
open scoped BigOperators
open Matrix MeasureTheory

namespace MatrixSenseRank.Testing.Supplement.Dev.Rec

/-! ### Input layout -/

lemma getD_flatMap {α β : Type*} (l : List α) (f : α → List β) (b : ℕ) (d : β)
    (h : ∀ a ∈ l, (f a).length = b) :
    ∀ (k r : ℕ) (hk : k < l.length), r < b → (l.flatMap f).getD (k * b + r) d = (f l[k]).getD r d := by
  induction l with
  | nil => intro k r hk; simp at hk
  | cons a l ih =>
    intro k r hk hr
    rw [List.flatMap_cons]
    have ha : (f a).length = b := h a List.mem_cons_self
    cases k with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getD_append _ _ _ _ (by lia)]
    | succ k =>
      have e : (k + 1) * b + r = b + (k * b + r) := by ring
      rw [e, List.getD_append_right _ _ _ _ (by lia), ha, Nat.add_sub_cancel_left]
      simp only [List.getElem_cons_succ]
      exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) k r (by simpa using hk) hr

variable {n m T : ℕ}

lemma encM_length (A : Mat n m) : (encodeMatrix A).length = n * m := by
  simp [encodeMatrix, List.length_flatMap]

lemma encM_getD (A : Mat n m) (i : Fin n) (j : Fin m) :
    (encodeMatrix A).getD (i.val * m + j.val) 0 = A i j := by
  unfold encodeMatrix
  rw [getD_flatMap (List.finRange n) (fun i => (List.finRange m).map fun j => A i j) m 0
    (fun a _ => by simp) i.val j.val (by simp) j.isLt]
  simp [List.getD_eq_getElem?_getD]

lemma block_eq (s : Fin T → Observation n m) (t : Fin T) :
    (((List.finRange n).flatMap fun i => (List.finRange m).map fun j => (s t).1 i j) ++ [(s t).2])
      = encodeMatrix (s t).1 ++ [(s t).2] := rfl

lemma encS_getD (s : Fin T → Observation n m) (t : Fin T) (r : ℕ) (hr : r < n * m + 1) :
    (encodeSamples s).getD (t.val * (n * m + 1) + r) 0
      = (encodeMatrix (s t).1 ++ [(s t).2]).getD r 0 := by
  unfold encodeSamples
  rw [getD_flatMap (List.finRange T) _ (n * m + 1) 0 (fun a _ => by
    rw [block_eq, List.length_append, encM_length]; rfl) t.val r (by simp) hr]
  simp [block_eq]

/-- The data of a sample batch as stored in memory. -/
def Dat (μ : ℤ → ℝ) (G : Fin T → Matrix (Fin n) (Fin m) ℝ) (y : Fin T → ℝ) : Prop :=
  (∀ (t : Fin T) (i : Fin n) (j : Fin m),
      μ (3 + (t.val : ℤ) * ((n * m : ℕ) + 1) + ((i.val * m + j.val : ℕ) : ℤ)) = G t i j) ∧
    ∀ t : Fin T, μ (3 + (t.val : ℤ) * ((n * m : ℕ) + 1) + ((n * m : ℕ) : ℤ)) = y t

lemma initS_m_nat (reals : List ℝ) (k : ℕ) : (initS reals).m (k : ℤ) = reals.getD k 0 := by
  simp [initS]

lemma recovery_getD (σ δ : ℝ) (s : Fin T → Observation n m) (k : ℕ) :
    (recoveryInputs σ δ s).getD (3 + k) 0 = (encodeSamples s).getD k 0 := by
  unfold recoveryInputs
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

lemma dat_init (σ δ : ℝ) (s : Fin T → Observation n m) :
    Dat (initS (recoveryInputs σ δ s)).m (fun t => (s t).1) (fun t => (s t).2) := by
  constructor
  · intro t i j
    have h := idx_lt i.isLt j.isLt
    have e : (3 + (t.val : ℤ) * ((n * m : ℕ) + 1) + ((i.val * m + j.val : ℕ) : ℤ))
        = ((3 + (t.val * (n * m + 1) + (i.val * m + j.val)) : ℕ) : ℤ) := by push_cast; ring
    rw [e, initS_m_nat, recovery_getD, encS_getD s t _ (by lia),
      List.getD_append _ _ _ _ (by rw [encM_length]; exact h), encM_getD]
  · intro t
    have e : (3 + (t.val : ℤ) * ((n * m : ℕ) + 1) + ((n * m : ℕ) : ℤ))
        = ((3 + (t.val * (n * m + 1) + n * m) : ℕ) : ℤ) := by push_cast; ring
    rw [e, initS_m_nat, recovery_getD, encS_getD s t _ (by lia),
      List.getD_append_right _ _ _ _ (by rw [encM_length])]
    simp [encM_length]

lemma Dat.congr {μ ν : ℤ → ℝ} {G : Fin T → Matrix (Fin n) (Fin m) ℝ} {y : Fin T → ℝ}
    (h : Dat μ G y) (e : ∀ z : ℤ, 0 ≤ z → ν z = μ z) : Dat ν G y :=
  ⟨fun t i j => (e _ (by positivity)).trans (h.1 t i j),
    fun t => (e _ (by positivity)).trans (h.2 t)⟩

/-! ### Flat indexing -/

def flat (X : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) : ℝ := ext2 X (k / m) (k % m)

lemma flat_idx (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    flat X (i.val * m + j.val) = X i j := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have h1 : (i.val * m + j.val) / m = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have h2 : (i.val * m + j.val) % m = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  rw [flat, h1, h2, ext2_fin]

lemma split_idx {k : ℕ} (hk : k < n * m) : ∃ (i : Fin n) (j : Fin m), k = i.val * m + j.val := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, Nat.mul_zero] at hk; lia
    · exact h
  refine ⟨⟨k / m, (Nat.div_lt_iff_lt_mul hm).2 hk⟩, ⟨k % m, Nat.mod_lt _ hm⟩, ?_⟩
  rw [Nat.mul_comm]; exact (Nat.div_add_mod k m).symm

lemma sum_flat (f : ℕ → ℝ) : ∑ k ∈ Finset.range (n * m), f k
    = ∑ i : Fin n, ∑ j : Fin m, f (i.val * m + j.val) := by
  have : ∀ N, ∑ k ∈ Finset.range (N * m), f k
      = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range m, f (i * m + j) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  rw [this, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_range]

lemma sum_flat_ip (X Y : Matrix (Fin n) (Fin m) ℝ) :
    ∑ k ∈ Finset.range (n * m), flat X k * flat Y k = ip X Y := by
  rw [sum_flat, ip]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [flat_idx, flat_idx]

lemma Dat.flatG {μ : ℤ → ℝ} {G : Fin T → Matrix (Fin n) (Fin m) ℝ} {y : Fin T → ℝ}
    (h : Dat μ G y) (t : ℕ) (ht : t < T) (k : ℕ) (hk : k < n * m) :
    μ (3 + (t:ℤ) * ((n * m : ℕ) + 1) + (k:ℤ)) = flat (G ⟨t, ht⟩) k := by
  obtain ⟨i, j, rfl⟩ := split_idx hk
  rw [flat_idx]
  exact h.1 ⟨t, ht⟩ i j

/-- The output block: entry `(i,j)` at `-1 - (i m + j)`. -/
def NegAt (μ : ℤ → ℝ) (X : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ (i : Fin n) (j : Fin m), μ (-1 - ((i.val * m + j.val : ℕ) : ℤ)) = X i j

lemma NegAt.flatX {μ : ℤ → ℝ} {X : Matrix (Fin n) (Fin m) ℝ} (h : NegAt μ X) (k : ℕ)
    (hk : k < n * m) : μ (-1 - (k:ℤ)) = flat X k := by
  obtain ⟨i, j, rfl⟩ := split_idx hk
  rw [flat_idx]
  exact h i j

/-! ### One iteration -/

set_option maxHeartbeats 2000000 in
lemma iter_val (I : ℤ → ℤ) (s : St) (lay : Lay n m T (n * m) s)
    (G : Fin T → Matrix (Fin n) (Fin m) ℝ) (y : Fin T → ℝ) (dat : Dat s.m G y)
    (X : Matrix (Fin n) (Fin m) ℝ) (hX : NegAt s.m X) (L : ℕ) (hL : s.p 51 = L)
    (h5 : s.r 5 = (T : ℝ)⁻¹) :
    let t := eval I iterBody s
    Lay n m T (n * m) t ∧ Dat t.m G y ∧ NegAt t.m (rankOne (gradZ G y X) L) ∧ t.p 51 = L ∧
      t.r 5 = (T : ℝ)⁻¹ := by
  intro t
  obtain ⟨N, hN⟩ : ∃ M, n * m = M := ⟨_, rfl⟩
  obtain ⟨MM, hMM⟩ : ∃ M, m * m = M := ⟨_, rfl⟩
  have e4 := lay.p4
  have e6 := lay.p6
  have e10 := lay.p10
  have e17 := lay.p17
  have e19 := lay.p19
  have e24 := lay.p24
  rw [hN] at e4 e6 e10 e17 e19 e24
  rw [hMM] at e17 e24
  have lo : scLo n m T (n * m) = -(N : ℤ) - (N : ℕ) - 3 * (MM : ℕ) - 2 * m - n - T - 2 := by
    unfold scLo; rw [hMM, hN]
  have hi' : scHi n m (n * m) = -(N : ℤ) - (N : ℕ) := by unfold scHi; rw [hN]
  have hXk : ∀ k < N, s.m (-1 - (k:ℤ)) = flat X k := fun k hk => hX.flatX k (hN ▸ hk)
  have hG : ∀ (a : ℕ) (ha : a < T), ∀ k < N,
      s.m (3 + (a:ℤ) * ((N:ℤ) + 1) + (k:ℤ)) = flat (G ⟨a, ha⟩) k := by
    intro a ha k hk
    have := dat.flatG a ha k (hN ▸ hk)
    rwa [hN] at this
  have hy : ∀ (a : ℕ) (ha : a < T), s.m (3 + (a:ℤ) * ((N:ℤ) + 1) + (N:ℤ)) = y ⟨a, ha⟩ := by
    intro a ha
    have := dat.2 ⟨a, ha⟩
    rwa [hN] at this
  have pos : ∀ (a k : ℕ), 0 ≤ 3 + (a:ℤ) * ((N:ℤ) + 1) + (k:ℤ) := fun a k => by positivity
  -- residual products
  obtain ⟨s1, h1⟩ : ∃ x, x = eval I (mm 3 9 4 18 6 9 20 8 0 17 9 0) s := ⟨_, rfl⟩
  have lay1 : Lay n m T (n * m) s1 := h1 ▸ lay_mm lay I _ _ _ _ _ _ _ _ _ _ _ _
  set Gf : ℕ → ℕ → ℝ := fun a k => if ha : a < T then flat (G ⟨a, ha⟩) k else 0 with hGf
  have v1 := mm_rm I 3 9 4 18 6 9 20 8 0 17 9 0 (by lia) s T 1 N lay.p3
    (by rw [lay.p9]; rfl) e4 (s.p 17) 1 (Or.inl rfl)
    (by
      intro a _ b hb
      have : b = 0 := by lia
      subst this
      rw [lay.p9, lay.p0]; push_cast; ring)
    (fun a k => Gf a k) (fun k _ => flat X k)
    (by
      intro a ha k hk
      simp only [hGf, dif_pos ha]
      rw [← hG a ha k hk, lay.p18, e6, lay.p9, mul_one])
    (by
      intro k hk b hb
      have : b = 0 := by lia
      subst this
      rw [← hXk k hk, lay.p20, lay.p8, lay.p0]; congr 1; push_cast; ring)
    (by
      intro a ha k hk e he
      rw [lay.p18, e6, lay.p9, mul_one, e17, one_mul]
      have := pos a k
      lia)
    (by
      intro k hk b hb e he
      have : b = 0 := by lia
      subst this
      rw [mul_one] at he
      rw [lay.p20, lay.p8, lay.p0, e17, one_mul]; push_cast; lia)
  rw [← h1] at v1
  have R1 : ∀ (a : ℕ) (ha : a < T), s1.m (s.p 17 + (a:ℤ)) = ip X (G ⟨a, ha⟩) := by
    intro a ha
    have := v1.1 a ha 0 (by lia)
    rw [one_mul] at this
    have e : ((a * 1 + 0 : ℕ) : ℤ) = (a : ℤ) := by push_cast; ring
    rw [e] at this
    rw [this, ip_comm, ← sum_flat_ip, hN]
    exact Finset.sum_congr rfl fun k _ => by simp only [hGf, dif_pos ha]
  have O1 : ∀ z, (z < s.p 17 ∨ s.p 17 + (T:ℤ) ≤ z) → s1.m z = s.m z := by
    intro z hz
    refine v1.2 z fun e he => ?_
    rw [mul_one] at he
    rw [one_mul]; lia
  -- residuals
  obtain ⟨s2, h2⟩ : ∃ x, x = eval I (lin 3 19 6 17 9 17 9 17) s1 := ⟨_, rfl⟩
  have lay2 : Lay n m T (n * m) s2 := h2 ▸ lay_lin lay1 I _ _ _ _ _ _ _ _
  have q17 : s1.p 17 = s.p 17 := by rw [lay1.p17, lay.p17]
  have q19 : s1.p 19 = 3 + (N:ℤ) := by rw [lay1.p19, hN]
  have q6 : s1.p 6 = (N:ℤ) + 1 := by rw [lay1.p6, hN]
  set res : ℕ → ℝ := fun a => if ha : a < T then y ⟨a, ha⟩ - ip X (G ⟨a, ha⟩) else 0 with hres
  have v2 := lin_rm I 3 19 6 17 9 17 9 17 (by lia) s1 T lay1.p3 (s.p 17) 1 (Or.inl rfl)
    (by intro a _; rw [q17, lay1.p9]; ring)
    (fun a => if ha : a < T then y ⟨a, ha⟩ else 0)
    (fun a => if ha : a < T then ip X (G ⟨a, ha⟩) else 0)
    (by
      intro a ha
      simp only [dif_pos ha]
      have e : s1.p 19 + (a:ℤ) * s1.p 6 = 3 + (a:ℤ) * ((N:ℤ) + 1) + (N:ℤ) := by
        rw [q19, q6]; ring
      rw [e, O1 _ (Or.inr (by rw [e17]; have := pos a N; lia)), hy a ha])
    (by
      intro a ha
      simp only [dif_pos ha]
      rw [q17, lay1.p9, mul_one, R1 a ha])
    (by
      intro a ha b hb _
      have e : s1.p 19 + (b:ℤ) * s1.p 6 = 3 + (b:ℤ) * ((N:ℤ) + 1) + (N:ℤ) := by
        rw [q19, q6]; ring
      rw [e, e17]; have := pos b N; lia)
    (by intro a ha b hb h; rw [q17, lay1.p9]; lia)
  rw [← h2] at v2
  have R2 : ∀ a < T, s2.m (s.p 17 + (a:ℤ)) = res a := by
    intro a ha
    have := v2.1 a ha
    rw [one_mul] at this
    rw [this, lay1.r17]
    simp only [hres, dif_pos ha]; ring
  have O2 : ∀ z, (z < s.p 17 ∨ s.p 17 + (T:ℤ) ≤ z) → s2.m z = s.m z := by
    intro z hz
    refine (v2.2 z fun a ha => ?_).trans (O1 z hz)
    rw [one_mul]; lia
  -- G^T res
  obtain ⟨s3, h3⟩ : ∃ x, x = eval I (mm 4 9 3 18 9 6 17 9 0 10 9 0) s2 := ⟨_, rfl⟩
  have lay3 : Lay n m T (n * m) s3 := h3 ▸ lay_mm lay2 I _ _ _ _ _ _ _ _ _ _ _ _
  have u17 : s2.p 17 = s.p 17 := by rw [lay2.p17, lay.p17]
  have u10 : s2.p 10 = s.p 10 := by rw [lay2.p10, lay.p10]
  have u4 : s2.p 4 = (N:ℤ) := by rw [lay2.p4, hN]
  have u6 : s2.p 6 = (N:ℤ) + 1 := by rw [lay2.p6, hN]
  have v3 := mm_rm I 4 9 3 18 9 6 17 9 0 10 9 0 (by lia) s2 N 1 T u4
    (by rw [lay2.p9]; rfl) lay2.p3 (s.p 10) 1 (Or.inl rfl)
    (by
      intro a _ b hb
      have : b = 0 := by lia
      subst this
      rw [u10, lay2.p9, lay2.p0]; push_cast; ring)
    (fun e k => Gf k e) (fun k _ => res k)
    (by
      intro e he k hk
      simp only [hGf, dif_pos hk]
      have a : s2.p 18 + (e:ℤ) * s2.p 9 + (k:ℤ) * s2.p 6 = 3 + (k:ℤ) * ((N:ℤ) + 1) + (e:ℤ) := by
        rw [lay2.p18, lay2.p9, u6]; ring
      rw [a, O2 _ (Or.inr (by rw [e17]; have := pos k e; lia)), hG k hk e he])
    (by
      intro k hk b hb
      have : b = 0 := by lia
      subst this
      rw [← R2 k hk, u17, lay2.p9, lay2.p0]; congr 1; push_cast; ring)
    (by
      intro e he k hk c hc
      have a : s2.p 18 + (e:ℤ) * s2.p 9 + (k:ℤ) * s2.p 6 = 3 + (k:ℤ) * ((N:ℤ) + 1) + (e:ℤ) := by
        rw [lay2.p18, lay2.p9, u6]; ring
      rw [mul_one] at hc
      rw [a, e10, one_mul]; have := pos k e; lia)
    (by
      intro k hk b hb c hc
      have : b = 0 := by lia
      subst this
      rw [mul_one] at hc
      rw [u17, lay2.p9, lay2.p0, e17, e10, one_mul]; push_cast; lia)
  rw [← h3] at v3
  have Z3 : ∀ e < N, s3.m (s.p 10 + (e:ℤ)) = ∑ k ∈ Finset.range T, Gf k e * res k := by
    intro e he
    have := v3.1 e he 0 (by lia)
    rw [one_mul] at this
    have a : ((e * 1 + 0 : ℕ) : ℤ) = (e : ℤ) := by push_cast; ring
    rwa [a] at this
  have O3 : ∀ z, (z < s.p 10 ∨ s.p 10 + (N:ℤ) ≤ z) → s3.m z = s2.m z := by
    intro z hz
    refine v3.2 z fun e he => ?_
    rw [mul_one] at he
    rw [one_mul]; lia
  -- Z = X + (1/T) G^T res
  obtain ⟨s4, h4⟩ : ∃ x, x = eval I (lin 4 20 8 10 9 10 9 5) s3 := ⟨_, rfl⟩
  have lay4 : Lay n m T (n * m) s4 := h4 ▸ lay_lin lay3 I _ _ _ _ _ _ _ _
  have w10 : s3.p 10 = s.p 10 := by rw [lay3.p10, lay.p10]
  have w4 : s3.p 4 = (N:ℤ) := by rw [lay3.p4, hN]
  have r5_3 : s3.r 5 = (T:ℝ)⁻¹ := by
    rw [h3, eval_r I _ 5 rfl, h2, eval_r I _ 5 rfl, h1, eval_r I _ 5 rfl, h5]
  set Z := gradZ G y X with hZ
  have v4 := lin_rm I 4 20 8 10 9 10 9 5 (by lia) s3 N w4 (s.p 10) 1 (Or.inl rfl)
    (by intro a _; rw [w10, lay3.p9]; ring)
    (fun e => flat X e) (fun e => ∑ k ∈ Finset.range T, Gf k e * res k)
    (by
      intro e he
      have a : s3.p 20 + (e:ℤ) * s3.p 8 = -1 - (e:ℤ) := by rw [lay3.p20, lay3.p8]; ring
      rw [a, O3 _ (Or.inr (by rw [e10]; lia)), O2 _ (Or.inr (by rw [e17]; lia)), hXk e he])
    (by intro e he; rw [w10, lay3.p9, mul_one, Z3 e he])
    (by
      intro a ha b hb _
      have c : s3.p 20 + (b:ℤ) * s3.p 8 = -1 - (b:ℤ) := by rw [lay3.p20, lay3.p8]; ring
      rw [c, e10]; lia)
    (by intro a ha b hb h; rw [w10, lay3.p9]; lia)
  rw [← h4] at v4
  have Z4 : MatAt s4.m (s.p 10) Z := by
    intro i j
    have he := idx_lt i.isLt j.isLt
    rw [hN] at he
    have := v4.1 _ he
    rw [one_mul] at this
    rw [this, r5_3, flat_idx, hZ, gradZ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sum_apply, Finset.sum_range]
    congr 2
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hGf, hres, dif_pos a.isLt, Fin.eta, Matrix.smul_apply, smul_eq_mul, flat_idx]
    ring
  have O4 : ∀ z, (z < s.p 10 ∨ s.p 10 + (N:ℤ) ≤ z) → s4.m z = s3.m z := by
    intro z hz
    refine v4.2 z fun e he => ?_
    rw [one_mul]; lia
  have keep4 : ∀ z : ℤ, -(N:ℤ) ≤ z → s4.m z = s.m z := by
    intro z hz
    rw [O4 z (Or.inr (by rw [e10]; lia)), O3 z (Or.inr (by rw [e10]; lia)),
      O2 z (Or.inr (by rw [e17]; lia))]
  -- rank-one step
  have z4 : s4.p 10 = s.p 10 := by rw [lay4.p10, lay.p10]
  have L4 : s4.p 51 = L := by
    rw [h4, eval_p I _ 51 rfl, h3, eval_p I _ 51 rfl, h2, eval_p I _ 51 rfl, h1,
      eval_p I _ 51 rfl, hL]
  obtain ⟨s5, h5'⟩ : ∃ x, x = eval I (rankStep 10) s4 := ⟨_, rfl⟩
  have v5 := rankStep_val I 10 (by lia) s4 lay4 Z (s.p 10) z4
    (by rw [hi', e10]) Z4 L L4
  rw [← h5'] at v5
  obtain ⟨B5, W5, O5, lay5, L5⟩ := v5
  have keep5 : ∀ z : ℤ, -(N:ℤ) ≤ z → s5.m z = s.m z := by
    intro z hz
    rw [O5 z (Or.inr (by rw [hi']; lia)), keep4 z hz]
  have r5_5 : s5.r 5 = (T:ℝ)⁻¹ := by
    rw [h5', eval_r I _ 5 rfl, h4, eval_r I _ 5 rfl, r5_3]
  -- output
  have y15 : s5.p 15 = s4.p 15 := by rw [lay5.p15, lay4.p15]
  have y16 : s5.p 16 = s4.p 16 := by rw [lay5.p16, lay4.p16]
  have f15 := lay4.p15
  have f16 := lay4.p16
  rw [hN, hMM] at f15 f16
  obtain ⟨s6, h6⟩ : ∃ x, x = eval I (mm 1 2 9 16 9 0 15 0 9 20 7 8) s5 := ⟨_, rfl⟩
  have lay6 : Lay n m T (n * m) s6 := h6 ▸ lay_mm lay5 I _ _ _ _ _ _ _ _ _ _ _ _
  have v6 := mm_rm I 1 2 9 16 9 0 15 0 9 20 7 8 (by lia) s5 n m 1 lay5.p1 lay5.p2
    (by rw [lay5.p9]; rfl) (-1) (-1) (Or.inr rfl)
    (by
      intro a _ b _
      rw [lay5.p20, lay5.p7, lay5.p8]; push_cast; ring)
    (fun a _ => ext1 (leftv Z L) a) (fun _ b => ext1 (bestv Z L) b)
    (by
      intro a ha k hk
      have : k = 0 := by lia
      subst this
      rw [← W5.nat a ha, y16, lay5.p9, lay5.p0]; congr 1; push_cast; ring)
    (by
      intro k hk b hb
      have : k = 0 := by lia
      subst this
      rw [← B5.nat b hb, y15, lay5.p9, lay5.p0]; congr 1; push_cast; ring)
    (by
      intro a ha k hk e he
      have : k = 0 := by lia
      subst this
      rw [hN] at he
      rw [y16, lay5.p9, lay5.p0, f16]; push_cast; lia)
    (by
      intro k hk b hb e he
      have : k = 0 := by lia
      subst this
      rw [hN] at he
      rw [y15, lay5.p9, lay5.p0, f15]; push_cast; lia)
  rw [← h6] at v6
  have et : t = s6 := by rw [h6, h5', h4, h3, h2, h1]; rfl
  have keep6 : ∀ z : ℤ, 0 ≤ z → s6.m z = s.m z := by
    intro z hz
    rw [v6.2 z (fun e he => by lia), keep5 z (by lia)]
  rw [et]
  refine ⟨lay6, dat.congr keep6, ?_, ?_, ?_⟩
  · intro i j
    have := v6.1 i.val i.isLt j.val j.isLt
    have e : (-1 : ℤ) + (-1) * ((i.val * m + j.val : ℕ) : ℤ)
        = -1 - ((i.val * m + j.val : ℕ) : ℤ) := by ring
    rw [e] at this
    rw [this, Finset.sum_range_one, ext1_fin, ext1_fin]
    rfl
  · rw [h6, eval_p I _ 51 rfl, L5]
  · rw [h6, eval_r I _ 5 rfl, r5_5]

/-! ### The preamble -/

noncomputable def Yacc (s : St) : ℝ :=
  ∑ k ∈ Finset.range (s.p 3).toNat,
    s.m (s.p 19 + k * s.p 6) * s.m (s.p 19 + k * s.p 6)

set_option maxHeartbeats 2000000 in
lemma preambleP_val (I : ℤ → ℤ) (s : St) (h9 : s.p 9 = 1) :
    let t := eval I preambleP s
    let μ := Function.update s.m (s.p 24) (Yacc s)
    t.m = μ ∧ t.r 5 = 1 / (s.p 3 : ℝ) ∧
      t.r 12 = 131072 * (s.p 2 : ℝ)
        * ((Yacc s * (1 / (s.p 3 : ℝ)) + μ 0 * μ 0 + μ 1 * μ 1) * 16)
        * ((Yacc s * (1 / (s.p 3 : ℝ)) + μ 0 * μ 0 + μ 1 * μ 1) * 16)
        * (μ 2 * μ 2 * (μ 2 * μ 2)) ∧
      t.r 15 = s.r 15 ∧ t.r 16 = s.r 16 ∧ t.r 17 = s.r 17 ∧ ∀ q < 42, t.p q = s.p q := by
  intro t μ
  obtain ⟨a, ha⟩ : ∃ a, a = eval I (.op (.preal 4 3) ;; .op (.const 5 1) ;; .op (.div 5 5 4)) s :=
    ⟨_, rfl⟩
  have am : a.m = s.m := by rw [ha]; rfl
  have ap : a.p = s.p := by rw [ha]; rfl
  have a5 : a.r 5 = 1 / (s.p 3 : ℝ) := by
    rw [ha]; simp [eval, Op.exec, Function.update_apply]
  have ar : ∀ q, q ≠ 4 → q ≠ 5 → a.r q = s.r q := by
    intro q x y
    rw [ha]; simp only [eval, Op.exec]
    rw [Function.update_of_ne y, Function.update_of_ne y, Function.update_of_ne x]
  obtain ⟨b, hb⟩ : ∃ b, b = eval I (mm 9 9 3 19 0 6 19 6 0 24 0 0) a := ⟨_, rfl⟩
  have bm : b.m = μ := by
    have h := dot11 I 9 9 3 19 0 6 19 6 0 24 0 0 (by lia) (by lia) (by lia) (by lia)
      (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)
      a (s.p 3).toNat (by rw [ap, h9]) (by rw [ap, h9]) (by rw [ap])
    rw [← hb, am, ap] at h
    exact h
  have bp : ∀ q < 42, b.p q = s.p q := by
    intro q hq
    rw [hb, eval_p I _ q, ap]
    have h : ∀ x : ℕ, 42 ≤ x → (x == q) = false := fun x hx => regne _ _ hq hx
    simp [mm, mmOut, mmMid, mmInner, Stmt.writesP, Op.writesP, h]
  have br : ∀ q, 4 ≤ q → b.r q = a.r q := by
    intro q hq
    rw [hb, eval_r I _ q]
    have h : ∀ x : ℕ, x < 4 → (x == q) = false := fun x hx => by
      simp only [beq_eq_false_iff_ne]; lia
    simp [mm, mmOut, mmMid, mmInner, Stmt.writesR, Op.writesR, h]
  have et : t = eval I (.op (.load 6 24) ;; .op (.mul 6 6 5) ;; .op (.pset 56 0) ;;
      .op (.load 7 56) ;; .op (.mul 7 7 7) ;; .op (.pset 56 1) ;; .op (.load 8 56) ;;
      .op (.mul 8 8 8) ;; .op (.pset 56 2) ;; .op (.load 9 56) ;; .op (.add 6 6 7) ;;
      .op (.add 6 6 8) ;; .op (.const 10 16) ;; .op (.mul 6 6 10) ;; .op (.preal 11 2) ;;
      .op (.const 12 131072) ;; .op (.mul 12 12 11) ;; .op (.mul 12 12 6) ;;
      .op (.mul 12 12 6) ;; .op (.mul 9 9 9) ;; .op (.mul 9 9 9) ;; .op (.mul 12 12 9)) b := by
    rw [hb, ha]; rfl
  have b24 : b.m (b.p 24) = Yacc s := by
    rw [bm, bp 24 (by lia)]; simp [μ]
  have b5 : b.r 5 = 1 / (s.p 3 : ℝ) := by rw [br 5 (by lia), a5]
  have b2 : b.p 2 = s.p 2 := bp 2 (by lia)
  have tm : t.m = μ := by rw [et]; exact bm
  have t5 : t.r 5 = 1 / (s.p 3 : ℝ) := by
    rw [et, eval_r I _ 5 rfl, b5]
  have tr : ∀ q, q = 15 ∨ q = 16 ∨ q = 17 → t.r q = s.r q := by
    intro q hq
    have : t.r q = b.r q := by
      rw [et, eval_r I _ q]
      rcases hq with rfl | rfl | rfl <;> rfl
    rw [this, br q (by lia), ar q (by lia) (by lia)]
  have tp : ∀ q < 42, t.p q = s.p q := by
    intro q hq
    have : t.p q = b.p q := by
      rw [et, eval_p I _ q]
      have h : ((56:ℕ) == q) = false := regne _ _ hq (by lia)
      simp only [Stmt.writesP, Op.writesP, h, Bool.or_self]
    rw [this, bp q hq]
  refine ⟨tm, t5, ?_, tr 15 (Or.inl rfl), tr 16 (Or.inr (Or.inl rfl)),
    tr 17 (Or.inr (Or.inr rfl)), tp⟩
  rw [et]
  simp only [eval, Op.exec, Function.update_apply]
  norm_num [b24, b5, b2, bm]

noncomputable def Facc (s : St) : ℝ :=
  ∑ k ∈ Finset.range (s.p 4).toNat, s.m (2 + k * s.p 9) * s.m (2 + k * s.p 9)

set_option maxHeartbeats 2000000 in
lemma preambleQ_val (I : ℤ → ℤ) (s : St) (h9 : s.p 9 = 1) :
    let t := eval I preambleQ s
    let μ := Function.update s.m (s.p 24) (Facc s)
    t.m = μ ∧
      t.r 12 = (Facc s + s.r 16) * (Facc s + s.r 16) * (μ 1 * μ 1 * (μ 1 * μ 1))
        * ((s.p 2 : ℝ) + s.p 2) + ((s.p 2 : ℝ) + s.p 2) ∧
      t.r 15 = s.r 15 ∧ t.r 16 = s.r 16 ∧ t.r 17 = s.r 17 ∧
      t.p 25 = s.p 8 - s.p 1 ∧ t.p 23 = 2 ∧ ∀ q < 42, q ≠ 23 → q ≠ 25 → t.p q = s.p q := by
  intro t μ
  obtain ⟨a, ha⟩ : ∃ a, a = eval I (.op (.psub 25 8 1) ;; .op (.pset 23 2)) s := ⟨_, rfl⟩
  have am : a.m = s.m := by rw [ha]; rfl
  have ar : a.r = s.r := by rw [ha]; rfl
  have ap : ∀ q, q ≠ 25 → q ≠ 23 → a.p q = s.p q := by
    intro q x y
    rw [ha]; simp only [eval, Op.exec]
    rw [Function.update_of_ne y, Function.update_of_ne x]
  have a23 : a.p 23 = 2 := by rw [ha]; simp only [eval, Op.exec, Function.update_self]
  have a58 : a.p 25 = s.p 8 - s.p 1 := by
    rw [ha]; simp [eval, Op.exec, Function.update_apply]
  obtain ⟨b, hb⟩ : ∃ b, b = eval I (mm 9 9 4 23 0 9 23 9 0 24 0 0) a := ⟨_, rfl⟩
  have bm : b.m = μ := by
    have h := dot11 I 9 9 4 23 0 9 23 9 0 24 0 0 (by lia) (by lia) (by lia) (by lia)
      (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)
      a (s.p 4).toNat (by rw [ap 9 (by lia) (by lia), h9])
      (by rw [ap 9 (by lia) (by lia), h9]) (by rw [ap 4 (by lia) (by lia)])
    rw [← hb, am, a23, ap 9 (by lia) (by lia), ap 24 (by lia) (by lia)] at h
    exact h
  have bp : ∀ q, q < 42 → b.p q = a.p q := by
    intro q hq
    rw [hb, eval_p I _ q]
    have h : ∀ x : ℕ, 42 ≤ x → x ≤ 50 → (x == q) = false := fun x hx hx' => by
      simp only [beq_eq_false_iff_ne]; lia
    simp only [mm, mmOut, mmMid, mmInner, Stmt.writesP, Op.writesP,
      h 42 (by lia) (by lia), h 43 (by lia) (by lia), h 44 (by lia) (by lia),
      h 45 (by lia) (by lia), h 46 (by lia) (by lia), h 47 (by lia) (by lia),
      h 48 (by lia) (by lia), h 49 (by lia) (by lia), h 50 (by lia) (by lia),
      Bool.or_self]
  have br : ∀ q, 4 ≤ q → b.r q = s.r q := by
    intro q hq
    rw [hb, eval_r I _ q, ar]
    have h : ∀ x : ℕ, x < 4 → (x == q) = false := fun x hx => by
      simp only [beq_eq_false_iff_ne]; lia
    simp [mm, mmOut, mmMid, mmInner, Stmt.writesR, Op.writesR, h]
  have et : t = eval I (.op (.load 6 24) ;; .op (.pset 56 1) ;; .op (.load 9 56) ;;
      .op (.preal 11 2) ;; .op (.add 11 11 11) ;; .op (.add 6 6 16) ;; .op (.mul 6 6 6) ;;
      .op (.mul 9 9 9) ;; .op (.mul 9 9 9) ;; .op (.mul 6 6 9) ;; .op (.mul 6 6 11) ;;
      .op (.add 12 6 11)) b := by
    rw [hb, ha]; rfl
  have b24 : b.m (b.p 24) = Facc s := by
    rw [bm, bp 24 (by lia), ap 24 (by lia) (by lia)]; simp [μ]
  have b2 : b.p 2 = s.p 2 := by
    rw [bp 2 (by lia), ap 2 (by lia) (by lia)]
  have b16 : b.r 16 = s.r 16 := br 16 (by lia)
  have tr : ∀ q, q = 15 ∨ q = 16 ∨ q = 17 → t.r q = s.r q := by
    intro q hq
    have : t.r q = b.r q := by
      rw [et, eval_r I _ q]
      rcases hq with rfl | rfl | rfl <;> rfl
    rw [this, br q (by lia)]
  have tp : ∀ q, q < 42 → t.p q = b.p q := by
    intro q hq
    rw [et, eval_p I _ q]
    have h : ((56:ℕ) == q) = false := by simp only [beq_eq_false_iff_ne]; lia
    simp only [Stmt.writesP, Op.writesP, h, Bool.or_self]
  refine ⟨by rw [et]; exact bm, ?_, tr 15 (Or.inl rfl), tr 16 (Or.inr (Or.inl rfl)),
    tr 17 (Or.inr (Or.inr rfl)), ?_, ?_, ?_⟩
  · rw [et]
    simp only [eval, Op.exec, Function.update_apply]
    norm_num [b24, b2, b16, bm]
  · rw [tp 25 (by lia), bp 25 (by lia), a58]
  · rw [tp 23 (by lia), bp 23 (by lia), a23]
  · intro q hq h23 h25
    rw [tp q hq, bp q hq, ap q h25 h23]

end MatrixSenseRank.Testing.Supplement.Dev.Rec
end

section
/-! Halting of both programs on all inputs, their outputs on legitimate inputs, measurability. -/

set_option autoImplicit false
open scoped BigOperators
open Matrix MeasureTheory

namespace MatrixSenseRank.Testing.Supplement.Dev.Rec

/-! ### Straight-line cost -/

def Stmt.straight : Stmt → Bool
  | .op _ => true
  | .seq a b => Stmt.straight a && Stmt.straight b
  | _ => false

lemma cost_straight (I : ℤ → ℤ) (st : Stmt) (h : Stmt.straight st = true) (s : St) :
    cost I st s = st.len := by
  induction st generalizing s with
  | op o => rfl
  | seq a b ha hb =>
    simp only [Stmt.straight, Bool.and_eq_true] at h
    simp only [cost, Stmt.len, ha h.1, hb h.2]
  | loop => simp [Stmt.straight] at h
  | ifPos => simp [Stmt.straight] at h
  | dbl => simp [Stmt.straight] at h

lemma CB.straight {I : ℤ → ℤ} {K Lb : ℕ} (st : Stmt) (h : Stmt.straight st = true)
    (hw : ∀ q ∈ goodRegs, st.writesP q = false) : CB I K Lb st st.len :=
  ⟨hw, fun s _ => le_of_eq (cost_straight I st h s)⟩

/-! ### Sizes of the inputs -/

noncomputable def Rin (reals : List ℝ) : ℝ := 2 + (reals.map abs).sum

lemma abs_sum_nonneg (l : List ℝ) : 0 ≤ (l.map abs).sum :=
  List.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact abs_nonneg y

lemma two_le_Rin (l : List ℝ) : 2 ≤ Rin l := by
  have := abs_sum_nonneg l
  unfold Rin; linarith

lemma abs_getD_le (l : List ℝ) (k : ℕ) : |l.getD k 0| ≤ (l.map abs).sum := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    have := abs_sum_nonneg l
    cases k with
    | zero => simpa using this
    | succ k =>
      have := ih k
      have := abs_nonneg a
      simp only [List.getD_cons_succ, List.map_cons, List.sum_cons]
      linarith

lemma abs_initS (reals : List ℝ) (z : ℤ) : |(initS reals).m z| ≤ Rin reals := by
  have h2 := two_le_Rin reals
  simp only [initS]
  split
  · refine (abs_getD_le _ _).trans ?_
    unfold Rin; linarith
  · rw [abs_zero]; linarith

lemma natAbs_getD_le (l : List ℤ) (k : ℕ) : (l.getD k 0).natAbs ≤ (l.map Int.natAbs).sum := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      have := ih k
      simp only [List.getD_cons_succ, List.map_cons, List.sum_cons]
      lia

noncomputable def Min (ints : List ℤ) : ℕ := max 1 (ints.map Int.natAbs).sum

lemma natAbs_intMem (ints : List ℤ) (z : ℤ) : (intMem ints z).natAbs ≤ Min ints := by
  unfold Min intMem
  split
  · exact (natAbs_getD_le _ _).trans (le_max_right _ _)
  · simp

lemma Min_le (ints : List ℤ) (reals : List ℝ) : Min ints ≤ numericSize ints reals := by
  unfold Min numericSize
  lia

lemma numericSize_pos (ints : List ℤ) (reals : List ℝ) : 1 ≤ numericSize ints reals := by
  unfold numericSize; lia

lemma Rin_le (ints : List ℤ) (reals : List ℝ) : Rin reals ≤ 2 ^ (2 * numericSize ints reals) := by
  have h2 := two_le_Rin reals
  have h : Real.log (Rin reals) ≤ (numericSize ints reals : ℝ) := by
    refine (Nat.le_ceil (Real.log (Rin reals))).trans ?_
    exact_mod_cast (show ⌈Real.log (Rin reals)⌉₊ ≤ numericSize ints reals by
      unfold numericSize Rin; lia)
  have h4 : Real.exp 1 ≤ (2:ℝ) ^ 2 := by
    have := Real.exp_one_lt_d9
    norm_num; linarith
  calc Rin reals = Real.exp (Real.log (Rin reals)) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp (numericSize ints reals) := Real.exp_le_exp.2 h
    _ = Real.exp 1 ^ numericSize ints reals := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ ((2:ℝ) ^ 2) ^ numericSize ints reals := pow_le_pow_left₀ (Real.exp_pos _).le h4 _
    _ = 2 ^ (2 * numericSize ints reals) := (pow_mul _ _ _).symm

lemma dblCount_le {x : ℝ} {k : ℕ} (h : x ≤ 2 ^ k) : dblCount x ≤ k := by
  classical
  exact Nat.find_min' (two_pow_reach x) h

lemma le_two_pow_dblCount (x : ℝ) : x ≤ 2 ^ dblCount x := by
  classical
  exact Nat.find_spec (two_pow_reach x)

/-! ### Layout transport -/

lemma Lay.congr {n m T R : ℕ} {s t : St} (h : Lay n m T R s) (hp : ∀ q ∈ layRegs, t.p q = s.p q)
    (h15 : t.r 15 = s.r 15) (h16 : t.r 16 = s.r 16) (h17 : t.r 17 = s.r 17) : Lay n m T R t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [h15]; exact h.r15)
    | (rw [h16]; exact h.r16)
    | (rw [h17]; exact h.r17)
    | (rw [hp _ (by decide)]; first
        | exact h.p0 | exact h.p1 | exact h.p2 | exact h.p3 | exact h.p4 | exact h.p5
        | exact h.p6 | exact h.p7 | exact h.p8 | exact h.p9 | exact h.p10 | exact h.p11
        | exact h.p12 | exact h.p13 | exact h.p14 | exact h.p15 | exact h.p16 | exact h.p17
        | exact h.p18 | exact h.p19 | exact h.p20 | exact h.p21 | exact h.p22 | exact h.p24)

lemma layRegs_lt : ∀ q ∈ layRegs, q < 42 ∧ q ≠ 23 ∧ q ≠ 25 := by decide

/-! ### The common setup -/

lemma setupBases_regs (I : ℤ → ℤ) (s : St) :
    (eval I setupBases s).r 16 = 1 ∧ (eval I setupBases s).m = s.m := by
  refine ⟨?_, ?_⟩
  · simp [setupBases, eval, Op.exec, Function.update_apply]
  · simp only [setupBases, eval, Op.exec]

/-- State after dimensions, the choice of `R` (by `o`) and the bases. -/
noncomputable def start (o : Op) (ints : List ℤ) (reals : List ℝ) : St :=
  eval (intMem ints) setupBases
    (o.exec (intMem ints) (eval (intMem ints) setupDims (initS reals)))

structure StartFacts (ints : List ℤ) (reals : List ℝ) (s : St) : Prop where
  p1 : s.p 1 = intMem ints 0
  p2 : s.p 2 = intMem ints 1
  p3 : s.p 3 = intMem ints 2
  p4 : s.p 4 = ((intMem ints 0).toNat : ℤ) * intMem ints 1
  p5 : s.p 5 = ((intMem ints 1).toNat : ℤ) * intMem ints 1
  p9 : s.p 9 = 1
  p51 : s.p 51 = 0
  m : s.m = (initS reals).m
  r16 : s.r 16 = 1

lemma start_facts (o : Op) (ints : List ℤ) (reals : List ℝ)
    (hp : ∀ q ∈ [1, 2, 3, 4, 5, 9, 51], o.writesP q = false)
    (hm : ∀ (I : ℤ → ℤ) (s : St), (o.exec I s).m = s.m) :
    StartFacts ints reals (start o ints reals) := by
  obtain ⟨d1, d2, d3, d9, -, d4, d5, -, -, -, dm⟩ :=
    setupDims_val (intMem ints) (initS reals) rfl
  have d51 : (eval (intMem ints) setupDims (initS reals)).p 51 = 0 := by
    rw [eval_p _ setupDims 51 (by decide)]; rfl
  have keep : ∀ q ∈ [1, 2, 3, 4, 5, 9, 51], (start o ints reals).p q
      = (eval (intMem ints) setupDims (initS reals)).p q := by
    intro q hq
    have h : setupBases.writesP q = false := by
      revert q; decide
    unfold start
    rw [eval_p _ setupBases q h, Op.exec_p _ _ _ _ (hp q hq)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (setupBases_regs _ _).1⟩
  · rw [keep 1 (by decide), d1]
  · rw [keep 2 (by decide), d2]
  · rw [keep 3 (by decide), d3]
  · rw [keep 4 (by decide), d4]
  · rw [keep 5 (by decide), d5]
  · rw [keep 9 (by decide), d9]
  · rw [keep 51 (by decide), d51]
  · unfold start
    rw [(setupBases_regs _ _).2, hm, dm]

lemma start_good (o : Op) (ints : List ℤ) (reals : List ℝ) {s : St} (h : StartFacts ints reals s)
    (Lb : ℕ) : Good (Min ints * Min ints + 1) Lb s :=
  good_of_dims s (Min ints) (le_max_left _ _) _ _ _ (natAbs_intMem _ 0) (natAbs_intMem _ 1)
    (natAbs_intMem _ 2) h.p1 h.p2 h.p3 h.p4 h.p5 h.p9 (by rw [h.p51]; simp)

lemma setup_cost (ints : List ℤ) (reals : List ℝ) :
    cost (intMem ints) setupDims (initS reals) ≤ 8 * Min ints + 18 := by
  have h : ∀ k, (intMem ints k).toNat ≤ Min ints := fun k => by
    have := natAbs_intMem ints k
    lia
  exact setupDims_cost (initS reals) rfl trivial _ (h 0) (h 1)

/-! ### Target bounds for the doubling loop -/

lemma abs_acc {B : ℝ} (f : ℕ → ℝ) (K M : ℕ) (hK : K ≤ M) (hB : ∀ k, |f k| ≤ B) :
    |∑ k ∈ Finset.range K, f k * f k| ≤ M * B ^ 2 := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ k ∈ Finset.range K, |f k * f k| ≤ B ^ 2 := fun k _ => by
    rw [abs_mul, sq]
    exact mul_le_mul (hB k) (hB k) (abs_nonneg _) hB0
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (sq_nonneg _)

lemma size_pow (N M : ℕ) (R : ℝ) (hM : M ≤ N) (hR0 : 0 ≤ R) (hR : R ≤ 2 ^ (2 * N))
    (hN : 1 ≤ N) (c e f : ℕ) (hce : c + e + 2 * f ≤ 70) (C : ℝ) (hC : C ≤ 2 ^ c) :
    C * (M:ℝ) ^ e * R ^ f ≤ 2 ^ (70 * N) := by
  have hM' : (M:ℝ) ≤ 2 ^ N := by
    have : M ≤ 2 ^ N := hM.trans (Nat.lt_two_pow_self).le
    exact_mod_cast this
  have h1 : (M:ℝ) ^ e ≤ 2 ^ (N * e) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hM' _
  have h2 : R ^ f ≤ 2 ^ (2 * N * f) := by
    rw [pow_mul]; exact pow_le_pow_left₀ hR0 hR _
  have h3 : C ≤ 2 ^ (c * N) := hC.trans (pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_right _ hN))
  have h4 : C * (M:ℝ) ^ e * R ^ f ≤ 2 ^ (c * N) * 2 ^ (N * e) * 2 ^ (2 * N * f) :=
    mul_le_mul (mul_le_mul h3 h1 (by positivity) (by positivity)) h2 (by positivity)
      (by positivity)
  refine h4.trans ?_
  rw [← pow_add, ← pow_add]
  refine pow_le_pow_right₀ one_le_two ?_
  have : c * N + N * e + 2 * N * f = (c + e + 2 * f) * N := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ hce

set_option maxHeartbeats 1000000 in
lemma targetP_le (ints : List ℤ) (reals : List ℝ) {s : St} (h : StartFacts ints reals s) :
    (eval (intMem ints) preambleP s).r 12 ≤ 2 ^ (70 * numericSize ints reals) := by
  set M := Min ints with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM1' : (1:ℝ) ≤ M := by exact_mod_cast hM1
  set R := Rin reals with hRdef
  have hR2 : 2 ≤ R := two_le_Rin _
  have hmem : ∀ z, |s.m z| ≤ R := fun z => by rw [h.m]; exact abs_initS _ _
  have hp3 : (s.p 3).toNat ≤ M ∧ |((s.p 2 : ℤ) : ℝ)| ≤ M := by
    constructor
    · rw [h.p3]
      have := natAbs_intMem ints 2
      lia
    · rw [h.p2]
      have := natAbs_intMem ints 1
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast this
  have hY : |Yacc s| ≤ M * R ^ 2 := by
    unfold Yacc
    exact abs_acc (fun k => s.m (s.p 19 + k * s.p 6)) _ _ hp3.1 (fun k => hmem _)
  set B : ℝ := M * R ^ 2 with hB
  have hRB : R ≤ B := by
    have : R ≤ R ^ 2 := by nlinarith
    exact this.trans (le_mul_of_one_le_left (sq_nonneg _) hM1')
  have hB1 : 1 ≤ B := le_trans (by linarith) hRB
  obtain ⟨-, -, h12, -⟩ := preambleP_val (intMem ints) s h.p9
  rw [h12]
  set μ := Function.update s.m (s.p 24) (Yacc s) with hμ
  have hμB : ∀ z, |μ z| ≤ B := by
    intro z
    rw [hμ, Function.update_apply]
    split
    · exact hY
    · exact (hmem z).trans hRB
  set u : ℝ := 1 / (s.p 3 : ℝ) with hu
  have hu1 : |u| ≤ 1 := by
    rw [hu, abs_div, abs_one]
    rcases eq_or_ne (s.p 3) 0 with h0 | h0
    · simp [h0]
    · have : (1:ℝ) ≤ |((s.p 3 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs h0
      rw [div_le_one (by linarith)]
      exact this
  set S : ℝ := (Yacc s * u + μ 0 * μ 0 + μ 1 * μ 1) * 16 with hS
  have sq_le : ∀ z, |μ z * μ z| ≤ B ^ 2 := fun z => by
    rw [abs_mul, sq]; exact mul_le_mul (hμB z) (hμB z) (abs_nonneg _) (by linarith)
  have hSb : |S| ≤ 48 * B ^ 2 := by
    have a : |Yacc s * u| ≤ B ^ 2 := by
      rw [abs_mul]
      refine (mul_le_mul hY hu1 (abs_nonneg _) (by linarith)).trans ?_
      nlinarith
    rw [hS, abs_mul]
    have := (abs_add_le (Yacc s * u + μ 0 * μ 0) (μ 1 * μ 1)).trans
      (add_le_add (abs_add_le (Yacc s * u) (μ 0 * μ 0)) le_rfl)
    have h16 : |(16:ℝ)| = 16 := by norm_num
    rw [h16]
    linarith [sq_le 0, sq_le 1]
  have hq : |μ 2 * μ 2 * (μ 2 * μ 2)| ≤ B ^ 4 := by
    rw [abs_mul]
    have := mul_le_mul (sq_le 2) (sq_le 2) (abs_nonneg _) (sq_nonneg _)
    refine this.trans (le_of_eq (by ring))
  have main : 131072 * ((s.p 2 : ℤ) : ℝ) * S * S * (μ 2 * μ 2 * (μ 2 * μ 2))
      ≤ 131072 * (M:ℝ) * (48 * B ^ 2) * (48 * B ^ 2) * B ^ 4 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    have h131 : |(131072:ℝ)| = 131072 := by norm_num
    rw [h131]
    have h48 : 0 ≤ 48 * B ^ 2 := by positivity
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hp3.2 (by norm_num)) hSb
      (abs_nonneg _) (by positivity)) hSb (abs_nonneg _) (by positivity)) hq (abs_nonneg _)
      (by positivity)
  refine main.trans ?_
  have e : 131072 * (M:ℝ) * (48 * B ^ 2) * (48 * B ^ 2) * B ^ 4
      = (131072 * 2304) * (M:ℝ) ^ 9 * R ^ 16 := by rw [hB]; ring
  rw [e]
  exact size_pow _ _ _ (Min_le _ _) (by linarith) (Rin_le _ _) (numericSize_pos _ _)
    29 9 16 (by norm_num) _ (by norm_num)

set_option maxHeartbeats 1000000 in
lemma targetQ_le (ints : List ℤ) (reals : List ℝ) {s : St} (h : StartFacts ints reals s) :
    (eval (intMem ints) preambleQ s).r 12 ≤ 2 ^ (70 * numericSize ints reals) := by
  set M := Min ints with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM1' : (1:ℝ) ≤ M := by exact_mod_cast hM1
  set R := Rin reals with hRdef
  have hR2 : 2 ≤ R := two_le_Rin _
  have hmem : ∀ z, |s.m z| ≤ R := fun z => by rw [h.m]; exact abs_initS _ _
  have hp : (s.p 4).toNat ≤ M * M ∧ |((s.p 2 : ℤ) : ℝ)| ≤ M := by
    constructor
    · rw [h.p4]
      have h0 : (intMem ints 0).toNat ≤ M := by
        have := natAbs_intMem ints 0; lia
      have h1 : (intMem ints 1).toNat ≤ M := by
        have := natAbs_intMem ints 1; lia
      refine le_trans ?_ (Nat.mul_le_mul h0 h1)
      rw [Int.toNat_le]
      push_cast
      exact mul_le_mul_of_nonneg_left (by lia) (by positivity)
    · rw [h.p2]
      have := natAbs_intMem ints 1
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast this
  have hF : |Facc s| ≤ ((M * M : ℕ) : ℝ) * R ^ 2 := by
    unfold Facc
    exact abs_acc (fun k => s.m (2 + k * s.p 9)) _ _ hp.1 (fun k => hmem _)
  set B : ℝ := (M:ℝ) ^ 2 * R ^ 2 with hB
  have hFB : |Facc s| ≤ B := by
    refine hF.trans (le_of_eq ?_)
    rw [hB]; push_cast; ring
  have hRB : R ≤ B := by
    have : R ≤ R ^ 2 := by nlinarith
    exact this.trans (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hM1'))
  have hB1 : 1 ≤ B := le_trans (by linarith) hRB
  obtain ⟨-, h12, -⟩ := preambleQ_val (intMem ints) s h.p9
  rw [h12, h.r16]
  set μ := Function.update s.m (s.p 24) (Facc s) with hμ
  have hμB : ∀ z, |μ z| ≤ B := by
    intro z
    rw [hμ, Function.update_apply]
    split
    · exact hFB
    · exact (hmem z).trans hRB
  have sq_le : |μ 1 * μ 1| ≤ B ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul (hμB 1) (hμB 1) (abs_nonneg _) (by linarith)
  have hq : |μ 1 * μ 1 * (μ 1 * μ 1)| ≤ B ^ 4 := by
    rw [abs_mul]
    have := mul_le_mul sq_le sq_le (abs_nonneg _) (sq_nonneg _)
    refine this.trans (le_of_eq (by ring))
  have hF1 : |(Facc s + 1) * (Facc s + 1)| ≤ 4 * B ^ 2 := by
    have : |Facc s + 1| ≤ 2 * B := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one]; linarith
    rw [abs_mul]
    refine (mul_le_mul this this (abs_nonneg _) (by linarith)).trans (le_of_eq (by ring))
  have h2m : |((s.p 2 : ℤ) : ℝ) + ((s.p 2 : ℤ) : ℝ)| ≤ 2 * M := by
    refine (abs_add_le _ _).trans ?_
    linarith [hp.2]
  have main : (Facc s + 1) * (Facc s + 1) * (μ 1 * μ 1 * (μ 1 * μ 1))
        * (((s.p 2 : ℤ) : ℝ) + ((s.p 2 : ℤ) : ℝ)) + (((s.p 2 : ℤ) : ℝ) + ((s.p 2 : ℤ) : ℝ))
      ≤ 4 * B ^ 2 * B ^ 4 * (2 * M) + 2 * M := by
    refine add_le_add ?_ ((le_abs_self _).trans h2m)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hF1 hq (abs_nonneg _) (by positivity)) h2m (abs_nonneg _)
      (by positivity)
  refine main.trans ?_
  have h1 : (2:ℝ) * M ≤ 8 * M * B ^ 6 := by
    have : 1 ≤ B ^ 6 := one_le_pow₀ hB1
    nlinarith
  have e : 4 * B ^ 2 * B ^ 4 * (2 * (M:ℝ)) = 8 * M * B ^ 6 := by ring
  have e' : 16 * (M:ℝ) * B ^ 6 = 16 * (M:ℝ) ^ 13 * R ^ 12 := by rw [hB]; ring
  have := size_pow (numericSize ints reals) M R (Min_le _ _) (by linarith) (Rin_le _ _)
    (numericSize_pos _ _) 4 13 12 (by norm_num) 16 (by norm_num)
  linarith

/-! ### Cost on all inputs -/

lemma pow10 (N : ℕ) (hN : 1 ≤ N) (a : ℕ) (ha : a ≤ 10) : N ^ a ≤ N ^ 10 :=
  Nat.pow_le_pow_right hN ha

lemma K_le (M N : ℕ) (hN : 1 ≤ N) (h : M ≤ N) : M * M + 1 ≤ 2 * N ^ 2 := by
  have h1 : M * M ≤ N * N := Nat.mul_le_mul h h
  have h2 : 1 ≤ N * N := Nat.mul_le_mul hN hN
  rw [sq]; lia

lemma loop_total (N K : ℕ) (hN : 1 ≤ N) (hK : K ≤ 2 * N ^ 2) :
    70 * N * (600 * K ^ 4 * (70 * N + 1) + 3) + 2 ≤ 50000000 * N ^ 10 := by
  have h4 : K ^ 4 ≤ 16 * N ^ 8 := by
    refine (Nat.pow_le_pow_left hK 4).trans (le_of_eq (by ring))
  have h1 : 600 * K ^ 4 * (70 * N + 1) + 3 ≤ 681603 * N ^ 9 := by
    have a : 600 * K ^ 4 * (70 * N + 1) ≤ 600 * (16 * N ^ 8) * (71 * N) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) (by lia)
    have e : 600 * (16 * N ^ 8) * (71 * N) = 681600 * N ^ 9 := by ring
    have : 1 ≤ N ^ 9 := Nat.one_le_pow _ _ hN
    lia
  have h2 : 70 * N * (600 * K ^ 4 * (70 * N + 1) + 3) ≤ 70 * N * (681603 * N ^ 9) :=
    Nat.mul_le_mul_left _ h1
  have e : 70 * N * (681603 * N ^ 9) = 47712210 * N ^ 10 := by ring
  have : 1 ≤ N ^ 10 := Nat.one_le_pow _ _ hN
  lia

set_option maxHeartbeats 1000000 in
lemma PS_cost (ints : List ℤ) (reals : List ℝ) :
    cost (intMem ints) PS (initS reals) + 1 ≤ 1000000000 * numericSize ints reals ^ 10 := by
  set I := intMem ints with hI
  set N := numericSize ints reals with hN
  have hN1 : 1 ≤ N := numericSize_pos _ _
  set M := Min ints with hM
  have hMN : M ≤ N := Min_le _ _
  set K := M * M + 1 with hKdef
  have hK1 : 1 ≤ K := by lia
  have hK : K ≤ 2 * N ^ 2 := K_le M N hN1 hMN
  set Lb := 70 * N with hLb
  have c0 : cost I setupDims (initS reals) ≤ 8 * M + 18 := setup_cost ints reals
  have facts := start_facts (.pcopy 57 4) ints reals (by decide) (fun _ _ => rfl)
  have good : Good K Lb (start (.pcopy 57 4) ints reals) := start_good (.pcopy 57 4) ints reals facts Lb
  have hpre : CB I K Lb preambleP (33 * K ^ 3 + 40) := by
    have h1 : CB I K Lb (.op (.preal 4 3) ;; .op (.const 5 1) ;; .op (.div 5 5 4)) 3 :=
      CB.straight _ rfl (by decide)
    have h2 : CB I K Lb (mm 9 9 3 19 0 6 19 6 0 24 0 0) (33 * K ^ 3) :=
      CB.mm hK1 _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
    have h3 : CB I K Lb (.op (.load 6 24) ;; .op (.mul 6 6 5) ;; .op (.pset 56 0) ;;
        .op (.load 7 56) ;; .op (.mul 7 7 7) ;;
        .op (.pset 56 1) ;; .op (.load 8 56) ;; .op (.mul 8 8 8) ;; .op (.pset 56 2) ;;
        .op (.load 9 56) ;;
        .op (.add 6 6 7) ;; .op (.add 6 6 8) ;; .op (.const 10 16) ;; .op (.mul 6 6 10) ;;
        .op (.preal 11 2) ;; .op (.const 12 131072) ;; .op (.mul 12 12 11) ;; .op (.mul 12 12 6) ;;
        .op (.mul 12 12 6) ;; .op (.mul 9 9 9) ;; .op (.mul 9 9 9) ;; .op (.mul 12 12 9)) 22 :=
      CB.straight _ rfl (by decide)
    refine ⟨?_, ?_⟩
    · intro q hq
      have a := h1.1 q hq
      have b := h2.1 q hq
      have c := h3.1 q hq
      simp only [Stmt.writesP, Bool.or_eq_false_iff] at a c
      simp only [preambleP, Stmt.writesP, Bool.or_eq_false_iff]
      exact ⟨a.1, a.2.1, a.2.2, b, c⟩
    · intro s hs
      have e : cost I preambleP s
          = 3 + (cost I (mm 9 9 3 19 0 6 19 6 0 24 0 0)
              (eval I (.op (.preal 4 3) ;; .op (.const 5 1) ;; .op (.div 5 5 4)) s) + 22) := by
        simp only [preambleP, cost, eval]
        lia
      have := h2.2 _ (hs.keep (I := I) _ h1.1)
      lia
  have g1 : Good K Lb (eval I preambleP (start (.pcopy 57 4) ints reals)) := good.keep _ hpre.1
  have c1 := hpre.2 _ good
  set s1 := eval I preambleP (start (.pcopy 57 4) ints reals) with hs1
  have hL : dblCount (s1.r 12) ≤ Lb := dblCount_le (targetP_le ints reals facts)
  set s2 := eval I (.dbl 13 12 14 51) s1 with hs2
  have g2 : Good K Lb s2 := by
    have P : ∀ q, q ≠ 51 → s2.p q = s1.p q := fun q hq => by
      rw [hs2]
      exact eval_p I (.dbl 13 12 14 51) q (by simp [Stmt.writesP, Ne.symm hq]) s1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [P 1 (by lia)]; exact g1.g1
    · rw [P 2 (by lia)]; exact g1.g2
    · rw [P 3 (by lia)]; exact g1.g3
    · rw [P 4 (by lia)]; exact g1.g4
    · rw [P 5 (by lia)]; exact g1.g5
    · rw [P 9 (by lia)]; exact g1.g9
    · have : s2.p 51 = (dblCount (s1.r 12) : ℤ) := by
        rw [hs2]; simp [eval, dblSt]
      rw [this, Int.toNat_natCast]; exact hL
  have hloop : CB I K Lb (.op (.pset 52 0) ;; .loop 52 51 iterBody)
      (Lb * (600 * K ^ 4 * (Lb + 1) + 3) + 2) :=
    CB.loop (iter_cost hK1) (regs_ge 52 (by lia) (by lia)) (by lia)
      (iter_nw _ (Or.inl rfl)) (iter_nw _ (Or.inr rfl)) (fun s hs => hs.gL)
  have c3 := hloop.2 s2 g2
  have total : cost I PS (initS reals)
      = cost I setupDims (initS reals) + (1 + (cost I setupBases
          ((Op.pcopy 57 4).exec I (eval I setupDims (initS reals))) +
        (cost I preambleP (start (.pcopy 57 4) ints reals) + (cost I (.dbl 13 12 14 51) s1 +
        cost I (.op (.pset 52 0) ;; .loop 52 51 iterBody) s2)))) := by
    rfl
  have cb : cost I setupBases ((Op.pcopy 57 4).exec I (eval I setupDims (initS reals))) = 18 :=
    cost_straight I setupBases rfl _
  have cd : cost I (.dbl 13 12 14 51) s1 = 5 * dblCount (s1.r 12) + 4 := rfl
  have l := loop_total N K hN1 hK
  rw [← hLb] at l
  have hK3 : K ^ 3 ≤ 8 * N ^ 10 := by
    refine (Nat.pow_le_pow_left hK 3).trans ?_
    have e : (2 * N ^ 2) ^ 3 = 8 * N ^ 6 := by ring
    rw [e]
    exact Nat.mul_le_mul_left _ (pow10 N hN1 6 (by lia))
  have hN10 : N ≤ N ^ 10 := by
    have := pow10 N hN1 1 (by lia)
    rwa [pow_one] at this
  have h110 : 1 ≤ N ^ 10 := Nat.one_le_pow _ _ hN1
  rw [total, cb, cd]
  lia

set_option maxHeartbeats 1000000 in
lemma QS_cost (ints : List ℤ) (reals : List ℝ) :
    cost (intMem ints) QS (initS reals) + 1 ≤ 1000000000 * numericSize ints reals ^ 10 := by
  set I := intMem ints with hI
  set N := numericSize ints reals with hN
  have hN1 : 1 ≤ N := numericSize_pos _ _
  set M := Min ints with hM
  have hMN : M ≤ N := Min_le _ _
  set K := M * M + 1 with hKdef
  have hK1 : 1 ≤ K := by lia
  have hK : K ≤ 2 * N ^ 2 := K_le M N hN1 hMN
  set Lb := 70 * N with hLb
  have c0 : cost I setupDims (initS reals) ≤ 8 * M + 18 := setup_cost ints reals
  have facts := start_facts (.padd 57 1 2) ints reals (by decide) (fun _ _ => rfl)
  have good : Good K Lb (start (.padd 57 1 2) ints reals) :=
    start_good (.padd 57 1 2) ints reals facts Lb
  have hpre : CB I K Lb preambleQ (33 * K ^ 3 + 40) := by
    have h1 : CB I K Lb (.op (.psub 25 8 1) ;; .op (.pset 23 2)) 2 :=
      CB.straight _ rfl (by decide)
    have h2 : CB I K Lb (mm 9 9 4 23 0 9 23 9 0 24 0 0) (33 * K ^ 3) :=
      CB.mm hK1 _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
    have h3 : CB I K Lb (.op (.load 6 24) ;;
        .op (.pset 56 1) ;; .op (.load 9 56) ;; .op (.preal 11 2) ;; .op (.add 11 11 11) ;;
        .op (.add 6 6 16) ;; .op (.mul 6 6 6) ;; .op (.mul 9 9 9) ;; .op (.mul 9 9 9) ;;
        .op (.mul 6 6 9) ;; .op (.mul 6 6 11) ;; .op (.add 12 6 11)) 12 :=
      CB.straight _ rfl (by decide)
    refine ⟨?_, ?_⟩
    · intro q hq
      have a := h1.1 q hq
      have b := h2.1 q hq
      have c := h3.1 q hq
      simp only [Stmt.writesP, Bool.or_eq_false_iff] at a c
      simp only [preambleQ, Stmt.writesP, Bool.or_eq_false_iff]
      exact ⟨a.1, a.2, b, c⟩
    · intro s hs
      have e : cost I preambleQ s
          = 2 + (cost I (mm 9 9 4 23 0 9 23 9 0 24 0 0)
              (eval I (.op (.psub 25 8 1) ;; .op (.pset 23 2)) s) + 12) := by
        simp only [preambleQ, cost, eval]
        lia
      have := h2.2 _ (hs.keep (I := I) _ h1.1)
      lia
  have g1 : Good K Lb (eval I preambleQ (start (.padd 57 1 2) ints reals)) := good.keep _ hpre.1
  have c1 := hpre.2 _ good
  set s1 := eval I preambleQ (start (.padd 57 1 2) ints reals) with hs1
  have hL : dblCount (s1.r 12) ≤ Lb := dblCount_le (targetQ_le ints reals facts)
  set s2 := eval I (.dbl 13 12 14 51) s1 with hs2
  have g2 : Good K Lb s2 := by
    have P : ∀ q, q ≠ 51 → s2.p q = s1.p q := fun q hq => by
      rw [hs2]
      exact eval_p I (.dbl 13 12 14 51) q (by simp [Stmt.writesP, Ne.symm hq]) s1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [P 1 (by lia)]; exact g1.g1
    · rw [P 2 (by lia)]; exact g1.g2
    · rw [P 3 (by lia)]; exact g1.g3
    · rw [P 4 (by lia)]; exact g1.g4
    · rw [P 5 (by lia)]; exact g1.g5
    · rw [P 9 (by lia)]; exact g1.g9
    · have : s2.p 51 = (dblCount (s1.r 12) : ℤ) := by
        rw [hs2]; simp [eval, dblSt]
      rw [this, Int.toNat_natCast]; exact hL
  have htail : CB I K Lb (rankStep 23 ;; lin 1 16 9 16 9 20 8 15 ;; lin 2 15 9 15 9 25 8 15)
      (400 * K ^ 4 * (Lb + 1) + (16 * K + 16 * K)) :=
    (rank_cost hK1 23).seq ((CB.lin hK1 _ _ _ _ _ _ _ _ (by decide)).seq
      (CB.lin hK1 _ _ _ _ _ _ _ _ (by decide)))
  have c3 := htail.2 s2 g2
  have total : cost I QS (initS reals)
      = cost I setupDims (initS reals) + (1 + (cost I setupBases
          ((Op.padd 57 1 2).exec I (eval I setupDims (initS reals))) +
        (cost I preambleQ (start (.padd 57 1 2) ints reals) + (cost I (.dbl 13 12 14 51) s1 +
        cost I (rankStep 23 ;; lin 1 16 9 16 9 20 8 15 ;; lin 2 15 9 15 9 25 8 15) s2)))) := by
    rfl
  have cb : cost I setupBases ((Op.padd 57 1 2).exec I (eval I setupDims (initS reals))) = 18 :=
    cost_straight I setupBases rfl _
  have cd : cost I (.dbl 13 12 14 51) s1 = 5 * dblCount (s1.r 12) + 4 := rfl
  have l := loop_total N K hN1 hK
  rw [← hLb] at l
  have l' : 400 * K ^ 4 * (Lb + 1) ≤ 50000000 * N ^ 10 := by
    have h1 : 400 * K ^ 4 * (Lb + 1) ≤ 600 * K ^ 4 * (Lb + 1) + 3 := by
      have : 400 * K ^ 4 * (Lb + 1) ≤ 600 * K ^ 4 * (Lb + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by lia))
      lia
    have h2 : 600 * K ^ 4 * (Lb + 1) + 3 ≤ Lb * (600 * K ^ 4 * (Lb + 1) + 3) :=
      Nat.le_mul_of_pos_left _ (by lia)
    lia
  have hK3 : K ^ 3 ≤ 8 * N ^ 10 := by
    refine (Nat.pow_le_pow_left hK 3).trans ?_
    have e : (2 * N ^ 2) ^ 3 = 8 * N ^ 6 := by ring
    rw [e]
    exact Nat.mul_le_mul_left _ (pow10 N hN1 6 (by lia))
  have hK0 : K ≤ 2 * N ^ 10 := hK.trans (Nat.mul_le_mul_left _ (pow10 N hN1 2 (by lia)))
  have hN10 : N ≤ N ^ 10 := by
    have := pow10 N hN1 1 (by lia)
    rwa [pow_one] at this
  have h110 : 1 ≤ N ^ 10 := Nat.one_le_pow _ _ hN1
  rw [total, cb, cd]
  lia

/-! ### Halting -/

lemma halting (st : Stmt) (hwf : st.WF)
    (hc : ∀ (ints : List ℤ) (reals : List ℝ),
      cost (intMem ints) st (initS reals) + 1 ≤ 1000000000 * numericSize ints reals ^ 10) :
    PolynomialHalting (prog st) 1000000000 10 := by
  refine ⟨?_, by norm_num, fun ints reals ω => ?_⟩
  · have g := good_prog st
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := g i hi
      revert this
      cases i with
      | core c => cases c <;> simp [GoodInstr]
      | _ => simp [GoodInstr]
    · have := g i hi
      revert this
      cases i with
      | core c => cases c <;> simp [GoodInstr]
      | _ => simp [GoodInstr]
  · exact (run_prog st hwf ints reals ω _ (hc ints reals)).1

lemma PS_halting : PolynomialHalting (prog PS) 1000000000 10 := halting PS PS_wf PS_cost
lemma QS_halting : PolynomialHalting (prog QS) 1000000000 10 := halting QS QS_wf QS_cost

/-- The memory computed by the machine within the work bound. -/
lemma machine_mem (st : Stmt) (hwf : st.WF) (ints : List ℤ) (reals : List ℝ) (ω : ℕ → Bool)
    (hc : cost (intMem ints) st (initS reals) + 1 ≤ 1000000000 * numericSize ints reals ^ 10) :
    (machineState (prog st) 1000000000 10 ints reals ω).core.mem
      = (eval (intMem ints) st (initS reals)).m :=
  (run_prog st hwf ints reals ω _ hc).2

end MatrixSenseRank.Testing.Supplement.Dev.Rec
end

section
/-! Outputs of both programs on legitimate inputs, and measurability. -/

set_option autoImplicit false
open scoped BigOperators
open Matrix MeasureTheory

namespace MatrixSenseRank.Testing.Supplement.Dev.Rec

variable {n m T : ℕ}

/-! ### The recovery program -/

set_option maxHeartbeats 2000000 in
lemma PS_out (σ δ : ℝ) (s : Fin T → Observation n m) :
    ∃ L : ℕ, L ≤ 70 * numericSize [(n : ℤ), (m : ℤ), (T : ℤ)] (recoveryInputs σ δ s) ∧
      131072 * (m : ℝ) * (16 * ((T : ℝ)⁻¹ * (∑ t, (s t).2 ^ 2) + σ ^ 2 + δ ^ 2)) ^ 2 * (δ⁻¹) ^ 4
          ≤ 2 ^ L ∧
        NegAt (eval (intMem [(n : ℤ), (m : ℤ), (T : ℤ)]) PS (initS (recoveryInputs σ δ s))).m
          (iht (fun t => (s t).1) (fun t => (s t).2) L L) := by
  set G : Fin T → Matrix (Fin n) (Fin m) ℝ := fun t => (s t).1 with hG
  set y : Fin T → ℝ := fun t => (s t).2 with hy
  set ints : List ℤ := [(n : ℤ), (m : ℤ), (T : ℤ)] with hints
  set reals := recoveryInputs σ δ s with hreals
  set I := intMem ints with hI
  have I0 : I 0 = n := by simp [hI, hints, intMem]
  have I1 : I 1 = m := by simp [hI, hints, intMem]
  have I2 : I 2 = T := by simp [hI, hints, intMem]
  obtain ⟨d1, d2, d3, d9, d8, d4, d5, d6, d7, d0, dm⟩ := setupDims_val I (initS reals) rfl
  rw [I0] at d1 d4 d6
  rw [I1] at d2 d4 d5 d6 d7
  rw [I2] at d3
  simp only [Int.toNat_natCast] at d4 d5 d6
  set a := eval I setupDims (initS reals) with ha
  set b := (Op.pcopy 57 4).exec I a with hb
  have bp : ∀ q, q ≠ 57 → b.p q = a.p q := fun q hq => by
    rw [hb]; exact Function.update_of_ne hq _ _
  have b57 : b.p 57 = ((n * m : ℕ) : ℤ) := by
    rw [hb]; simp only [Op.exec, Function.update_self, d4]; push_cast; ring
  have sb := setupBases_val I b n m T (n * m)
    (by rw [bp 0 (by lia), d0]) (by rw [bp 1 (by lia), d1]) (by rw [bp 2 (by lia), d2])
    (by rw [bp 3 (by lia), d3]) (by rw [bp 4 (by lia), d4]; push_cast; ring)
    (by rw [bp 5 (by lia), d5]; push_cast; ring) (by rw [bp 6 (by lia), d6]; push_cast; ring)
    (by rw [bp 7 (by lia), d7]) (by rw [bp 8 (by lia), d8]) (by rw [bp 9 (by lia), d9]) b57
  set c := eval I setupBases b with hc
  obtain ⟨lay, cm⟩ := sb
  have cm' : c.m = (initS reals).m := by
    rw [cm]; exact dm
  have dat : Dat c.m G y := by
    rw [cm']; exact dat_init σ δ s
  have neg : ∀ k : ℕ, c.m (-1 - (k : ℤ)) = 0 := by
    intro k
    rw [cm']
    simp only [initS]
    rw [if_neg (by lia)]
  -- preamble
  obtain ⟨em, e5, e12, e15, e16, e17, ep⟩ := preambleP_val I c lay.p9
  set e := eval I preambleP c with he
  have laye : Lay n m T (n * m) e :=
    lay.congr (fun q hq => ep q (layRegs_lt q hq).1) e15 e16 e17
  have p24neg : c.p 24 < -((n * m : ℕ) : ℤ) := by rw [lay.p24]; lia
  have mu : ∀ z : ℤ, -((n * m : ℕ) : ℤ) ≤ z → e.m z = c.m z := by
    intro z hz
    rw [em]; exact Function.update_of_ne (by lia) _ _
  have Y : Yacc c = ∑ t, y t ^ 2 := by
    unfold Yacc
    rw [lay.p3, Int.toNat_natCast, Finset.sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    have key : c.m (c.p 19 + (t.val : ℤ) * c.p 6) = y t := by
      have h := dat.2 t
      have a : c.p 19 + (t.val : ℤ) * c.p 6
          = 3 + (t.val : ℤ) * (((n * m : ℕ) : ℤ) + 1) + ((n * m : ℕ) : ℤ) := by
        rw [lay.p19, lay.p6]; ring
      rw [a]; exact h
    rw [key, sq]
  have mu0 : e.m 0 = σ := by
    rw [mu 0 (by lia), cm']; simp [initS, hreals, recoveryInputs]
  have mu1 : e.m 1 = δ := by
    rw [mu 1 (by lia), cm']; simp [initS, hreals, recoveryInputs]
  have mu2 : e.m 2 = δ⁻¹ := by
    rw [mu 2 (by lia), cm']; simp [initS, hreals, recoveryInputs]
  rw [← em, mu0, mu1, mu2, lay.p3, lay.p2, Y] at e12
  have e5' : e.r 5 = (T : ℝ)⁻¹ := by
    rw [e5, lay.p3, one_div, Int.cast_natCast]
  -- doubling
  set L := dblCount (e.r 12) with hLdef
  set f := eval I (.dbl 13 12 14 51) e with hf
  have fm : f.m = e.m := rfl
  have f51 : f.p 51 = L := by rw [hf]; simp [eval, dblSt, hLdef]
  have f5 : f.r 5 = (T : ℝ)⁻¹ := by
    rw [hf, eval_r I (.dbl 13 12 14 51) 5 rfl, e5']
  have layf : Lay n m T (n * m) f := laye.frame I _ (by decide) ⟨rfl, rfl, rfl⟩
  have facts := start_facts (.pcopy 57 4) ints reals (by decide) (fun _ _ => rfl)
  have hLle : L ≤ 70 * numericSize ints reals := dblCount_le (targetP_le ints reals facts)
  refine ⟨L, hLle, ?_, ?_⟩
  · have h := le_two_pow_dblCount (e.r 12)
    rw [← hLdef] at h
    refine le_trans (le_of_eq ?_) h
    rw [e12, one_div, Int.cast_natCast, Int.cast_natCast]
    ring
  · set g := Op.exec I (.pset 52 0) f with hg
    have layg : Lay n m T (n * m) g := layf.op I (.pset 52 0) (by decide) ⟨rfl, rfl, rfl⟩
    have gm' : g.m = e.m := fm
    have g51 : g.p 51 = L := by
      rw [← f51, hg]; exact eval_p I (.op (.pset 52 0)) 51 rfl f
    have g52 : g.p 52 = 0 := by rw [hg]; simp only [Op.exec, Function.update_self, Int.cast_zero]
    have g5 : g.r 5 = (T : ℝ)⁻¹ := f5
    have J := loop_val (I := I) (i := 52) (nn := 51) (body := iterBody) (s := g)
      (fun k u => Lay n m T (n * m) u ∧ Dat u.m G y ∧ NegAt u.m (iht G y L k) ∧ u.p 51 = L ∧
        u.r 5 = (T : ℝ)⁻¹) L (by rw [g51, g52]; simp)
      ⟨layg, by rw [gm']; exact dat.congr (fun z hz => mu z (by lia)), by
        intro i j
        have hk := idx_lt i.isLt j.isLt
        rw [gm']
        have z1 := mu (-1 - ((i.val * m + j.val : ℕ) : ℤ)) (by omega)
        refine z1.trans ((neg _).trans ?_)
        rw [iht.eq_1, Matrix.zero_apply], g51, g5⟩
      (by
        intro k _ u hu
        obtain ⟨lu, du, nu, u51, u5⟩ := hu
        have h : Lay n m T (n * m) (eval I iterBody u) ∧ Dat (eval I iterBody u).m G y ∧
            NegAt (eval I iterBody u).m (rankOne (gradZ G y (iht G y L k)) L) ∧
            (eval I iterBody u).p 51 = L ∧ (eval I iterBody u).r 5 = (T : ℝ)⁻¹ :=
          iter_val I u lu G y du _ nu L u51 u5
        generalize eval I iterBody u = v at h ⊢
        obtain ⟨l', d', n', q51, r5⟩ := h
        refine ⟨?_, d', ?_, ?_, r5⟩
        · exact l'.op I (.pinc 52) (by decide) ⟨rfl, rfl, rfl⟩
        · rw [iht.eq_2]; exact n'
        · rw [← q51]; exact eval_p I (.op (.pinc 52)) 51 rfl _)
    have et : eval I PS (initS reals) = eval I (.loop 52 51 iterBody) g := by rfl
    rw [et]
    exact J.2.2.1

/-! ### The truncation program -/

lemma encM_init (tol : ℝ) (M : Mat n m) :
    MatAt (initS ([tol, tol⁻¹] ++ encodeMatrix M)).m 2 M := by
  intro i j
  have h := idx_lt i.isLt j.isLt
  have e : (2 : ℤ) + ((i.val * m + j.val : ℕ) : ℤ) = ((2 + (i.val * m + j.val) : ℕ) : ℤ) := by
    push_cast; ring
  rw [e, initS_m_nat, List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
    Nat.add_sub_cancel_left]
  exact encM_getD M i j

lemma ip_eq_sum_flat (M : Matrix (Fin n) (Fin m) ℝ) :
    ip M M = ∑ k ∈ Finset.range (n * m), flat M k * flat M k := (sum_flat_ip M M).symm

set_option maxHeartbeats 2000000 in
lemma QS_out (tol : ℝ) (M : Mat n m) :
    ∃ L : ℕ, 2 * (m : ℝ) + 2 * m * (ip M M + 1) ^ 2 * (tol⁻¹) ^ 4 ≤ 2 ^ L ∧
      (∀ i : Fin n, (eval (intMem [(n : ℤ), (m : ℤ)]) QS
          (initS ([tol, tol⁻¹] ++ encodeMatrix M))).m (-1 - (i.val : ℤ)) = leftv M L i) ∧
      ∀ j : Fin m, (eval (intMem [(n : ℤ), (m : ℤ)]) QS
          (initS ([tol, tol⁻¹] ++ encodeMatrix M))).m (-1 - ((n + j.val : ℕ) : ℤ))
            = bestv M L j := by
  set ints : List ℤ := [(n : ℤ), (m : ℤ)] with hints
  set reals := [tol, tol⁻¹] ++ encodeMatrix M with hreals
  set I := intMem ints with hI
  have I0 : I 0 = n := by simp [hI, hints, intMem]
  have I1 : I 1 = m := by simp [hI, hints, intMem]
  have I2 : I 2 = 0 := by simp [hI, hints, intMem]
  obtain ⟨d1, d2, d3, d9, d8, d4, d5, d6, d7, d0, dm⟩ := setupDims_val I (initS reals) rfl
  rw [I0] at d1 d4 d6
  rw [I1] at d2 d4 d5 d6 d7
  rw [I2] at d3
  simp only [Int.toNat_natCast] at d4 d5 d6
  set a := eval I setupDims (initS reals) with ha
  set b := (Op.padd 57 1 2).exec I a with hb
  have bp : ∀ q, q ≠ 57 → b.p q = a.p q := fun q hq => by
    rw [hb]; exact Function.update_of_ne hq _ _
  have b57 : b.p 57 = ((n + m : ℕ) : ℤ) := by
    rw [hb]; simp only [Op.exec, Function.update_self, d1, d2]; push_cast; ring
  have sb := setupBases_val I b n m 0 (n + m)
    (by rw [bp 0 (by lia), d0]) (by rw [bp 1 (by lia), d1]) (by rw [bp 2 (by lia), d2])
    (by rw [bp 3 (by lia), d3]; rfl) (by rw [bp 4 (by lia), d4]; push_cast; ring)
    (by rw [bp 5 (by lia), d5]; push_cast; ring) (by rw [bp 6 (by lia), d6]; push_cast; ring)
    (by rw [bp 7 (by lia), d7]) (by rw [bp 8 (by lia), d8]) (by rw [bp 9 (by lia), d9]) b57
  set c := eval I setupBases b with hc
  obtain ⟨lay, cm⟩ := sb
  have cm' : c.m = (initS reals).m := by
    rw [cm]; exact dm
  have Z0 : MatAt c.m 2 M := by rw [cm']; exact encM_init tol M
  obtain ⟨em, e12, e15, e16, e17, e58, e23, ep⟩ := preambleQ_val I c lay.p9
  set e := eval I preambleQ c with he
  have laye : Lay n m 0 (n + m) e :=
    lay.congr (fun q hq => ep q (layRegs_lt q hq).1 (layRegs_lt q hq).2.1 (layRegs_lt q hq).2.2)
      e15 e16 e17
  have p24neg : c.p 24 < 0 := by rw [lay.p24]; lia
  have mu : ∀ z : ℤ, 0 ≤ z → e.m z = c.m z := by
    intro z hz
    rw [em]; exact Function.update_of_ne (by lia) _ _
  have F : Facc c = ip M M := by
    unfold Facc
    rw [lay.p4, Int.toNat_natCast, ip_eq_sum_flat]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨i, j, rfl⟩ := split_idx (Finset.mem_range.1 hk)
    have key : c.m (2 + ((i.val * m + j.val : ℕ) : ℤ) * c.p 9) = flat M (i.val * m + j.val) := by
      rw [lay.p9, mul_one, flat_idx]; exact Z0 i j
    rw [key]
  have mu1 : e.m 1 = tol⁻¹ := by
    rw [mu 1 (by lia), cm']; simp [initS, hreals]
  rw [← em, mu1, F, lay.r16, lay.p2] at e12
  set L := dblCount (e.r 12) with hLdef
  set f := eval I (.dbl 13 12 14 51) e with hf
  have fm : f.m = e.m := rfl
  have f51 : f.p 51 = L := by rw [hf]; simp [eval, dblSt, hLdef]
  have layf : Lay n m 0 (n + m) f := laye.frame I _ (by decide) ⟨rfl, rfl, rfl⟩
  have f23 : f.p 23 = 2 := by
    rw [hf, eval_p I (.dbl 13 12 14 51) 23 (by decide), e23]
  have f58 : f.p 25 = -1 - (n : ℤ) := by
    rw [hf, eval_p I (.dbl 13 12 14 51) 25 (by decide), e58, lay.p8, lay.p1]
  have Zf : MatAt f.m 2 M := by
    intro i j
    rw [fm, mu _ (by lia)]
    exact Z0 i j
  obtain ⟨g, hg⟩ : ∃ g, g = eval I (rankStep 23) f := ⟨_, rfl⟩
  have v := rankStep_val I 23 (by lia) f layf M 2 f23 (by unfold scHi; lia) Zf L f51
  rw [← hg] at v
  obtain ⟨B, W, -, layg, -⟩ := v
  have g58 : g.p 25 = -1 - (n : ℤ) := by
    rw [hg, eval_p I (rankStep 23) 25 rfl, f58]
  have y16 : g.p 16 = f.p 16 := by rw [layg.p16, layf.p16]
  have y15 : g.p 15 = f.p 15 := by rw [layg.p15, layf.p15]
  have f16 := layf.p16
  have f15 := layf.p15
  have nm0 : (0 : ℤ) ≤ (n : ℤ) * m := by positivity
  have mm0 : (0 : ℤ) ≤ (m : ℤ) * m := by positivity
  obtain ⟨u, hu⟩ : ∃ u, u = eval I (lin 1 16 9 16 9 20 8 15) g := ⟨_, rfl⟩
  have layu : Lay n m 0 (n + m) u := hu ▸ lay_lin layg I _ _ _ _ _ _ _ _
  have v1 := lin_rm I 1 16 9 16 9 20 8 15 (by lia) g n layg.p1 (-1) (-1) (Or.inr rfl)
    (by intro i _; rw [layg.p20, layg.p8]; ring)
    (fun i => ext1 (leftv M L) i) (fun i => ext1 (leftv M L) i)
    (by intro i hi; rw [← W.nat i hi, y16, layg.p9, mul_one])
    (by intro i hi; rw [← W.nat i hi, y16, layg.p9, mul_one])
    (by intro i hi i' hi' _; rw [y16, layg.p9, f16]; push_cast; lia)
    (by intro i hi i' hi' _; rw [y16, layg.p9, f16]; push_cast; lia)
  rw [← hu] at v1
  have u58 : u.p 25 = -1 - (n : ℤ) := by
    rw [hu, eval_p I (lin 1 16 9 16 9 20 8 15) 25 rfl, g58]
  have u15 : u.p 15 = f.p 15 := by rw [layu.p15, layf.p15]
  have Bu : ∀ j < m, u.m (u.p 15 + (j : ℤ)) = ext1 (bestv M L) j := by
    intro j hj
    have far : ∀ i < n, u.p 15 + (j : ℤ) ≠ -1 + (-1) * (i : ℤ) := by
      intro i hi
      rw [u15, f15]; push_cast; lia
    rw [v1.2 (u.p 15 + (j : ℤ)) far, u15]
    exact B.nat j hj
  obtain ⟨w, hw⟩ : ∃ w, w = eval I (lin 2 15 9 15 9 25 8 15) u := ⟨_, rfl⟩
  have v2 := lin_rm I 2 15 9 15 9 25 8 15 (by lia) u m layu.p2 (-1 - (n : ℤ)) (-1) (Or.inr rfl)
    (by intro j _; rw [u58, layu.p8]; ring)
    (fun j => ext1 (bestv M L) j) (fun j => ext1 (bestv M L) j)
    (by intro j hj; rw [layu.p9, mul_one, Bu j hj])
    (by intro j hj; rw [layu.p9, mul_one, Bu j hj])
    (by intro j hj j' hj' _; rw [u15, layu.p9, f15]; push_cast; lia)
    (by intro j hj j' hj' _; rw [u15, layu.p9, f15]; push_cast; lia)
  rw [← hw] at v2
  have et : eval I QS (initS reals) = w := by rw [hw, hu, hg]; rfl
  refine ⟨L, ?_, ?_, ?_⟩
  · have h := le_two_pow_dblCount (e.r 12)
    rw [← hLdef] at h
    refine le_trans (le_of_eq ?_) h
    rw [e12, Int.cast_natCast]
    ring
  · intro i
    rw [et, v2.2 _ (fun j hj => by omega)]
    have := v1.1 i.val i.isLt
    have a : (-1 : ℤ) + (-1) * (i.val : ℤ) = -1 - (i.val : ℤ) := by ring
    rw [a] at this
    rw [this, layg.r15, zero_mul, add_zero, ext1_fin]
  · intro j
    have := v2.1 j.val j.isLt
    have a : (-1 - (n : ℤ)) + (-1) * (j.val : ℤ) = -1 - ((n + j.val : ℕ) : ℤ) := by
      push_cast; ring
    rw [a] at this
    rw [et, this, layu.r15, zero_mul, add_zero, ext1_fin]

/-! ### Outputs of `recover` and `numericalTruncation` -/

lemma recover_eq (σ δ : ℝ) (s : Fin T → Observation n m) (ω : ℕ → Bool) :
    ∃ L : ℕ, L ≤ 70 * numericSize [(n : ℤ), (m : ℤ), (T : ℤ)] (recoveryInputs σ δ s) ∧
      131072 * (m : ℝ) * (16 * ((T : ℝ)⁻¹ * (∑ t, (s t).2 ^ 2) + σ ^ 2 + δ ^ 2)) ^ 2 * (δ⁻¹) ^ 4
          ≤ 2 ^ L ∧
        recover (prog PS) 1000000000 10 σ δ s ω
          = iht (fun t => (s t).1) (fun t => (s t).2) L L := by
  obtain ⟨L, hle, hL, h⟩ := PS_out σ δ s
  refine ⟨L, hle, hL, ?_⟩
  funext i j
  show (machineState (prog PS) 1000000000 10 [(n : ℤ), (m : ℤ), (T : ℤ)] (recoveryInputs σ δ s)
    ω).core.mem (-1 - ((i.val * m + j.val : ℕ) : ℤ)) = _
  rw [machine_mem PS PS_wf _ _ _ (PS_cost _ _)]
  exact h i j

lemma truncation_eq (tol : ℝ) (M : Mat n m) (ω : ℕ → Bool) :
    ∃ L : ℕ, 2 * (m : ℝ) + 2 * m * (ip M M + 1) ^ 2 * (tol⁻¹) ^ 4 ≤ 2 ^ L ∧
      numericalTruncation (prog QS) 1000000000 10 tol M ω = rankOne M L := by
  obtain ⟨L, hL, h1, h2⟩ := QS_out tol M
  refine ⟨L, hL, ?_⟩
  funext i j
  show (machineState (prog QS) 1000000000 10 [(n : ℤ), (m : ℤ)] ([tol, tol⁻¹] ++ encodeMatrix M)
      ω).core.mem (-1 - (i.val : ℤ))
    * (machineState (prog QS) 1000000000 10 [(n : ℤ), (m : ℤ)] ([tol, tol⁻¹] ++ encodeMatrix M)
      ω).core.mem (-1 - ((n + j.val : ℕ) : ℤ)) = _
  rw [machine_mem QS QS_wf _ _ _ (QS_cost _ _), h1 i, h2 j]
  rfl

/-! ### Measurability -/

lemma mat_space (n m : ℕ) :
    matrixMeasurableSpace n m = (MeasurableSpace.pi : MeasurableSpace (Fin n → Fin m → ℝ)) :=
  (BorelSpace.measurable_eq (α := Fin n → Fin m → ℝ)).symm

lemma measurable_mat {α : Type*} [MeasurableSpace α] (f : α → Mat n m)
    (h : ∀ i j, Measurable (fun a => f a i j)) : Measurable f := by
  have H : @Measurable α (Fin n → Fin m → ℝ) _ MeasurableSpace.pi f :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => h i j
  rw [← mat_space n m] at H
  exact H

lemma measurable_entry (i : Fin n) (j : Fin m) : Measurable (fun M : Mat n m => M i j) :=
  (continuous_id.matrix_elem i j).measurable

lemma measurable_initS {α : Type*} [MeasurableSpace α] (fs : List (α → ℝ))
    (h : ∀ f ∈ fs, Measurable f) : Measurable (fun a => initS (fs.map (fun f => f a))) := by
  have hg : ∀ k : ℕ, Measurable (fun a => (fs.map (fun f => f a)).getD k 0) := by
    intro k
    by_cases hk : k < fs.length
    · have e : (fun a => (fs.map (fun f => f a)).getD k 0) = fs[k] := by
        funext a
        rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
      rw [e]; exact h _ (List.getElem_mem hk)
    · have e : (fun a => (fs.map (fun f => f a)).getD k 0) = fun _ => 0 := by
        funext a
        rw [List.getD_eq_default _ _ (by simpa using not_lt.1 hk)]
      rw [e]; exact measurable_const
  refine measurable_st_mk measurable_const measurable_const (measurable_pi_lambda _ fun z => ?_)
  by_cases hz : 0 ≤ z
  · simp only [if_pos hz]; exact hg _
  · simp only [if_neg hz]; exact measurable_const

lemma measurable_mem (I : ℤ → ℤ) (st : Stmt) {α : Type*} [MeasurableSpace α] (fs : List (α → ℝ))
    (h : ∀ f ∈ fs, Measurable f) (z : ℤ) :
    Measurable (fun a => (eval I st (initS (fs.map (fun f => f a)))).m z) :=
  (measurable_pi_apply z).comp
    (measurable_st_m.comp ((measurable_eval I st).comp (measurable_initS fs h)))

noncomputable def recFuns (σ δ : ℝ) : List ((Fin T → Observation n m) → ℝ) :=
  [fun _ => σ, fun _ => δ, fun _ => δ⁻¹] ++ (List.finRange T).flatMap fun t =>
    ((List.finRange n).flatMap fun i => (List.finRange m).map fun j =>
      fun s : Fin T → Observation n m => (s t).1 i j) ++ [fun s => (s t).2]

lemma recFuns_map (σ δ : ℝ) (s : Fin T → Observation n m) :
    (recFuns σ δ).map (fun f => f s) = recoveryInputs σ δ s := by
  simp [recFuns, recoveryInputs, encodeSamples, List.map_flatMap, Function.comp_def]

lemma recFuns_meas (σ δ : ℝ) : ∀ f ∈ (recFuns σ δ : List ((Fin T → Observation n m) → ℝ)),
    Measurable f := by
  intro f hf
  simp only [recFuns, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_map] at hf
  rcases hf with (rfl | rfl | rfl) | ⟨t, -, (⟨i, -, j, -, rfl⟩ | rfl)⟩
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const
  · have h1 : Measurable (fun s : Fin T → Observation n m => s t) := measurable_pi_apply t
    exact (measurable_entry i j).comp (measurable_fst.comp h1)
  · have h1 : Measurable (fun s : Fin T → Observation n m => s t) := measurable_pi_apply t
    exact measurable_snd.comp h1

lemma measurable_recover (σ δ : ℝ) :
    Measurable (fun p : (Fin T → Observation n m) × (ℕ → Bool) =>
      recover (prog PS) 1000000000 10 σ δ p.1 p.2) := by
  refine measurable_mat _ fun i j => ?_
  have e : (fun p : (Fin T → Observation n m) × (ℕ → Bool) =>
      recover (prog PS) 1000000000 10 σ δ p.1 p.2 i j)
      = fun p => (eval (intMem [(n : ℤ), (m : ℤ), (T : ℤ)]) PS
          (initS ((recFuns σ δ).map (fun f => f p.1)))).m
            (-1 - ((i.val * m + j.val : ℕ) : ℤ)) := by
    funext p
    show (machineState (prog PS) 1000000000 10 [(n : ℤ), (m : ℤ), (T : ℤ)]
      (recoveryInputs σ δ p.1) p.2).core.mem (-1 - ((i.val * m + j.val : ℕ) : ℤ)) = _
    rw [machine_mem PS PS_wf _ _ _ (PS_cost _ _), recFuns_map]
  rw [e]
  exact (measurable_mem _ PS _ (recFuns_meas σ δ) _).comp measurable_fst

noncomputable def matFuns (tol : ℝ) : List (Mat n m → ℝ) :=
  [fun _ => tol, fun _ => tol⁻¹] ++ (List.finRange n).flatMap fun i =>
    (List.finRange m).map fun j => fun M : Mat n m => M i j

lemma matFuns_map (tol : ℝ) (M : Mat n m) :
    (matFuns tol).map (fun f => f M) = [tol, tol⁻¹] ++ encodeMatrix M := by
  simp [matFuns, encodeMatrix, List.map_flatMap, Function.comp_def]

lemma matFuns_meas (tol : ℝ) : ∀ f ∈ (matFuns tol : List (Mat n m → ℝ)), Measurable f := by
  intro f hf
  simp only [matFuns, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_map] at hf
  rcases hf with (rfl | rfl) | ⟨i, -, j, -, rfl⟩
  · exact measurable_const
  · exact measurable_const
  · exact measurable_entry i j

lemma measurable_truncation (tol : ℝ) (ω : ℕ → Bool) :
    Measurable (fun M : Mat n m => numericalTruncation (prog QS) 1000000000 10 tol M ω) := by
  refine measurable_mat _ fun i j => ?_
  have e : (fun M : Mat n m => numericalTruncation (prog QS) 1000000000 10 tol M ω i j)
      = fun M => (eval (intMem [(n : ℤ), (m : ℤ)]) QS
            (initS ((matFuns tol).map (fun f => f M)))).m (-1 - (i.val : ℤ))
          * (eval (intMem [(n : ℤ), (m : ℤ)]) QS
            (initS ((matFuns tol).map (fun f => f M)))).m (-1 - ((n + j.val : ℕ) : ℤ)) := by
    funext M
    show (machineState (prog QS) 1000000000 10 [(n : ℤ), (m : ℤ)] ([tol, tol⁻¹] ++ encodeMatrix M)
        ω).core.mem (-1 - (i.val : ℤ))
      * (machineState (prog QS) 1000000000 10 [(n : ℤ), (m : ℤ)] ([tol, tol⁻¹] ++ encodeMatrix M)
        ω).core.mem (-1 - ((n + j.val : ℕ) : ℤ)) = _
    rw [machine_mem QS QS_wf _ _ _ (QS_cost _ _), matFuns_map]
  rw [e]
  exact (measurable_mem _ QS _ (matFuns_meas tol) _).mul (measurable_mem _ QS _ (matFuns_meas tol) _)

end MatrixSenseRank.Testing.Supplement.Dev.Rec
end

section
/-! The recovery guarantee of the program on i.i.d. Gaussian data. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace MatrixSenseRank.Testing.Supplement.Dev.Rec

variable {n m T : ℕ}

lemma frob_eq_nrm (A : Mat n m) : frobenius A = nrm A := by
  unfold frobenius nrm ip
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _

lemma frobInner_eq_ip (A B : Mat n m) : frobeniusInner A B = ip A B := rfl

/-- The sample batch built from the Gaussian designs and the noise. -/
def obs (A : Mat n m) (w : (Fin T → Fin n → Fin m → ℝ) × (Fin T → ℝ)) : Fin T → Observation n m :=
  fun t => (Matrix.of (w.1 t), ip A (Matrix.of (w.1 t)) + w.2 t)

def obs1 (A : Mat n m) (q : (Fin n → Fin m → ℝ) × ℝ) : Observation n m :=
  (Matrix.of q.1, ip A (Matrix.of q.1) + q.2)

lemma measurable_of_mat : Measurable (fun f : Fin n → Fin m → ℝ => (Matrix.of f : Mat n m)) :=
  measurable_mat _ fun i j => (measurable_pi_apply j).comp (measurable_pi_apply i)

lemma measurable_ip_left (A : Mat n m) : Measurable (fun B : Mat n m => ip A B) := by
  unfold ip
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (measurable_entry i j)

lemma measurable_obs1 (A : Mat n m) : Measurable (obs1 A) := by
  have h : Measurable (fun q : (Fin n → Fin m → ℝ) × ℝ => (Matrix.of q.1 : Mat n m)) :=
    measurable_of_mat.comp measurable_fst
  exact h.prodMk (((measurable_ip_left A).comp h).add measurable_snd)

lemma fullObs_eq (σ : ℝ) (A : Mat n m) :
    fullObservationLaw σ A = ((gm n m).prod (nl σ)).map (obs1 A) := by
  have hg : fullGaussian n m = (gm n m).map (fun f => Matrix.of f) := rfl
  have hn : noiseLaw σ = nl σ := rfl
  have hF : Measurable (fun p : Mat n m × ℝ => (p.1, frobeniusInner A p.1 + p.2)) :=
    measurable_fst.prodMk (((measurable_ip_left A).comp measurable_fst).add measurable_snd)
  have e : ((gm n m).map (fun f => (Matrix.of f : Mat n m))).prod (nl σ)
      = ((gm n m).prod (nl σ)).map (Prod.map (fun f => Matrix.of f) id) := by
    conv_lhs => rw [← Measure.map_id (μ := nl σ)]
    exact Measure.map_prod_map _ _ measurable_of_mat measurable_id
  unfold fullObservationLaw
  rw [hg, hn, e, Measure.map_map hF (measurable_of_mat.prodMap measurable_id)]
  rfl

instance (σ : ℝ) (A : Mat n m) : IsProbabilityMeasure (fullObservationLaw σ A) := by
  rw [fullObs_eq]
  exact Measure.isProbabilityMeasure_map (measurable_obs1 A).aemeasurable

lemma measurable_obs (A : Mat n m) : Measurable (obs (T := T) A) := by
  refine measurable_pi_lambda _ fun t => ?_
  have h : Measurable (fun w : (Fin T → Fin n → Fin m → ℝ) × (Fin T → ℝ) => (w.1 t, w.2 t)) :=
    ((measurable_pi_apply t).comp measurable_fst).prodMk
      ((measurable_pi_apply t).comp measurable_snd)
  exact (measurable_obs1 A).comp h

lemma pi_fullObs (σ : ℝ) (A : Mat n m) :
    Measure.pi (fun _ : Fin T => fullObservationLaw σ A) = (smp n m T σ).map (obs A) := by
  have : IsProbabilityMeasure (((gm n m).prod (nl σ)).map (obs1 A)) :=
    Measure.isProbabilityMeasure_map (measurable_obs1 A).aemeasurable
  have h1 : Measure.pi (fun _ : Fin T => fullObservationLaw σ A)
      = (Measure.pi (fun _ : Fin T => (gm n m).prod (nl σ))).map
          (fun x t => obs1 A (x t)) := by
    rw [fullObs_eq]
    exact (Measure.pi_map_pi (μ := fun _ : Fin T => (gm n m).prod (nl σ))
      (f := fun _ => obs1 A) (fun _ => (measurable_obs1 A).aemeasurable)).symm
  have mp := (measurePreserving_arrowProdEquivProdArrow (Fin n → Fin m → ℝ) ℝ (Fin T)
    (fun _ => gm n m) (fun _ => nl σ)).symm
  have h2 : Measure.pi (fun _ : Fin T => (gm n m).prod (nl σ))
      = (smp n m T σ).map (MeasurableEquiv.arrowProdEquivProdArrow (Fin n → Fin m → ℝ) ℝ
          (Fin T)).symm := mp.map_eq.symm
  have hm : Measurable (fun (x : Fin T → (Fin n → Fin m → ℝ) × ℝ) t => obs1 A (x t)) :=
    measurable_pi_lambda _ fun t => (measurable_obs1 A).comp (measurable_pi_apply t)
  rw [h1, h2, Measure.map_map hm (MeasurableEquiv.measurable _)]
  rfl

/-- On a good data set the program recovers `A` to accuracy `δ`. -/
lemma recovery_good (hn : 0 < n) (hm : 0 < m) (σ δ : ℝ) (hσ : 0 ≤ σ) (hδ : 0 < δ)
    (hT1 : 500000 * (max n m : ℝ) ≤ T) (hT2 : 500000 * (max n m : ℝ) * (σ ^ 2 / δ ^ 2) ≤ T)
    (A : Mat n m) (hA : A.rank ≤ 1) :
    ∃ bad, (smp n m T σ).real bad ≤ 7 * Real.exp (-(max n m : ℝ)) ∧
      ∀ w, w ∉ bad → ∀ ω : ℕ → Bool,
        frobenius (A - recover (prog PS) 1000000000 10 σ δ (obs A w) ω) ≤ δ := by
  have hT : 0 < T := by
    have h1 : (1:ℝ) ≤ (max n m : ℝ) := le_trans (by exact_mod_cast hn) (le_max_left _ _)
    have : (0:ℝ) < T := by linarith
    exact_mod_cast this
  obtain ⟨bad, hb, good⟩ := good_event (n := n) (m := m) (T := T) hn hm σ δ hσ hδ hT1 hT2
  refine ⟨bad, hb, fun w hw ω => ?_⟩
  obtain ⟨hR, hN, hE⟩ := good w hw
  obtain ⟨a, b, rfl⟩ := rank_le_one_op1 A hA
  obtain ⟨L, -, hL, e⟩ := recover_eq σ δ (obs (op1 a b) w) ω
  rw [e, frob_eq_nrm]
  refine iht_converges hn hm hT (Gm w.1) w.2 (fun t => (obs (op1 a b) w t).2) a b σ δ _ hδ
    (fun t => rfl) hR hN hE rfl L ?_
  exact hL

end MatrixSenseRank.Testing.Supplement.Dev.Rec
end

section
/-! The validation statistic: its law and two Chebyshev bounds. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace MatrixSenseRank.Testing.Supplement.Dev.Rec

variable {n m T : ℕ}

/-! ### Fourth moment of the standard Gaussian -/

lemma fourth_moment : ∫ x : ℝ, x ^ 4 ∂γ1 = 3 := by
  have hset : integrableExpSet (id : ℝ → ℝ) γ1 = Set.univ := by
    ext t
    simp only [integrableExpSet, Set.mem_setOf_eq, id_eq, Set.mem_univ, iff_true]
    exact integrable_exp_mul_gaussianReal t
  have h := iteratedDeriv_mgf_zero (X := (id : ℝ → ℝ)) (μ := γ1) (by rw [hset]; simp) 4
  have hmgf : mgf (id : ℝ → ℝ) γ1 = fun t => Real.exp (t ^ 2 / 2) := by
    rw [γ1, mgf_id_gaussianReal]
    funext t
    simp
  have e : ∫ x : ℝ, x ^ 4 ∂γ1 = ∫ x, (id : ℝ → ℝ) x ^ 4 ∂γ1 := rfl
  have e' : (∫ x, (id : ℝ → ℝ) x ^ 4 ∂γ1) = γ1[(id : ℝ → ℝ) ^ 4] := rfl
  rw [e, e', ← h, hmgf]
  have hf : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 / 2))
      (t * Real.exp (t ^ 2 / 2)) t := by
    intro t
    have := ((hasDerivAt_pow 2 t).div_const 2).exp
    refine this.congr_deriv ?_
    push_cast; ring
  have step : ∀ (p p' : ℝ → ℝ), (∀ t, HasDerivAt p (p' t) t) →
      deriv (fun t => p t * Real.exp (t ^ 2 / 2))
        = fun t => (p' t + t * p t) * Real.exp (t ^ 2 / 2) := by
    intro p p' hp
    funext t
    refine ((hp t).mul (hf t)).deriv.trans ?_
    ring
  have d1 : deriv (fun t : ℝ => Real.exp (t ^ 2 / 2)) = fun t => t * Real.exp (t ^ 2 / 2) :=
    funext fun t => (hf t).deriv
  have d2 : deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2))
      = fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
    rw [step (fun t => t) (fun _ => 1) (fun t => hasDerivAt_id' t)]
    funext t; ring
  have d3 : deriv (fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2))
      = fun t => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
    rw [step (fun t => 1 + t ^ 2) (fun t => 2 * t) (fun t => by
      refine ((hasDerivAt_pow 2 t).const_add 1).congr_deriv ?_
      push_cast; ring)]
    funext t; ring
  have d4 : deriv (fun t : ℝ => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2))
      = fun t => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
    rw [step (fun t => 3 * t + t ^ 3) (fun t => 3 + 3 * t ^ 2) (fun t => by
      refine (((hasDerivAt_id' t).const_mul 3).add (hasDerivAt_pow 3 t)).congr_deriv ?_
      push_cast; ring)]
    funext t; ring
  rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ',
    iteratedDeriv_zero, d1, d2, d3, d4]
  norm_num

lemma second_moment : ∫ x : ℝ, x ^ 2 ∂γ1 = 1 := by
  have h := variance_eq_sub (μ := γ1) (X := id) (memLp_id_gaussianReal 2)
  rw [γ1, variance_id_gaussianReal] at h
  simp only [integral_id_gaussianReal, id_eq] at h
  have e : (∫ x : ℝ, ((id : ℝ → ℝ) ^ 2) x ∂gaussianReal 0 1) = ∫ x : ℝ, x ^ 2 ∂γ1 := rfl
  rw [e] at h
  norm_num at h
  exact h.symm

lemma memLp_sq : MemLp (fun x : ℝ => x ^ 2) 2 γ1 := by
  have h : MemLp (id : ℝ → ℝ) 4 γ1 := memLp_id_gaussianReal 4
  have := h.norm_rpow_div 2
  have e : (4 : ℝ≥0∞) / 2 = 2 := by
    rw [show (4:ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
  rw [e] at this
  refine this.congr_norm (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  simp [sq_abs]

lemma var_sq : Var[fun x : ℝ => x ^ 2; γ1] = 2 := by
  have h := variance_eq_sub memLp_sq
  have e : (∫ x : ℝ, ((fun x : ℝ => x ^ 2) ^ 2) x ∂γ1) = ∫ x : ℝ, x ^ 4 ∂γ1 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [Pi.pow_apply]; ring)
  rw [h, e, fourth_moment, second_moment]
  norm_num

lemma cheb (c : ℝ) (hc : 0 < c) :
    (gT T).real {g | c ≤ |(∑ t, g t ^ 2) - T|} ≤ 2 * T / c ^ 2 := by
  set X : (Fin T → ℝ) → ℝ := ∑ t, fun g : Fin T → ℝ => g t ^ 2 with hX
  have hXa : ∀ g, X g = ∑ t, g t ^ 2 := fun g => by simp [hX, Finset.sum_apply]
  have hm : ∀ t : Fin T, MemLp (fun g : Fin T → ℝ => g t ^ 2) 2 (gT T) := fun t =>
    memLp_sq.comp_measurePreserving (measurePreserving_eval (fun _ : Fin T => γ1) t)
  have hXm : MemLp X 2 (gT T) := memLp_finsetSum' _ (fun t _ => hm t)
  have hv : Var[X; gT T] = 2 * T := by
    rw [hX, variance_sum_pi (μ := fun _ : Fin T => γ1) (X := fun _ x => x ^ 2) (fun _ => memLp_sq)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, var_sq, nsmul_eq_mul, mul_comm]
  have hmean : ∫ g, X g ∂gT T = T := by
    simp only [hXa]
    rw [integral_finsetSum _ (fun t _ => (hm t).integrable (by norm_num))]
    have : ∀ t : Fin T, ∫ g : Fin T → ℝ, g t ^ 2 ∂gT T = 1 := by
      intro t
      rw [integral_comp_eval (μ := fun _ : Fin T => γ1) (i := t) (f := fun x : ℝ => x ^ 2)
        (by fun_prop), second_moment]
    simp [this]
  have h := meas_ge_le_variance_div_sq hXm hc
  rw [hmean, hv] at h
  simp only [hXa] at h
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

lemma valid_yes (σ ρ τ : ℝ) (hρ : 0 < ρ) (hT : 42 * (1 + σ ^ 2 / ρ ^ 2) ^ 2 ≤ T)
    (hτ : τ ^ 2 ≤ σ ^ 2 + ρ ^ 2 / 16) :
    (gT T).real {g | (σ ^ 2 + ρ ^ 2 / 2) * T < τ ^ 2 * ∑ t, g t ^ 2} ≤ 1 / 4 := by
  set s := σ ^ 2 / ρ ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hσ : σ ^ 2 = s * ρ ^ 2 := by rw [hs]; field_simp
  have hTpos : (0:ℝ) < T := lt_of_lt_of_le (by positivity) hT
  set c : ℝ := T * 7 / (16 * (1 + s)) with hc
  have hc0 : 0 < c := by positivity
  have hsub : {g : Fin T → ℝ | (σ ^ 2 + ρ ^ 2 / 2) * T < τ ^ 2 * ∑ t, g t ^ 2}
      ⊆ {g | c ≤ |(∑ t, g t ^ 2) - T|} := by
    intro g hg
    simp only [Set.mem_setOf_eq] at hg ⊢
    refine le_trans ?_ (le_abs_self _)
    set S := ∑ t, g t ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : (σ ^ 2 + ρ ^ 2 / 2) * T < (σ ^ 2 + ρ ^ 2 / 16) * S :=
      lt_of_lt_of_le hg (mul_le_mul_of_nonneg_right hτ hS0)
    rw [hσ] at h1
    have h2 : (s + 1 / 2) * T < (s + 1 / 16) * S := by
      have e1 : (s * ρ ^ 2 + ρ ^ 2 / 2) * T = ρ ^ 2 * ((s + 1 / 2) * T) := by ring
      have e2 : (s * ρ ^ 2 + ρ ^ 2 / 16) * S = ρ ^ 2 * ((s + 1 / 16) * S) := by ring
      rw [e1, e2] at h1
      exact lt_of_mul_lt_mul_left h1 hρ2.le
    rw [hc, div_le_iff₀ (by positivity)]
    have hST : (T:ℝ) ≤ S := by
      have : (s + 1 / 16) * T ≤ (s + 1 / 2) * T :=
        mul_le_mul_of_nonneg_right (by linarith) hTpos.le
      exact le_of_lt (lt_of_mul_lt_mul_left (this.trans_lt h2) (by positivity))
    have h3 : (s + 1 / 16) * (S - T) ≥ 7 / 16 * T := by
      have : (s + 1 / 16) * (S - T) = (s + 1 / 16) * S - (s + 1 / 2) * T + 7 / 16 * T := by ring
      rw [this]; linarith
    have h4 : (s + 1 / 16) * (S - T) ≤ (1 + s) * (S - T) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  refine (measureReal_mono hsub).trans ((cheb c hc0).trans ?_)
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 4 * c ^ 2 = (T:ℝ) * (49 * T / (1024 * (1 + s) ^ 2)) := by
    rw [hc]; field_simp; ring
  rw [e, mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ hTpos.le
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1 + s)]

lemma valid_no (σ ρ τ : ℝ) (hρ : 0 < ρ) (hT : 42 * (1 + σ ^ 2 / ρ ^ 2) ^ 2 ≤ T)
    (hτ : σ ^ 2 + ρ ^ 2 ≤ τ ^ 2) :
    (gT T).real {g | τ ^ 2 * ∑ t, g t ^ 2 ≤ (σ ^ 2 + ρ ^ 2 / 2) * T} ≤ 1 / 3 := by
  set s := σ ^ 2 / ρ ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hσ : σ ^ 2 = s * ρ ^ 2 := by rw [hs]; field_simp
  have hTpos : (0:ℝ) < T := lt_of_lt_of_le (by positivity) hT
  set c : ℝ := T / (2 * (1 + s)) with hc
  have hc0 : 0 < c := by positivity
  have hsub : {g : Fin T → ℝ | τ ^ 2 * ∑ t, g t ^ 2 ≤ (σ ^ 2 + ρ ^ 2 / 2) * T}
      ⊆ {g | c ≤ |(∑ t, g t ^ 2) - T|} := by
    intro g hg
    simp only [Set.mem_setOf_eq] at hg ⊢
    refine le_trans ?_ (neg_le_abs _)
    set S := ∑ t, g t ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : (σ ^ 2 + ρ ^ 2) * S ≤ (σ ^ 2 + ρ ^ 2 / 2) * T :=
      le_trans (mul_le_mul_of_nonneg_right hτ hS0) hg
    rw [hσ] at h1
    have h2 : (s + 1) * S ≤ (s + 1 / 2) * T := by
      have e1 : (s * ρ ^ 2 + ρ ^ 2) * S = ρ ^ 2 * ((s + 1) * S) := by ring
      have e2 : (s * ρ ^ 2 + ρ ^ 2 / 2) * T = ρ ^ 2 * ((s + 1 / 2) * T) := by ring
      rw [e1, e2] at h1
      exact le_of_mul_le_mul_left h1 hρ2
    rw [hc, div_le_iff₀ (by positivity)]
    nlinarith
  refine (measureReal_mono hsub).trans ((cheb c hc0).trans ?_)
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 3 * c ^ 2 = (T:ℝ) * (T / (12 * (1 + s) ^ 2)) := by
    rw [hc]; field_simp; ring
  rw [e, mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ hTpos.le
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1 + s)]

/-! ### Law of the residuals -/

noncomputable def tau (σ : ℝ) (A B : Mat n m) : ℝ := Real.sqrt (ip (A - B) (A - B) + σ ^ 2)

lemma tau_sq (σ : ℝ) (A B : Mat n m) : tau σ A B ^ 2 = ip (A - B) (A - B) + σ ^ 2 :=
  Real.sq_sqrt (add_nonneg (ip_self_nonneg _) (sq_nonneg _))

def resid (B : Mat n m) (o : Observation n m) : ℝ := o.2 - frobeniusInner B o.1

lemma measurable_resid (B : Mat n m) : Measurable (resid B) :=
  measurable_snd.sub ((measurable_ip_left B).comp measurable_fst)

lemma resid_law (σ : ℝ) (A B : Mat n m) :
    (fullObservationLaw σ A).map (resid B) = nl (tau σ A B) := by
  set W := A - B with hW
  have hf : Measurable (fun f : Fin n → Fin m → ℝ => ip (Matrix.of f) W) := by
    unfold ip
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact ((measurable_pi_apply j).comp (measurable_pi_apply i)).mul_const _
  have hadd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  have e : resid B ∘ obs1 A = (fun p : ℝ × ℝ => p.1 + p.2) ∘
      Prod.map (fun f : Fin n → Fin m → ℝ => ip (Matrix.of f) W) id := by
    funext q
    simp only [Function.comp, resid, obs1, frobInner_eq_ip, Prod.map, id_eq, hW]
    rw [ip_comm (Matrix.of q.1) (A - B)]
    have : ip (A - B) (Matrix.of q.1) = ip A (Matrix.of q.1) - ip B (Matrix.of q.1) := by
      unfold ip
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Matrix.sub_apply]; ring
    rw [this]; ring
  have hm : ((gm n m).prod (nl σ)).map (Prod.map (fun f => ip (Matrix.of f) W) id)
      = ((gm n m).map (fun f => ip (Matrix.of f) W)).prod (nl σ) := by
    conv_rhs => rw [← Measure.map_id (μ := nl σ)]
    exact (Measure.map_prod_map _ _ hf measurable_id).symm
  rw [fullObs_eq, Measure.map_map (measurable_resid B) (measurable_obs1 A), e,
    ← Measure.map_map hadd (hf.prodMap measurable_id), hm, map_ip]
  show (gaussianReal 0 (ip W W).toNNReal) ∗ (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) = _
  refine gaussianReal_conv_gaussianReal.trans ?_
  rw [add_zero]
  show gaussianReal 0 _ = gaussianReal 0 _
  congr 1
  apply NNReal.eq
  show ((ip W W).toNNReal : ℝ) + σ ^ 2 = tau σ A B ^ 2
  rw [Real.coe_toNNReal _ (ip_self_nonneg W), tau_sq]

lemma resid_pi (σ : ℝ) (A B : Mat n m) :
    (Measure.pi (fun _ : Fin T => fullObservationLaw σ A)).map (fun v t => resid B (v t))
      = (gT T).map (fun g t => tau σ A B * g t) := by
  have : IsProbabilityMeasure ((fullObservationLaw σ A).map (resid B)) :=
    Measure.isProbabilityMeasure_map (measurable_resid B).aemeasurable
  have h1 := Measure.pi_map_pi (μ := fun _ : Fin T => fullObservationLaw σ A)
    (f := fun _ => resid B) (fun _ => (measurable_resid B).aemeasurable)
  have hmul : Measurable (fun x : ℝ => tau σ A B * x) := measurable_const.mul measurable_id
  have : IsProbabilityMeasure (γ1.map (fun x => tau σ A B * x)) :=
    Measure.isProbabilityMeasure_map hmul.aemeasurable
  have h2 := Measure.pi_map_pi (μ := fun _ : Fin T => γ1)
    (f := fun _ x => tau σ A B * x) (fun _ => hmul.aemeasurable)
  refine h1.trans (Eq.trans ?_ h2.symm)
  congr 1
  funext _
  rw [resid_law, nl_map]

lemma stat_prob (σ : ℝ) (A B : Mat n m) (S : Set ℝ) (hS : MeasurableSet S) :
    (Measure.pi (fun _ : Fin T => fullObservationLaw σ A)).real
        {v | (∑ t, ((v t).2 - frobeniusInner B (v t).1) ^ 2) ∈ S}
      = (gT T).real {g | tau σ A B ^ 2 * ∑ t, g t ^ 2 ∈ S} := by
  set E : Set (Fin T → ℝ) := {r | (∑ t, r t ^ 2) ∈ S} with hE
  have hEm : MeasurableSet E :=
    (Finset.measurable_sum _ fun t _ => (measurable_pi_apply t).pow_const 2) hS
  have h1 : Measurable (fun (v : Fin T → Observation n m) t => resid B (v t)) :=
    measurable_pi_lambda _ fun t => (measurable_resid B).comp (measurable_pi_apply t)
  have h2 : Measurable (fun (g : Fin T → ℝ) t => tau σ A B * g t) :=
    measurable_pi_lambda _ fun t => measurable_const.mul (measurable_pi_apply t)
  have h := congrArg (fun μ : Measure (Fin T → ℝ) => μ.real E) (resid_pi (T := T) σ A B)
  simp only [map_measureReal_apply h1 hEm, map_measureReal_apply h2 hEm] at h
  refine h.trans (congrArg _ ?_)
  ext g
  simp only [hE, Set.mem_preimage, Set.mem_setOf_eq, mul_pow, ← Finset.mul_sum]

/-! ### Splitting the batch -/

lemma pi_split {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (a b : ℕ) :
    MeasurePreserving
      (fun s : Fin (a + b) → α => (fun i => s (Fin.castAdd b i), fun j => s (Fin.natAdd a j)))
      (Measure.pi (fun _ => μ))
      ((Measure.pi (fun _ : Fin a => μ)).prod (Measure.pi (fun _ : Fin b => μ))) := by
  have h1 := measurePreserving_piCongrLeft (fun _ : Fin (a + b) => μ) finSumFinEquiv
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => μ)
  exact h2.comp h1.symm

end MatrixSenseRank.Testing.Supplement.Dev.Rec
end

section
/-! Magnitude of the iterates and the bound on the work of the composed algorithm. -/

set_option autoImplicit false
open MeasureTheory Matrix
open scoped BigOperators

namespace MatrixSenseRank.Testing.Supplement.Dev.Rec

variable {n m T : ℕ}

lemma nrm_nonneg' (A : Matrix (Fin n) (Fin m) ℝ) : 0 ≤ nrm A := Real.sqrt_nonneg _

lemma nrm_smul' (c : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) : nrm (c • A) = |c| * nrm A := by
  unfold nrm
  rw [ip_smul_left, ip_comm, ip_smul_left, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs]

lemma nrm_zero' : nrm (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by
  unfold nrm; rw [ip_zero_left, Real.sqrt_zero]

lemma nrm_sum_le' {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin m) ℝ) :
    nrm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nrm (f i) :=
  Finset.le_sum_of_subadditive nrm nrm_zero'.le nrm_add_le s f

lemma abs_ip_le' (A B : Matrix (Fin n) (Fin m) ℝ) : |ip A B| ≤ nrm A * nrm B := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (nrm_nonneg' _) (nrm_nonneg' _))
  rw [mul_pow]
  unfold nrm
  rw [Real.sq_sqrt (ip_self_nonneg _), Real.sq_sqrt (ip_self_nonneg _)]
  exact ip_sq_le A B

lemma nrm_rankOne_le (Z : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) : nrm (rankOne Z k) ≤ nrm Z :=
  Real.sqrt_le_sqrt (ip_rankOne_le Z k)

lemma abs_entry_le_nrm (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    |A i j| ≤ nrm A := by
  refine Real.abs_le_sqrt ?_
  unfold ip
  rw [sq]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, A i j * A i j)
    (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => A i j * A i j) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ j)

lemma nrm_le_sum_abs (A : Matrix (Fin n) (Fin m) ℝ) : nrm A ≤ ∑ i, ∑ j, |A i j| := by
  have h0 : 0 ≤ ∑ i, ∑ j, |A i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold nrm
  rw [Real.sqrt_le_left h0]
  have le1 : ∀ i j, |A i j| ≤ ∑ i, ∑ j, |A i j| := fun i j =>
    le_trans (Finset.single_le_sum (f := fun j => |A i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)) (Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  set S := ∑ i, ∑ j, |A i j| with hS
  have : ip A A ≤ ∑ i, ∑ j, |A i j| * S := by
    unfold ip
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (le1 i j) (abs_nonneg _)
  refine this.trans (le_of_eq ?_)
  simp only [← Finset.sum_mul]
  rw [← hS, sq]

lemma iht_norm (G : Fin T → Matrix (Fin n) (Fin m) ℝ) (y : Fin T → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hG : ∀ t, nrm (G t) ≤ B) (hy : ∀ t, |y t| ≤ B) (L k : ℕ) :
    nrm (iht G y L k) + 1 ≤ (1 + B ^ 2) ^ k := by
  induction k with
  | zero => rw [iht.eq_1, nrm_zero', zero_add, pow_zero]
  | succ k ih =>
    set X := iht G y L k with hX
    have hX0 := nrm_nonneg' X
    have step : nrm (iht G y L (k + 1)) ≤ nrm X + (B + nrm X * B) * B := by
      rw [iht.eq_2, ← hX]
      refine (nrm_rankOne_le _ _).trans ?_
      unfold gradZ
      refine (nrm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [nrm_smul', abs_inv, Nat.abs_cast]
      have term : ∀ t, nrm ((y t - ip X (G t)) • G t) ≤ (B + nrm X * B) * B := by
        intro t
        rw [nrm_smul']
        refine mul_le_mul ?_ (hG t) (nrm_nonneg' _) (by positivity)
        refine (abs_sub _ _).trans (add_le_add (hy t) ?_)
        exact (abs_ip_le' _ _).trans (mul_le_mul_of_nonneg_left (hG t) hX0)
      have hs := (nrm_sum_le' Finset.univ fun t => (y t - ip X (G t)) • G t).trans
        (Finset.sum_le_sum fun t _ => term t)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      refine (mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (Nat.cast_nonneg _))).trans ?_
      have hc : 0 ≤ (B + nrm X * B) * B := by positivity
      rcases Nat.eq_zero_or_pos T with h | h
      · subst h; simpa using hc
      · have : (T:ℝ) ≠ 0 := by exact_mod_cast h.ne'
        rw [← mul_assoc, inv_mul_cancel₀ this, one_mul]
    rw [pow_succ]
    have h1 : nrm (iht G y L (k + 1)) + 1 ≤ (nrm X + 1) * (1 + B ^ 2) := by
      refine (add_le_add step le_rfl).trans (le_of_eq ?_)
      ring
    exact h1.trans (mul_le_mul_of_nonneg_right ih (by positivity))

/-! ### Sizes -/

lemma sum_flatMap_abs {α : Type*} (l : List α) (f : α → List ℝ) :
    ((l.flatMap f).map abs).sum = (l.map fun a => ((f a).map abs).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

lemma sum_encM (A : Mat n m) : ((encodeMatrix A).map abs).sum = ∑ i, ∑ j, |A i j| := by
  unfold encodeMatrix
  rw [sum_flatMap_abs, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [Fin.sum_univ_def, List.map_map]
  rfl

noncomputable def mass (o : Observation n m) : ℝ := (∑ i, ∑ j, |o.1 i j|) + |o.2|

lemma mass_nonneg (o : Observation n m) : 0 ≤ mass o :=
  add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (abs_nonneg _)

lemma sum_encS (s : Fin T → Observation n m) :
    ((encodeSamples s).map abs).sum = ∑ t, mass (s t) := by
  unfold encodeSamples
  rw [sum_flatMap_abs, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [block_eq, List.map_append, List.sum_append, sum_encM]
  simp [mass]

lemma len_encS (s : Fin T → Observation n m) : (encodeSamples s).length = T * (n * m + 1) := by
  unfold encodeSamples
  rw [List.length_flatMap]
  have : (List.finRange T).map (fun t => (((List.finRange n).flatMap fun i =>
        (List.finRange m).map fun j => (s t).1 i j) ++ [(s t).2]).length)
      = List.replicate T (n * m + 1) := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
    rw [block_eq, List.length_append, encM_length]; rfl
  rw [this, List.sum_replicate, smul_eq_mul]

lemma size_rec (σ δ : ℝ) (s : Fin T → Observation n m) :
    numericSize [(n : ℤ), (m : ℤ), (T : ℤ)] (recoveryInputs σ δ s)
      = 1 + 3 + (3 + T * (n * m + 1)) + (n + m + T)
        + ⌈Real.log (2 + (|σ| + |δ| + |δ⁻¹| + ∑ t, mass (s t)))⌉₊ := by
  have h1 : (recoveryInputs σ δ s).length = 3 + T * (n * m + 1) := by
    simp [recoveryInputs, len_encS]; lia
  have h2 : ((recoveryInputs σ δ s).map abs).sum = |σ| + |δ| + |δ⁻¹| + ∑ t, mass (s t) := by
    simp [recoveryInputs, sum_encS]; ring
  unfold numericSize
  rw [h1, h2]
  simp [add_assoc]

lemma size_mat (tol : ℝ) (M : Mat n m) :
    numericSize [(n : ℤ), (m : ℤ)] ([tol, tol⁻¹] ++ encodeMatrix M)
      = 1 + 2 + (2 + n * m) + (n + m)
        + ⌈Real.log (2 + (|tol| + |tol⁻¹| + ∑ i, ∑ j, |M i j|))⌉₊ := by
  have h1 : ([tol, tol⁻¹] ++ encodeMatrix M).length = 2 + n * m := by
    simp [encM_length]; lia
  have h2 : (([tol, tol⁻¹] ++ encodeMatrix M).map abs).sum
      = |tol| + |tol⁻¹| + ∑ i, ∑ j, |M i j| := by
    simp [sum_encM]; ring
  unfold numericSize
  rw [h1, h2]
  simp

/-! ### The work bound -/

lemma tol_bounds (ε : ℝ) (hε : 0 < ε) :
    let tol := ε / Real.sqrt 2 / 8 / 2
    |tol| ≤ |ε| ∧ |tol⁻¹| ≤ 32 * |ε⁻¹| := by
  intro tol
  have h1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have e : tol = ε / (16 * Real.sqrt 2) := by
    show ε / Real.sqrt 2 / 8 / 2 = _
    rw [div_div, div_div]
    congr 1; ring
  have e' : tol⁻¹ = (16 * Real.sqrt 2) * ε⁻¹ := by
    rw [e, inv_div, div_eq_mul_inv]
  constructor
  · rw [e, abs_div, abs_of_pos (by positivity : 0 < 16 * Real.sqrt 2)]
    exact div_le_self (abs_nonneg _) (by linarith)
  · rw [e', abs_mul, abs_of_pos (by positivity : 0 < 16 * Real.sqrt 2)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

lemma log_le_of_le_pow {x B : ℝ} (hx : 0 < x) (c : ℝ) (hc : 0 < c) (hB : 0 < B) (k : ℕ)
    (h : x ≤ c * B ^ k) : Real.log x ≤ Real.log c + k * Real.log B := by
  refine (Real.log_le_log hx h).trans (le_of_eq ?_)
  rw [Real.log_mul hc.ne' (pow_ne_zero _ hB.ne'), Real.log_pow]

lemma log_small (c : ℝ) (hc : 0 < c) (h : c ≤ 54) : Real.log c ≤ 4 := by
  have h1 : (54:ℝ) ≤ Real.exp 4 := by
    have a := Real.exp_one_gt_d9
    have : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have b : (2.718:ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have c : (54:ℝ) ≤ (2.718:ℝ) ^ 4 := by norm_num
    linarith
  calc Real.log c ≤ Real.log (Real.exp 4) := Real.log_le_log hc (h.trans h1)
    _ = 4 := Real.log_exp 4

noncomputable def workL : ℕ := 1000000000 * 5 ^ 10 + 1000000000 * 2000 ^ 10 + 400

lemma workL_pos : 0 < workL := by unfold workL; lia

lemma final_arith (n m t1 t2 N N1 N2 : ℕ) (hN : 1 ≤ N) (h1 : N1 ≤ 5 * N) (h2 : N2 ≤ 2000 * N ^ 2)
    (hn : n ≤ N) (hm : m ≤ N) (ht : t1 + t2 ≤ N) :
    1000000000 * N1 ^ 10 + 1000000000 * N2 ^ 10 + 100 * (1 + n * m) * (1 + t1 + t2)
      ≤ workL * N ^ 20 := by
  have a : N1 ^ 10 ≤ 5 ^ 10 * N ^ 20 := by
    refine (Nat.pow_le_pow_left h1 10).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (by lia))
  have b : N2 ^ 10 ≤ 2000 ^ 10 * N ^ 20 := by
    refine (Nat.pow_le_pow_left h2 10).trans (le_of_eq ?_)
    rw [mul_pow, ← pow_mul]
  have c : 100 * (1 + n * m) * (1 + t1 + t2) ≤ 400 * N ^ 20 := by
    have hnm : 1 + n * m ≤ 2 * N ^ 2 := by
      have x : n * m ≤ N * N := Nat.mul_le_mul hn hm
      have y : 1 ≤ N * N := Nat.mul_le_mul hN hN
      rw [sq]; lia
    have ht' : 1 + t1 + t2 ≤ 2 * N := by lia
    have : 100 * (1 + n * m) * (1 + t1 + t2) ≤ 100 * (2 * N ^ 2) * (2 * N) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hnm) ht'
    refine this.trans ?_
    have e : 100 * (2 * N ^ 2) * (2 * N) = 400 * N ^ 3 := by ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (by lia))
  have e : workL * N ^ 20 = 1000000000 * (5 ^ 10 * N ^ 20) + 1000000000 * (2000 ^ 10 * N ^ 20)
      + 400 * N ^ 20 := by
    unfold workL
    rw [add_mul, add_mul, mul_assoc, mul_assoc]
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ a) (Nat.mul_le_mul_left _ b)) c

lemma work_bound {t1 t2 : ℕ} (hn : 0 < n) (hm : 0 < m) (σ ε : ℝ) (hε : 0 < ε)
    (s : Fin (t1 + t2) → Observation n m) (ω : ℕ → Bool) :
    let train : Fin t1 → Observation n m := fun i => s (Fin.castAdd t2 i)
    let tol := ε / Real.sqrt 2 / 8 / 2
    workBound 1000000000 10 [(n : ℤ), (m : ℤ), (t1 : ℤ)] (recoveryInputs σ tol train) +
        workBound 1000000000 10 [(n : ℤ), (m : ℤ)]
          ([tol, tol⁻¹] ++ encodeMatrix (recover (prog PS) 1000000000 10 σ tol train ω)) +
        100 * (1 + n * m) * (1 + t1 + t2)
      ≤ workBound workL 20 [(n : ℤ), (m : ℤ), ((t1 + t2 : ℕ) : ℤ)] (recoveryInputs σ ε s) := by
  intro train tol
  unfold workBound
  obtain ⟨L, hLle, -, hrec⟩ := recover_eq σ tol train ω
  set N := numericSize [(n : ℤ), (m : ℤ), ((t1 + t2 : ℕ) : ℤ)] (recoveryInputs σ ε s) with hNdef
  set N1 := numericSize [(n : ℤ), (m : ℤ), (t1 : ℤ)] (recoveryInputs σ tol train) with hN1def
  set N2 := numericSize [(n : ℤ), (m : ℤ)]
    ([tol, tol⁻¹] ++ encodeMatrix (recover (prog PS) 1000000000 10 σ tol train ω)) with hN2def
  set D := ∑ t, mass (s t) with hD
  set B : ℝ := 2 + (|σ| + |ε| + |ε⁻¹| + D) with hB
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => mass_nonneg _
  have a1 := abs_nonneg σ
  have a2 := abs_nonneg ε
  have a3 := abs_nonneg ε⁻¹
  have hB2 : 2 ≤ B := by rw [hB]; linarith
  have eN := size_rec σ ε s
  rw [← hNdef, ← hD, ← hB] at eN
  have hlogB : Real.log B ≤ N := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (show ⌈Real.log B⌉₊ ≤ N by lia)
  have hTn : t1 + t2 ≤ N := by lia
  have hnN : n ≤ N := by lia
  have hmN : m ≤ N := by lia
  have hN1 : 1 ≤ N := by lia
  -- data of the training batch
  have hsplit : ∑ t, mass (train t) ≤ D := by
    rw [hD, Fin.sum_univ_add]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mass_nonneg _)
  obtain ⟨tb1, tb2⟩ := tol_bounds ε hε
  change |tol| ≤ |ε| at tb1
  change |tol⁻¹| ≤ 32 * |ε⁻¹| at tb2
  have hD1 : 0 ≤ ∑ t, mass (train t) := Finset.sum_nonneg fun _ _ => mass_nonneg _
  -- first call
  have eN1 := size_rec σ tol train
  rw [← hN1def] at eN1
  have h1 : N1 ≤ N + 4 := by
    have hx : Real.log (2 + (|σ| + |tol| + |tol⁻¹| + ∑ t, mass (train t))) ≤ 4 + Real.log B := by
      have b1 := abs_nonneg tol
      have b2 := abs_nonneg tol⁻¹
      have h := log_le_of_le_pow (x := 2 + (|σ| + |tol| + |tol⁻¹| + ∑ t, mass (train t))) (B := B)
        (by linarith) 32 (by norm_num) (by linarith) 1 (by rw [pow_one, hB]; linarith)
      rw [Nat.cast_one, one_mul] at h
      have := log_small 32 (by norm_num) (by norm_num)
      linarith
    have hc : ⌈Real.log (2 + (|σ| + |tol| + |tol⁻¹| + ∑ t, mass (train t)))⌉₊
        ≤ ⌈Real.log B⌉₊ + 4 := by
      rw [Nat.ceil_le]
      push_cast
      have := Nat.le_ceil (Real.log B)
      linarith
    have : t1 * (n * m + 1) ≤ (t1 + t2) * (n * m + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    lia
  have h15 : N1 ≤ 5 * N := by lia
  -- the intermediate matrix
  set M := recover (prog PS) 1000000000 10 σ tol train ω with hM
  have hGB : ∀ t, nrm (train t).1 ≤ B ∧ |(train t).2| ≤ B := by
    intro t
    have h : mass (train t) ≤ D :=
      le_trans (Finset.single_le_sum (f := fun t => mass (train t)) (fun _ _ => mass_nonneg _)
        (Finset.mem_univ t)) hsplit
    unfold mass at h
    have x := nrm_le_sum_abs (train t).1
    have y : 0 ≤ ∑ i, ∑ j, |(train t).1 i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have z := abs_nonneg (train t).2
    constructor <;> linarith
  have hnrm : nrm M ≤ B ^ (3 * L) := by
    have h := iht_norm (fun t => (train t).1) (fun t => (train t).2) B (by linarith)
      (fun t => (hGB t).1) (fun t => (hGB t).2) L L
    rw [← hrec] at h
    have h3 : 1 + B ^ 2 ≤ B ^ 3 := by
      have : 4 ≤ B ^ 2 := by nlinarith
      have : B ^ 3 = B ^ 2 * B := by ring
      nlinarith
    have : (1 + B ^ 2) ^ L ≤ B ^ (3 * L) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h3 _
    linarith
  have hL : 3 * L ≤ 1050 * N := by lia
  have hsum : ∑ i, ∑ j, |M i j| ≤ (n * m : ℕ) * B ^ (1050 * N) := by
    have h : ∀ i j, |M i j| ≤ B ^ (1050 * N) := fun i j =>
      (abs_entry_le_nrm M i j).trans (hnrm.trans (pow_le_pow_right₀ (by linarith) hL))
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have eN2 := size_mat tol M
  rw [← hN2def] at eN2
  have hnm1 : 1 ≤ n * m := Nat.mul_pos hn hm
  have hnmN : n * m ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul hnN hmN
  have h2 : N2 ≤ 2000 * N ^ 2 := by
    have hpow : B ≤ B ^ (1050 * N) := by
      have := pow_le_pow_right₀ (a := B) (by linarith) (show 1 ≤ 1050 * N by lia)
      rwa [pow_one] at this
    have hnmr : (1:ℝ) ≤ (n * m : ℕ) := by exact_mod_cast hnm1
    have hS0 : 0 ≤ ∑ i, ∑ j, |M i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have b1 := abs_nonneg tol
    have b2 := abs_nonneg tol⁻¹
    have hx : 2 + (|tol| + |tol⁻¹| + ∑ i, ∑ j, |M i j|)
        ≤ (36 * (n * m : ℕ)) * B ^ (1050 * N) := by
      have c1 : 2 + (|tol| + |tol⁻¹|) ≤ 35 * B ^ (1050 * N) := by
        have : 2 + (|tol| + |tol⁻¹|) ≤ 35 * B := by rw [hB]; linarith
        linarith
      have c2 : 35 * B ^ (1050 * N) ≤ 35 * (n * m : ℕ) * B ^ (1050 * N) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith
      have e : (36 * (n * m : ℕ) : ℝ) * B ^ (1050 * N)
          = 35 * (n * m : ℕ) * B ^ (1050 * N) + (n * m : ℕ) * B ^ (1050 * N) := by ring
      linarith
    have hlog : Real.log (2 + (|tol| + |tol⁻¹| + ∑ i, ∑ j, |M i j|))
        ≤ 4 + (n * m : ℕ) + (1050 * N : ℕ) * Real.log B := by
      have h := log_le_of_le_pow (by linarith) (36 * (n * m : ℕ) : ℝ) (by positivity)
        (by linarith) (1050 * N) hx
      have e : Real.log (36 * (n * m : ℕ) : ℝ) = Real.log 36 + Real.log (n * m : ℕ) :=
        Real.log_mul (by norm_num) (by linarith)
      have l1 := log_small 36 (by norm_num) (by norm_num)
      have l2 : Real.log (n * m : ℕ) ≤ (n * m : ℕ) := Real.log_le_self (Nat.cast_nonneg _)
      linarith
    have hc : ⌈Real.log (2 + (|tol| + |tol⁻¹| + ∑ i, ∑ j, |M i j|))⌉₊
        ≤ 4 + n * m + 1050 * N * N := by
      rw [Nat.ceil_le]
      refine hlog.trans ?_
      have : ((1050 * N : ℕ) : ℝ) * Real.log B ≤ ((1050 * N : ℕ) : ℝ) * N :=
        mul_le_mul_of_nonneg_left hlogB (Nat.cast_nonneg _)
      push_cast at this ⊢
      linarith
    have e : 1050 * N * N = 1050 * N ^ 2 := by ring
    have hN2' : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_self N
    have h12 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN1
    lia
  exact final_arith n m t1 t2 N N1 N2 hN1 h15 h2 hnN hmN hTn

end MatrixSenseRank.Testing.Supplement.Dev.Rec
end

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace MatrixSenseRank.Testing.Supplement.Dev.Rec

variable {n m T : ℕ}

noncomputable abbrev rec0 (σ δ : ℝ) (s : Fin T → Observation n m) : Mat n m :=
  recover (prog PS) 1000000000 10 σ δ s (fun _ => false)

noncomputable abbrev tr0 (tol : ℝ) (M : Mat n m) : Mat n m :=
  numericalTruncation (prog QS) 1000000000 10 tol M (fun _ => false)

lemma recover_indep (σ δ : ℝ) (s : Fin T → Observation n m) (ω : ℕ → Bool) :
    recover (prog PS) 1000000000 10 σ δ s ω = rec0 σ δ s := by
  funext i j
  show (machineState (prog PS) 1000000000 10 [(n : ℤ), (m : ℤ), (T : ℤ)] (recoveryInputs σ δ s)
    ω).core.mem (-1 - ((i.val * m + j.val : ℕ) : ℤ))
    = (machineState (prog PS) 1000000000 10 [(n : ℤ), (m : ℤ), (T : ℤ)] (recoveryInputs σ δ s)
    (fun _ => false)).core.mem (-1 - ((i.val * m + j.val : ℕ) : ℤ))
  rw [machine_mem PS PS_wf _ _ _ (PS_cost _ _), machine_mem PS PS_wf _ _ _ (PS_cost _ _)]

lemma trunc_indep (tol : ℝ) (M : Mat n m) (ω : ℕ → Bool) :
    numericalTruncation (prog QS) 1000000000 10 tol M ω = tr0 tol M := by
  funext i j
  show (machineState (prog QS) 1000000000 10 [(n : ℤ), (m : ℤ)] ([tol, tol⁻¹] ++ encodeMatrix M)
      ω).core.mem (-1 - (i.val : ℤ))
    * (machineState (prog QS) 1000000000 10 [(n : ℤ), (m : ℤ)] ([tol, tol⁻¹] ++ encodeMatrix M)
      ω).core.mem (-1 - ((n + j.val : ℕ) : ℤ))
    = (machineState (prog QS) 1000000000 10 [(n : ℤ), (m : ℤ)] ([tol, tol⁻¹] ++ encodeMatrix M)
      (fun _ => false)).core.mem (-1 - (i.val : ℤ))
    * (machineState (prog QS) 1000000000 10 [(n : ℤ), (m : ℤ)] ([tol, tol⁻¹] ++ encodeMatrix M)
      (fun _ => false)).core.mem (-1 - ((n + j.val : ℕ) : ℤ))
  simp only [machine_mem QS QS_wf _ _ _ (QS_cost _ _)]

attribute [local irreducible] recover numericalTruncation

lemma rank_op1_le (u : Fin n → ℝ) (v : Fin m → ℝ) : (op1 u v).rank ≤ 1 := by
  have : op1 u v = Matrix.vecMulVec u v := rfl
  rw [this]
  exact Matrix.rank_vecMulVec_le u v

lemma tr0_rank (tol : ℝ) (M : Mat n m) : (tr0 tol M).rank ≤ 1 := by
  obtain ⟨L, -, e⟩ := truncation_eq tol M (fun _ => false)
  unfold tr0
  rw [e]
  exact rank_op1_le _ _

lemma tr0_approx (hm : 0 < m) (tol : ℝ) (ht : 0 < tol) (M N : Mat n m) (hN : N.rank ≤ 1) :
    nrm (M - tr0 tol M) ≤ nrm (M - N) + tol := by
  obtain ⟨L, hL, e⟩ := truncation_eq tol M (fun _ => false)
  unfold tr0
  rw [e]
  exact rankOne_approx hm M L tol ht hL N hN

/-! ### Distance to unit rank-one matrices -/

lemma ip_sub_sub (A B : Matrix (Fin n) (Fin m) ℝ) :
    ip (A - B) (A - B) = ip A A - 2 * ip A B + ip B B := by
  unfold ip
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.sub_apply]; ring

lemma ip_smul_right' (c : ℝ) (A B : Matrix (Fin n) (Fin m) ℝ) : ip A (c • B) = c * ip A B := by
  rw [ip_comm, ip_smul_left, ip_comm]

lemma dist_le_unit (A E : Mat n m) (hE : E.rank ≤ 1) (h1 : ip E E = 1) :
    rankDistance 1 A ≤ nrm (A - E) := by
  unfold rankDistance
  refine csInf_le ⟨0, ?_⟩ ⟨E, ⟨hE, ?_⟩, frob_eq_nrm _⟩
  · rintro x ⟨B, -, rfl⟩
    exact Real.sqrt_nonneg _
  · rw [frob_eq_nrm]; unfold nrm; rw [h1, Real.sqrt_one]

lemma far_from_rank_one (hn : 0 < n) (hm : 0 < m) (A B : Mat n m) (hA : ip A A = 1)
    (hB : B.rank ≤ 1) (ε : ℝ) (hε : 0 < ε) (h : ε ≤ rankDistance 1 A) :
    ε ^ 2 / 2 ≤ ip (A - B) (A - B) := by
  have sq_of : ∀ E : Mat n m, E.rank ≤ 1 → ip E E = 1 → ε ^ 2 ≤ 2 - 2 * ip A E := by
    intro E hE h1
    have h2 := h.trans (dist_le_unit A E hE h1)
    have h3 := pow_le_pow_left₀ hε.le h2 2
    unfold nrm at h3
    rw [Real.sq_sqrt (ip_self_nonneg _), ip_sub_sub, hA, h1] at h3
    linarith
  -- the diameter bound
  have two : ε ^ 2 ≤ 2 := by
    set i0 : Fin n := ⟨0, hn⟩
    set j0 : Fin m := ⟨0, hm⟩
    set E : Mat n m := op1 (Pi.single i0 1) (Pi.single j0 1) with hE
    have hE1 : ip E E = 1 := by
      unfold ip
      rw [Finset.sum_eq_single i0, Finset.sum_eq_single j0]
      · simp [hE, op1]
      · intro j _ hj; simp [hE, op1, hj]
      · simp
      · intro i _ hi; simp [hE, op1, hi]
      · simp
    have hr : E.rank ≤ 1 := rank_op1_le _ _
    have a := sq_of E hr hE1
    have hneg : ((-1 : ℝ) • E).rank ≤ 1 := by
      have : (-1 : ℝ) • E = op1 (-(Pi.single i0 1)) (Pi.single j0 1) := by
        ext i j; simp [hE, op1]
      rw [this]; exact rank_op1_le _ _
    have b := sq_of _ hneg (by
      rw [ip_smul_left, ip_smul_right', hE1]; ring)
    rw [ip_smul_right'] at b
    linarith
  rcases (ip_self_nonneg B).eq_or_lt with hb0 | hb0
  · have : ip A B = 0 := by
      have h := ip_sq_le A B
      rw [← hb0, mul_zero] at h
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h (sq_nonneg _))
    rw [ip_sub_sub, hA, this, ← hb0]; linarith
  · set b := nrm B with hb
    have hbpos : 0 < b := Real.sqrt_pos.2 hb0
    have hbsq : b ^ 2 = ip B B := Real.sq_sqrt (ip_self_nonneg _)
    set E : Mat n m := b⁻¹ • B with hE
    have hr : E.rank ≤ 1 := by
      obtain ⟨u, v, huv⟩ := rank_le_one_op1 B hB
      have : E = op1 (b⁻¹ • u) v := by
        rw [hE, huv]; ext i j; simp [op1, mul_assoc]
      rw [this]; exact rank_op1_le _ _
    have hE1 : ip E E = 1 := by
      rw [hE, ip_smul_left, ip_smul_right', ← hbsq]
      field_simp
    set c := ip A E with hc
    have hAB : ip A B = b * c := by
      rw [hc, hE, ip_smul_right']
      field_simp
    have a := sq_of E hr hE1
    rw [← hc] at a
    have hc2 : c ^ 2 ≤ 1 := by
      have h := ip_sq_le A E
      rwa [hA, hE1, mul_one, ← hc] at h
    rw [ip_sub_sub, hA, hAB, ← hbsq]
    have hc1 : c ≤ 1 := by nlinarith
    rcases le_or_gt 0 c with h0 | h0
    · have : (1 - c) ≤ 1 - c ^ 2 := by nlinarith
      nlinarith [sq_nonneg (b - c)]
    · nlinarith [mul_nonneg hbpos.le (neg_nonneg.2 h0.le), sq_nonneg b]

/-! ### Product bounds -/

lemma prod_ge {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (W : Set (α × β))
    (hW : MeasurableSet W) (G : Set α) (hG : MeasurableSet G) (p : ℝ) (hp : 0 ≤ p)
    (h : ∀ x ∈ G, p ≤ ν.real (Prod.mk x ⁻¹' W)) : p * μ.real G ≤ (μ.prod ν).real W := by
  have h1 : ENNReal.ofReal p * μ G ≤ (μ.prod ν) W := by
    rw [Measure.prod_apply hW, ← setLIntegral_const]
    refine (setLIntegral_mono' hG fun x hx => ?_).trans (setLIntegral_le_lintegral _ _)
    exact (ENNReal.ofReal_le_ofReal (h x hx)).trans (le_of_eq (ofReal_measureReal))
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp] at h2

lemma prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (W : Set (α × β))
    (hW : MeasurableSet W) (p : ℝ) (hp : 0 ≤ p)
    (h : ∀ x, ν.real (Prod.mk x ⁻¹' W) ≤ p) : (μ.prod ν).real W ≤ p := by
  have h1 : (μ.prod ν) W ≤ ENNReal.ofReal p := by
    rw [Measure.prod_apply hW]
    have : ∀ x, ν (Prod.mk x ⁻¹' W) ≤ ENNReal.ofReal p := fun x => by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (h x)
    refine (lintegral_mono this).trans (le_of_eq ?_)
    rw [lintegral_const, measure_univ, mul_one]
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal hp] at h2

/-! ### The decision -/

section Plan

variable {t1 t2 : ℕ}

/-- The validation event, as a set of (training batch, validation batch). -/
def accSet (σ tol c : ℝ) :
    Set ((Fin t1 → Observation n m) × (Fin t2 → Observation n m)) :=
  {p | (∑ i, ((p.2 i).2 - frobeniusInner (tr0 tol (rec0 σ tol p.1)) (p.2 i).1) ^ 2) ≤ c}

lemma measurable_B (σ tol : ℝ) :
    Measurable (fun x : Fin T → Observation n m => tr0 tol (rec0 σ tol x)) := by
  have h : Measurable (fun x : Fin T → Observation n m => rec0 σ tol x) := by
    have g : Measurable (fun x : Fin T → Observation n m => (x, fun _ : ℕ => false)) :=
      measurable_id.prodMk measurable_const
    exact (measurable_recover (n := n) (m := m) (T := T) σ tol).comp g
  exact (measurable_truncation (n := n) (m := m) tol (fun _ => false)).comp h

lemma measurable_accSet (σ tol c : ℝ) :
    MeasurableSet (accSet (n := n) (m := m) (t1 := t1) (t2 := t2) σ tol c) := by
  refine measurableSet_le (Finset.measurable_sum _ fun i _ => Measurable.pow_const ?_ 2)
    measurable_const
  have hv : Measurable (fun p : (Fin t1 → Observation n m) × (Fin t2 → Observation n m) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hB : Measurable (fun p : (Fin t1 → Observation n m) × (Fin t2 → Observation n m) =>
      tr0 tol (rec0 σ tol p.1)) := (measurable_B σ tol).comp measurable_fst
  refine (measurable_snd.comp hv).sub ?_
  unfold frobeniusInner
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
  exact ((measurable_entry a b).comp hB).mul ((measurable_entry a b).comp (measurable_fst.comp hv))

lemma slice_eq (σ tol c : ℝ) (A : Mat n m) (x : Fin t1 → Observation n m) :
    (Measure.pi (fun _ : Fin t2 => fullObservationLaw σ A)).real
        (Prod.mk x ⁻¹' accSet σ tol c)
      = (gT t2).real {g | tau σ A (tr0 tol (rec0 σ tol x)) ^ 2 * ∑ t, g t ^ 2 ≤ c} :=
  stat_prob σ A (tr0 tol (rec0 σ tol x)) (Set.Iic c) measurableSet_Iic

end Plan

lemma exp_seven : 7 * Real.exp (-7) ≤ 1 / 100 := by
  have h1 : (700:ℝ) ≤ Real.exp 7 := by
    have a := Real.exp_one_gt_d9
    have : Real.exp 7 = Real.exp 1 ^ 7 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have b : (2.718:ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have c : (700:ℝ) ≤ (2.718:ℝ) ^ 7 := by norm_num
    linarith
  rw [Real.exp_neg]
  have h2 : (Real.exp 7)⁻¹ ≤ (700:ℝ)⁻¹ := by
    exact inv_anti₀ (by norm_num) h1
  linarith

end MatrixSenseRank.Testing.Supplement.Dev.Rec

namespace MatrixSenseRank.Testing.Supplement

open Dev.Rec in
/-- Theorem 2, printed pp.21--22 / PDF pp.22--23. One algorithm and all its absolute
constants are fixed before dimensions, known noise, accuracy, and hidden target. -/
theorem chk_theorem_2 :
    ∃ C Csample : ℝ, 0 < C ∧ 0 < Csample ∧
      ∃ (n₀ : ℕ) (P Q : PNormReg.Program) (K d L e : ℕ),
        0 < L ∧
        PolynomialHalting P K d ∧ PolynomialHalting Q K d ∧
        (∀ n m : ℕ, 0 < n → 0 < m → ∀ tol : ℝ, 0 < tol →
          ∀ (M : Mat n m) (ω : ℕ → Bool),
            ApproxRankOne M (numericalTruncation Q K d tol M ω) tol) ∧
        ∀ n m : ℕ, 0 < n → 0 < m → n₀ ≤ max n m →
          ∀ σ ε : ℝ, 0 ≤ σ → 0 < ε →
            let T := trainingCount C n m σ (ε / Real.sqrt 2) +
              validationCount σ (ε / Real.sqrt 2)
            (T : ℝ) ≤ Csample * ((max n m : ℕ) * (1 + σ ^ 2 / ε ^ 2) +
              (1 + σ ^ 2 / ε ^ 2) ^ 2) ∧
            ∃ test : StatisticalTest (Observation n m) T,
              ImplementsCandesPlan P Q K d C σ ε test ∧
              (∀ (s : Fin T → Observation n m) (ω : ℕ → Bool),
                candesPlanWork P K d C σ ε s ω ≤
                  workBound L e [(n : ℤ), (m : ℤ), (T : ℤ)]
                    (recoveryInputs σ ε s)) ∧
              RankGuarantee test (fullObservationLaw σ) 1 ε ((2 : ℝ) / 3) := by
  refine ⟨2000000, 300000000, by norm_num, by norm_num, 7, prog PS, prog QS, 1000000000, 10,
    workL, 20, workL_pos, PS_halting, QS_halting, ?_, ?_⟩
  · intro n m _ hm tol htol M ω
    rw [trunc_indep]
    refine ⟨tr0_rank tol M, fun N hN => ?_⟩
    rw [frob_eq_nrm, frob_eq_nrm]
    exact tr0_approx hm tol htol M N hN
  intro n m hn hm hmax σ ε hσ hε T
  set ρ := ε / Real.sqrt 2 with hρ
  have hρ0 : 0 < ρ := div_pos hε (by positivity)
  have hρsq : ρ ^ 2 = ε ^ 2 / 2 := by
    rw [hρ, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  set t1 := trainingCount 2000000 n m σ ρ with ht1
  set t2 := validationCount σ ρ with ht2
  have hT : T = t1 + t2 := rfl
  set Mx : ℝ := ((max n m : ℕ) : ℝ) with hMx
  have hMx1 : 1 ≤ Mx := by
    rw [hMx]
    exact_mod_cast (le_trans hn (le_max_left n m) : 0 < max n m)
  have hMx7 : 7 ≤ Mx := by rw [hMx]; exact_mod_cast hmax
  have hMxr : max (n:ℝ) (m:ℝ) = Mx := by rw [hMx, Nat.cast_max]
  have htc1 : t1 = ⌈2000000 * Mx * (1 + σ ^ 2 / (ρ / 8) ^ 2)⌉₊ := by
    rw [ht1, hMx]; rfl
  have htc2 : t2 = ⌈42 * (1 + σ ^ 2 / ρ ^ 2) ^ 2⌉₊ := rfl
  have ht1low : 2000000 * Mx * (1 + σ ^ 2 / (ρ / 8) ^ 2) ≤ t1 := by
    rw [htc1]; exact Nat.le_ceil _
  have ht2low : 42 * (1 + σ ^ 2 / ρ ^ 2) ^ 2 ≤ t2 := by rw [htc2]; exact Nat.le_ceil _
  constructor
  · set u := σ ^ 2 / ε ^ 2 with hu
    have hu0 : 0 ≤ u := by positivity
    have e1 : σ ^ 2 / (ρ / 8) ^ 2 = 128 * u := by
      rw [div_pow, hρsq, hu]; field_simp; ring
    have e2 : σ ^ 2 / ρ ^ 2 = 2 * u := by
      rw [hρsq, hu]; field_simp
    have a : (t1:ℝ) ≤ 2000000 * Mx * (1 + 128 * u) + 1 := by
      rw [← e1, htc1]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have b : (t2:ℝ) ≤ 42 * (1 + 2 * u) ^ 2 + 1 := by
      rw [← e2, htc2]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have c : 2000000 * Mx * (1 + 128 * u) ≤ 256000000 * (Mx * (1 + u)) := by
      have : 2000000 * (1 + 128 * u) ≤ 256000000 * (1 + u) := by linarith
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ Mx by linarith)
      linarith
    have d : 42 * (1 + 2 * u) ^ 2 ≤ 168 * (1 + u) ^ 2 := by nlinarith
    have f : 1 ≤ Mx * (1 + u) := one_le_mul_of_one_le_of_one_le hMx1 (by linarith)
    have g : 1 ≤ (1 + u) ^ 2 := one_le_pow₀ (by linarith)
    rw [hT, Nat.cast_add]
    linarith
  set tol := ρ / 8 / 2 with htol
  have htol0 : 0 < tol := by positivity
  set c := (σ ^ 2 + ρ ^ 2 / 2) * (t2 : ℝ) with hc
  let Φ : (Fin (t1 + t2) → Observation n m)
      → (Fin t1 → Observation n m) × (Fin t2 → Observation n m) :=
    fun s => (fun i => s (Fin.castAdd t2 i), fun j => s (Fin.natAdd t1 j))
  have hΦ : Measurable Φ :=
    (measurable_pi_lambda _ fun i => measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun i => measurable_pi_apply _)
  set W := accSet (n := n) (m := m) (t1 := t1) (t2 := t2) σ tol c with hW
  have hWm : MeasurableSet W := measurable_accSet σ tol c
  classical
  let dec : (Fin (t1 + t2) → Observation n m) → Bool := fun s => if Φ s ∈ W then true else false
  have hdec : Measurable dec := Measurable.ite (hΦ hWm) measurable_const measurable_const
  have dec_iff : ∀ s, dec s = true ↔ Φ s ∈ W := fun s => by
    by_cases h : Φ s ∈ W <;> simp [dec, h]
  have hplan : ∀ (s : Fin (t1 + t2) → Observation n m) (ω : (ℕ → Bool) × (ℕ → Bool)),
      candesPlanDecision (prog PS) (prog QS) 1000000000 10 2000000 σ ε s ω = dec s := by
    intro s ω
    rw [Bool.eq_iff_iff, dec_iff]
    have e : candesPlanDecision (prog PS) (prog QS) 1000000000 10 2000000 σ ε s ω = true ↔
        (∑ i : Fin t2, ((s (Fin.natAdd t1 i)).2 - frobeniusInner
          (numericalTruncation (prog QS) 1000000000 10 tol
            (recover (prog PS) 1000000000 10 σ tol (fun i : Fin t1 => s (Fin.castAdd t2 i)) ω.1)
            ω.2) (s (Fin.natAdd t1 i)).1) ^ 2) ≤ c := by
      unfold candesPlanDecision
      exact decide_eq_true_iff
    rw [e, recover_indep, trunc_indep]
    rfl
  have hk : IsMarkovKernel (Kernel.deterministic dec hdec) := inferInstance
  let test : StatisticalTest (Observation n m) (t1 + t2) := ⟨Kernel.deterministic dec hdec, hk⟩
  have hacc : ∀ s, test.accept s = if dec s = true then 1 else 0 := by
    intro s
    show ((Kernel.deterministic dec hdec) s {true}).toReal = _
    rw [Kernel.deterministic_apply' hdec s (measurableSet_singleton _)]
    by_cases h : dec s = true
    · simp [h]
    · simp [h]
  have hcoin : IsProbabilityMeasure PNormReg.coinTape := by
    unfold PNormReg.coinTape; infer_instance
  refine ⟨test, ?_, ?_, ?_⟩
  · intro s
    rw [hacc]
    simp only [hplan]
    rw [integral_const, probReal_univ, one_smul]
  · intro s ω
    exact work_bound (t1 := t1) (t2 := t2) hn hm σ ε hε s ω
  intro A hA1 _
  have hAip : ip A A = 1 := by
    rw [frob_eq_nrm] at hA1
    have := congrArg (fun x => x ^ 2) hA1
    simpa [nrm, Real.sq_sqrt (ip_self_nonneg A)] using this
  set μ := fullObservationLaw σ A with hμ
  have haccept : acceptance test μ
      = ((Measure.pi (fun _ : Fin t1 => μ)).prod (Measure.pi (fun _ : Fin t2 => μ))).real W := by
    have h1 : acceptance test μ
        = (Measure.pi (fun _ : Fin (t1 + t2) => μ)).real (Φ ⁻¹' W) := by
      unfold acceptance
      rw [← integral_indicator_one (hΦ hWm)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      show test.accept s = (Φ ⁻¹' W).indicator 1 s
      rw [hacc]
      by_cases h : Φ s ∈ W
      · rw [if_pos ((dec_iff s).2 h), Set.indicator_of_mem (show s ∈ Φ ⁻¹' W from h), Pi.one_apply]
      · rw [if_neg (mt (dec_iff s).1 h), Set.indicator_of_notMem (show s ∉ Φ ⁻¹' W from h)]
    rw [h1]
    exact (pi_split μ t1 t2).measureReal_preimage hWm.nullMeasurableSet
  change (A.rank ≤ 1 → (2:ℝ) / 3 ≤ acceptance test μ) ∧
    (ε ≤ rankDistance 1 A → acceptance test μ ≤ 1 - 2 / 3)
  rw [haccept]
  constructor
  · intro hrank
    set G : Set (Fin t1 → Observation n m) :=
      {x | nrm (A - tr0 tol (rec0 σ tol x)) ≤ 3 * tol} with hG
    have hGm : MeasurableSet G := by
      have h : Measurable (fun x : Fin t1 → Observation n m =>
          nrm (A - tr0 tol (rec0 σ tol x))) := by
        unfold nrm ip
        refine (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_).sqrt
        have h : Measurable (fun x : Fin t1 → Observation n m =>
            (A - tr0 tol (rec0 σ tol x)) i j) :=
          measurable_const.sub ((measurable_entry i j).comp (measurable_B σ tol))
        exact h.mul h
      exact measurableSet_le h measurable_const
    have hGprob : 99 / 100 ≤ (Measure.pi (fun _ : Fin t1 => μ)).real G := by
      have hT1 : 500000 * (max n m : ℝ) ≤ t1 := by
        rw [hMxr]
        refine le_trans ?_ ht1low
        have h1 : (1:ℝ) ≤ 1 + σ ^ 2 / (ρ / 8) ^ 2 := le_add_of_nonneg_right (by positivity)
        have := le_mul_of_one_le_right (show 0 ≤ 2000000 * Mx by linarith) h1
        linarith
      have hT2 : 500000 * (max n m : ℝ) * (σ ^ 2 / tol ^ 2) ≤ t1 := by
        rw [hMxr]
        refine le_trans ?_ ht1low
        have e : σ ^ 2 / tol ^ 2 = 4 * (σ ^ 2 / (ρ / 8) ^ 2) := by
          rw [htol]; field_simp; ring
        rw [e]
        have h0 : 0 ≤ Mx * (σ ^ 2 / (ρ / 8) ^ 2) := mul_nonneg (by linarith) (by positivity)
        have : 2000000 * Mx * (1 + σ ^ 2 / (ρ / 8) ^ 2)
            = 2000000 * Mx + 500000 * Mx * (4 * (σ ^ 2 / (ρ / 8) ^ 2)) := by ring
        rw [this]
        linarith
      obtain ⟨bad, hbad, good⟩ := recovery_good (T := t1) hn hm σ tol hσ htol0 hT1 hT2 A hrank
      rw [hμ, pi_fullObs, map_measureReal_apply (measurable_obs A) hGm]
      have hsub : badᶜ ⊆ obs (T := t1) A ⁻¹' G := by
        intro w hw
        have h1 := good w hw (fun _ => false)
        rw [frob_eq_nrm] at h1
        change nrm (A - rec0 σ tol (obs A w)) ≤ tol at h1
        change nrm (A - tr0 tol (rec0 σ tol (obs A w))) ≤ 3 * tol
        set M := rec0 σ tol (obs A w) with hM
        have h2 := tr0_approx hm tol htol0 M A hrank
        have h3 : nrm (M - A) = nrm (A - M) := by
          have : M - A = (-1 : ℝ) • (A - M) := by
            rw [neg_one_smul, neg_sub]
          rw [this, nrm_smul', abs_neg, abs_one, one_mul]
        have h4 := nrm_add_le (A - M) (M - tr0 tol M)
        have e : A - M + (M - tr0 tol M) = A - tr0 tol M := by abel
        rw [e] at h4
        linarith
      refine le_trans ?_ (measureReal_mono hsub)
      have h1 : (1:ℝ) ≤ (smp n m t1 σ).real bad + (smp n m t1 σ).real badᶜ := by
        have := measureReal_union_le (μ := smp n m t1 σ) bad badᶜ
        rwa [Set.union_compl_self, probReal_univ] at this
      have h7 : 7 * Real.exp (-(max n m : ℝ)) ≤ 1 / 100 := by
        refine le_trans ?_ exp_seven
        rw [hMxr]
        have := Real.exp_le_exp.2 (neg_le_neg hMx7)
        linarith
      linarith
    have hslice : ∀ x ∈ G, (3:ℝ) / 4
        ≤ (Measure.pi (fun _ : Fin t2 => μ)).real (Prod.mk x ⁻¹' W) := by
      intro x hx
      rw [hW, hμ, slice_eq]
      set B := tr0 tol (rec0 σ tol x) with hB
      have htau : tau σ A B ^ 2 ≤ σ ^ 2 + ρ ^ 2 / 16 := by
        rw [tau_sq]
        have h1 : nrm (A - B) ≤ 3 * tol := hx
        have h2 := pow_le_pow_left₀ (nrm_nonneg' _) h1 2
        unfold nrm at h2
        rw [Real.sq_sqrt (ip_self_nonneg _)] at h2
        have e : (3 * tol) ^ 2 = 9 / 256 * ρ ^ 2 := by rw [htol]; ring
        have := sq_nonneg ρ
        linarith
      have hv := valid_yes (T := t2) σ ρ (tau σ A B) hρ0 ht2low htau
      rw [← hc] at hv
      have h1 : (1:ℝ) ≤ (gT t2).real {g | tau σ A B ^ 2 * ∑ t, g t ^ 2 ≤ c}
          + (gT t2).real {g | c < tau σ A B ^ 2 * ∑ t, g t ^ 2} := by
        have := measureReal_union_le (μ := gT t2) {g | tau σ A B ^ 2 * ∑ t, g t ^ 2 ≤ c}
          {g | c < tau σ A B ^ 2 * ∑ t, g t ^ 2}
        have e : {g : Fin t2 → ℝ | tau σ A B ^ 2 * ∑ t, g t ^ 2 ≤ c}
            ∪ {g | c < tau σ A B ^ 2 * ∑ t, g t ^ 2} = Set.univ := by
          ext g; simp [le_or_gt]
        rwa [e, probReal_univ] at this
      linarith
    have := prod_ge (Measure.pi (fun _ : Fin t1 => μ)) (Measure.pi (fun _ : Fin t2 => μ)) W hWm G
      hGm (3 / 4) (by norm_num) hslice
    linarith
  · intro hfar
    have e : (1:ℝ) - 2 / 3 = 1 / 3 := by norm_num
    rw [e]
    refine prod_le _ _ W hWm (1 / 3) (by norm_num) fun x => ?_
    rw [hW, hμ, slice_eq]
    set B := tr0 tol (rec0 σ tol x) with hB
    have htau : σ ^ 2 + ρ ^ 2 ≤ tau σ A B ^ 2 := by
      rw [tau_sq]
      have := far_from_rank_one hn hm A B hAip (tr0_rank _ _) ε hε hfar
      linarith
    have hv := valid_no (T := t2) σ ρ (tau σ A B) hρ0 ht2low htau
    rwa [← hc] at hv

end MatrixSenseRank.Testing.Supplement
end

theorem solution : type_of% @MatrixSenseRank.Testing.Supplement.chk_theorem_2 := @MatrixSenseRank.Testing.Supplement.chk_theorem_2
