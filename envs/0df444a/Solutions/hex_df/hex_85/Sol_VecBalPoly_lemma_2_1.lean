-- Prove2me | solution 1 for VecBalPoly.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:25:42.709948+00:00
-- url     : https://prove2.me/submissions/94a43d51-7e47-4efe-884a-a70aa54eb668

import Mathlib
import Definitions.hex_97.hex_b5.Def_MatMulTimeLP_RealRAM
import Definitions.hex_19.hex_f6.Def_VecBalPoly_Admissible
import Definitions.hex_48.hex_6a.Def_VecBalPoly_realOps
import Definitions.hex_7f.hex_13.Def_VecBalPoly_IsClean
import Definitions.hex_64.hex_0a.Def_VecBalPoly_u
import Definitions.hex_62.hex_3a.Def_VecBalPoly_L
import Definitions.hex_78.hex_4c.Def_VecBalPoly_Phi
import Definitions.hex_19.hex_24.Def_VecBalPoly_GoodDir
import Theorems.hex_ed.hex_66.Thm_VecBalPoly_proposition_4_5
import Definitions.hex_6e.hex_4e.Def_VecBalPoly_stateLayout
import Theorems.hex_25.hex_55.Thm_VecBalPoly_lemma_D_1
import Theorems.hex_22.hex_72.Thm_VecBalPoly_lemma_D_2

section
set_option autoImplicit false
set_option linter.all false

/-!
A small structured language over the deterministic part of the real RAM, its compiler to
`MatMulTimeLP.Program`, and total-correctness rules with bounds on steps and real operations.
-/

namespace VecBalPoly.Dev.RAM

open MatMulTimeLP

/-- The memory of the machine (a state without its program counter). -/
structure Mem where
  R : ℕ → ℝ
  N : ℕ → ℕ

/-- Straight-line admissible instructions. -/
inductive Op where
  | rconst (i : ℕ) (q : ℚ)
  | radd (i : ℕ) (j : ℕ) (k : ℕ)
  | rsub (i : ℕ) (j : ℕ) (k : ℕ)
  | rmul (i : ℕ) (j : ℕ) (k : ℕ)
  | rdiv (i : ℕ) (j : ℕ) (k : ℕ)
  | rload (i : ℕ) (j : ℕ)
  | rstore (i : ℕ) (j : ℕ)
  | nconst (i : ℕ) (m : ℕ)
  | nadd (i : ℕ) (j : ℕ) (k : ℕ)
  | nsub (i : ℕ) (j : ℕ) (k : ℕ)
  | nload (i : ℕ) (j : ℕ)
  | nstore (i : ℕ) (j : ℕ)

noncomputable def Op.toInstr : Op → Instr
  | .rconst i q => .rconst i (q : ℝ)
  | .radd i j k => .radd i j k
  | .rsub i j k => .rsub i j k
  | .rmul i j k => .rmul i j k
  | .rdiv i j k => .rdiv i j k
  | .rload i j => .rload i j
  | .rstore i j => .rstore i j
  | .nconst i m => .nconst i m
  | .nadd i j k => .nadd i j k
  | .nsub i j k => .nsub i j k
  | .nload i j => .nload i j
  | .nstore i j => .nstore i j

/-- The effect of a straight-line instruction on the memory. -/
noncomputable def Op.eff : Op → Mem → Mem
  | .rconst i q, m => ⟨Function.update m.R i (q : ℝ), m.N⟩
  | .radd i j k, m => ⟨Function.update m.R i (m.R j + m.R k), m.N⟩
  | .rsub i j k, m => ⟨Function.update m.R i (m.R j - m.R k), m.N⟩
  | .rmul i j k, m => ⟨Function.update m.R i (m.R j * m.R k), m.N⟩
  | .rdiv i j k, m => ⟨Function.update m.R i (m.R j / m.R k), m.N⟩
  | .rload i j, m => ⟨Function.update m.R i (m.R (m.N j)), m.N⟩
  | .rstore i j, m => ⟨Function.update m.R (m.N i) (m.R j), m.N⟩
  | .nconst i v, m => ⟨m.R, Function.update m.N i v⟩
  | .nadd i j k, m => ⟨m.R, Function.update m.N i (m.N j + m.N k)⟩
  | .nsub i j k, m => ⟨m.R, Function.update m.N i (m.N j - m.N k)⟩
  | .nload i j, m => ⟨m.R, Function.update m.N i (m.N (m.N j))⟩
  | .nstore i j, m => ⟨m.R, Function.update m.N (m.N i) (m.N j)⟩

/-- The number of counted real operations of a straight-line instruction. -/
def Op.cost : Op → ℕ
  | .radd _ _ _ => 1
  | .rsub _ _ _ => 1
  | .rmul _ _ _ => 1
  | .rdiv _ _ _ => 1
  | _ => 0

/-- Branch conditions. -/
inductive Cond where
  | rlt (i : ℕ) (j : ℕ)
  | nlt (i : ℕ) (j : ℕ)

def Cond.holds : Cond → Mem → Prop
  | .rlt i j, m => m.R i < m.R j
  | .nlt i j, m => m.N i < m.N j

def Cond.cost : Cond → ℕ
  | .rlt _ _ => 1
  | .nlt _ _ => 0

def Cond.instr : Cond → ℕ → Instr
  | .rlt i j, l => .rblt i j l
  | .nlt i j, l => .nblt i j l

/-- Structured programs. Unconditional jumps of the compiled code use `N[0] < N[1]`. -/
inductive Stmt where
  | skip
  | op (o : Op)
  | seq (a : Stmt) (b : Stmt)
  | ite (c : Cond) (a : Stmt) (b : Stmt)
  | loop (c : Cond) (body : Stmt)

def Stmt.size : Stmt → ℕ
  | .skip => 0
  | .op _ => 1
  | .seq a b => a.size + b.size
  | .ite _ a b => a.size + b.size + 2
  | .loop _ body => body.size + 3

/-- Compile a structured program to be placed at offset `off`. -/
noncomputable def compile : Stmt → ℕ → Program
  | .skip, _ => []
  | .op o, _ => [o.toInstr]
  | .seq a b, off => compile a off ++ compile b (off + a.size)
  | .ite c a b, off =>
      [c.instr (off + 1 + b.size + 1)] ++ (compile b (off + 1) ++
        ([Instr.nblt 0 1 (off + 1 + b.size + 1 + a.size)] ++ compile a (off + 1 + b.size + 1)))
  | .loop c body, off =>
      [c.instr (off + 2)] ++ ([Instr.nblt 0 1 (off + 2 + body.size + 1)] ++
        (compile body (off + 2) ++ [Instr.nblt 0 1 off]))

/-- The closed program of a structured program. -/
noncomputable def prog (S : Stmt) : Program := compile S 0 ++ [Instr.halt]

theorem compile_length (S : Stmt) : ∀ off, (compile S off).length = S.size := by
  induction S with
  | skip => intro off; rfl
  | op o => intro off; rfl
  | seq a b iha ihb => intro off; simp [compile, Stmt.size, iha, ihb]
  | ite c a b iha ihb => intro off; simp [compile, Stmt.size, iha, ihb]; lia
  | loop c body ih => intro off; simp [compile, Stmt.size, ih]

theorem op_admissible (o : Op) : InstrAdmissible o.toInstr := by
  cases o <;> simp [Op.toInstr, InstrAdmissible]

theorem cond_admissible (c : Cond) (l : ℕ) : InstrAdmissible (c.instr l) := by
  cases c <;> simp [Cond.instr, InstrAdmissible]

theorem compile_admissible (S : Stmt) : ∀ off, Admissible (compile S off) := by
  unfold Admissible
  induction S with
  | skip => intro off i hi; simp [compile] at hi
  | op o =>
      intro off i hi
      simp only [compile, List.mem_singleton] at hi
      subst hi; exact op_admissible o
  | seq a b iha ihb =>
      intro off i hi
      simp only [compile, List.mem_append] at hi
      rcases hi with h | h
      exacts [iha _ _ h, ihb _ _ h]
  | ite c a b iha ihb =>
      intro off i hi
      simp only [compile, List.mem_append, List.mem_singleton] at hi
      rcases hi with h | h | h | h
      · subst h; exact cond_admissible _ _
      · exact ihb _ _ h
      · subst h; simp [InstrAdmissible]
      · exact iha _ _ h
  | loop c body ih =>
      intro off i hi
      simp only [compile, List.mem_append, List.mem_singleton] at hi
      rcases hi with h | h | h | h
      · subst h; exact cond_admissible _ _
      · subst h; simp [InstrAdmissible]
      · exact ih _ _ h
      · subst h; simp [InstrAdmissible]

theorem prog_admissible (S : Stmt) : Admissible (prog S) := by
  intro i hi
  simp only [prog, List.mem_append, List.mem_singleton] at hi
  rcases hi with h | h
  · exact compile_admissible S 0 i h
  · subst h; simp [InstrAdmissible]

/-- The code `l` sits in `P` at offset `off`. -/
def CodeAt (P : Program) (off : ℕ) (l : List Instr) : Prop :=
  ∃ pre suf : List Instr, P = pre ++ l ++ suf ∧ pre.length = off

theorem CodeAt.left {P : Program} {off : ℕ} {a b : List Instr} (h : CodeAt P off (a ++ b)) :
    CodeAt P off a := by
  obtain ⟨pre, suf, h1, h2⟩ := h
  exact ⟨pre, b ++ suf, by simp [h1], h2⟩

theorem CodeAt.right {P : Program} {off : ℕ} {a b : List Instr} (h : CodeAt P off (a ++ b)) :
    CodeAt P (off + a.length) b := by
  obtain ⟨pre, suf, h1, h2⟩ := h
  exact ⟨pre ++ a, suf, by simp [h1], by simp [h2]⟩

theorem CodeAt.head {P : Program} {off : ℕ} {x : Instr} {l : List Instr}
    (h : CodeAt P off ([x] ++ l)) : P[off]? = some x := by
  obtain ⟨pre, suf, h1, h2⟩ := h
  subst h2
  simp [h1]

theorem CodeAt.tail {P : Program} {off : ℕ} {x : Instr} {l : List Instr}
    (h : CodeAt P off ([x] ++ l)) : CodeAt P (off + 1) l := h.right

/-- `Run P s t r s'`: from `s`, `t` unhalted deterministic steps of `P` lead to `s'`, of which `r`
are counted real operations. -/
inductive Run (P : Program) : State → ℕ → ℕ → State → Prop where
  | refl (s : State) : Run P s 0 0 s
  | snoc {s s1 s2 : State} {t r c : ℕ} : Run P s t r s1 → ¬ IsHalted P s1 →
      (∀ (ω : Tape) (t0 : ℕ), step P ω t0 s1 = s2) →
      (∀ (_ : DecidablePred (fun o => IsRealOp o)),
        c = if IsRealOp P[s1.pc]? then 1 else 0) →
      Run P s (t + 1) (r + c) s2

theorem Run.trans {P : Program} {s s1 s2 : State} {t1 r1 t2 r2 : ℕ}
    (h1 : Run P s t1 r1 s1) (h2 : Run P s1 t2 r2 s2) : Run P s (t1 + t2) (r1 + r2) s2 := by
  induction h2 with
  | refl => simpa using h1
  | snoc _ hh hs hc ih =>
      rw [← add_assoc, ← add_assoc]
      exact Run.snoc ih hh hs hc

/-- One-step run from the instruction at the program counter. -/
theorem Run.one {P : Program} {s s' : State} {i : Instr} (hi : P[s.pc]? = some i)
    (hh : i ≠ Instr.halt) (c : ℕ)
    (hs : ∀ (ω : Tape) (t0 : ℕ), step P ω t0 s = s')
    (hc : ∀ (_ : DecidablePred (fun o => IsRealOp o)),
      c = if IsRealOp (some i) then 1 else 0) :
    Run P s 1 c s' := by
  have h := Run.snoc (P := P) (c := c) (Run.refl s)
    (by simp [IsHalted, hi, hh]) hs (by simpa [hi] using hc)
  simpa using h

theorem run_op {P : Program} {pc : ℕ} (o : Op) (m : Mem) (h : P[pc]? = some o.toInstr) :
    Run P ⟨pc, m.R, m.N⟩ 1 o.cost ⟨pc + 1, (o.eff m).R, (o.eff m).N⟩ := by
  refine Run.one (i := o.toInstr) h ?_ _ ?_ ?_
  · cases o <;> simp [Op.toInstr]
  · intro ω t0
    cases o <;> simp [step, h, Op.toInstr, Op.eff]
  · intro _
    cases o <;> simp [Op.toInstr, IsRealOp, Op.cost]

theorem run_cond_true {P : Program} {pc l : ℕ} (c : Cond) (m : Mem)
    (h : P[pc]? = some (c.instr l)) (hc : c.holds m) :
    Run P ⟨pc, m.R, m.N⟩ 1 c.cost ⟨l, m.R, m.N⟩ := by
  refine Run.one (i := c.instr l) h ?_ _ ?_ ?_
  · cases c <;> simp [Cond.instr]
  · intro ω t0
    cases c <;> simp only [Cond.holds] at hc <;> simp [step, h, Cond.instr, hc]
  · intro _
    cases c <;> simp [Cond.instr, IsRealOp, Cond.cost]

theorem run_cond_false {P : Program} {pc l : ℕ} (c : Cond) (m : Mem)
    (h : P[pc]? = some (c.instr l)) (hc : ¬ c.holds m) :
    Run P ⟨pc, m.R, m.N⟩ 1 c.cost ⟨pc + 1, m.R, m.N⟩ := by
  refine Run.one (i := c.instr l) h ?_ _ ?_ ?_
  · cases c <;> simp [Cond.instr]
  · intro ω t0
    cases c <;> simp only [Cond.holds] at hc <;> simp [step, h, Cond.instr, hc]
  · intro _
    cases c <;> simp [Cond.instr, IsRealOp, Cond.cost]

theorem run_jump {P : Program} {pc l : ℕ} (m : Mem)
    (h : P[pc]? = some (Instr.nblt 0 1 l)) (hc : m.N 0 < m.N 1) :
    Run P ⟨pc, m.R, m.N⟩ 1 0 ⟨l, m.R, m.N⟩ :=
  run_cond_true (Cond.nlt 0 1) m h hc

/-- Big-step semantics with the exact number of steps and of counted real operations of the
compiled code. -/
inductive Exec : Stmt → Mem → Mem → ℕ → ℕ → Prop where
  | skip (m : Mem) : Exec .skip m m 0 0
  | op (o : Op) (m : Mem) : Exec (.op o) m (o.eff m) 1 o.cost
  | seq {a b : Stmt} {m m1 m2 : Mem} {t1 r1 t2 r2 : ℕ} :
      Exec a m m1 t1 r1 → Exec b m1 m2 t2 r2 → Exec (.seq a b) m m2 (t1 + t2) (r1 + r2)
  | iteT {c : Cond} {a b : Stmt} {m m' : Mem} {t r : ℕ} :
      c.holds m → Exec a m m' t r → Exec (.ite c a b) m m' (1 + t) (c.cost + r)
  | iteF {c : Cond} {a b : Stmt} {m m' : Mem} {t r : ℕ} :
      ¬ c.holds m → Exec b m m' t r → m'.N 0 < m'.N 1 →
      Exec (.ite c a b) m m' (1 + t + 1) (c.cost + r)
  | loopF {c : Cond} {body : Stmt} {m : Mem} :
      ¬ c.holds m → m.N 0 < m.N 1 → Exec (.loop c body) m m 2 c.cost
  | loopT {c : Cond} {body : Stmt} {m m1 m2 : Mem} {t1 r1 t2 r2 : ℕ} :
      c.holds m → Exec body m m1 t1 r1 → m1.N 0 < m1.N 1 → Exec (.loop c body) m1 m2 t2 r2 →
      Exec (.loop c body) m m2 (1 + t1 + 1 + t2) (c.cost + r1 + r2)

/-- The compiled code simulates the big-step semantics. -/
theorem exec_run {P : Program} {S : Stmt} {m m' : Mem} {t r : ℕ} (h : Exec S m m' t r) :
    ∀ off, CodeAt P off (compile S off) →
      Run P ⟨off, m.R, m.N⟩ t r ⟨off + S.size, m'.R, m'.N⟩ := by
  induction h with
  | skip m => intro off _; exact Run.refl _
  | op o m =>
      intro off hc
      simp only [compile] at hc
      exact run_op o m (CodeAt.head (l := []) (by simpa using hc))
  | seq _ _ iha ihb =>
      intro off hc
      simp only [compile] at hc
      have h1 := iha off hc.left
      have hr := hc.right
      rw [compile_length] at hr
      have h2 := ihb _ hr
      simpa [Stmt.size, add_assoc] using h1.trans h2
  | @iteT c a b m m' t r hcond _ ih =>
      intro off hc
      simp only [compile] at hc
      have h0 := run_cond_true c m hc.head hcond
      have ha := hc.tail.right.tail
      rw [compile_length] at ha
      have h1 := ih _ ha
      have h2 := h0.trans h1
      have e : off + 1 + b.size + 1 + a.size = off + (Stmt.ite c a b).size := by
        simp [Stmt.size]; lia
      rw [e] at h2
      exact h2
  | @iteF c a b m m' t r hcond _ hj ih =>
      intro off hc
      simp only [compile] at hc
      have h0 := run_cond_false c m hc.head hcond
      have hb := hc.tail.left
      have h1 := ih _ hb
      have hj' := hc.tail.right
      rw [compile_length] at hj'
      have h2 := run_jump m' hj'.head hj
      have h3 := (h0.trans h1).trans h2
      have e : off + 1 + b.size + 1 + a.size = off + (Stmt.ite c a b).size := by
        simp [Stmt.size]; (clear * - ; omega)
      rw [e] at h3
      simpa using h3
  | @loopF c body m hcond hj =>
      intro off hc
      simp only [compile] at hc
      have h0 := run_cond_false c m hc.head hcond
      have h1 := run_jump m hc.tail.head hj
      have h2 := h0.trans h1
      have e : off + 2 + body.size + 1 = off + (Stmt.loop c body).size := by
        simp [Stmt.size]; lia
      rw [e] at h2
      simpa using h2
  | @loopT c body m m1 m2 t1 r1 t2 r2 hcond _ hj _ ih1 ih2 =>
      intro off hc
      have hc0 := hc
      simp only [compile] at hc
      have h0 := run_cond_true c m hc.head hcond
      have hb : CodeAt P (off + 2) (compile body (off + 2)) := hc.tail.tail.left
      have h1 := ih1 _ hb
      have hj' := hc.tail.tail.right
      rw [compile_length] at hj'
      have h2 := run_jump m1 (CodeAt.head (l := []) (by simpa using hj')) hj
      have h3 := ih2 off hc0
      have h4 := ((h0.trans h1).trans h2).trans h3
      simpa [add_assoc] using h4

theorem run_stateAt {P : Program} {input : List ℝ} {s : State} {t r : ℕ}
    (h : Run P (initState input) t r s) (ω : Tape) :
    stateAt P input ω t = s ∧ (∀ k < t, ¬ IsHalted P (stateAt P input ω k)) ∧
      realOps P input ω t = r := by
  classical
  induction h with
  | refl => exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _), by simp [realOps]⟩
  | @snoc s1 s2 t r c _ hh hs hc ih =>
      obtain ⟨e1, e2, e3⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · simp only [stateAt, e1]; exact hs _ _
      · intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
        · exact e2 k h
        · subst h; rw [e1]; exact hh
      · unfold realOps at e3 ⊢
        rw [Finset.range_add_one, Finset.filter_insert]
        have hc' := hc (Classical.decPred _)
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp), e3, hc', if_pos]
          rwa [e1] at h
        · rw [e3, hc', if_neg]
          · simp
          · rwa [e1] at h

/-! ### Total-correctness rules -/

/-- From `m`, `S` terminates in a memory satisfying `Q`, within `T` steps and `r` real ops. -/
def Hoare (S : Stmt) (m : Mem) (Q : Mem → Prop) (T r : ℕ) : Prop :=
  ∃ (m' : Mem) (t k : ℕ), Exec S m m' t k ∧ t ≤ T ∧ k ≤ r ∧ Q m'

theorem Hoare.mono {S : Stmt} {m : Mem} {Q Q' : Mem → Prop} {T T' r r' : ℕ}
    (h : Hoare S m Q T r) (hQ : ∀ m', Q m' → Q' m') (hT : T ≤ T') (hr : r ≤ r') :
    Hoare S m Q' T' r' := by
  obtain ⟨m', t, k, he, ht, hk, hq⟩ := h
  exact ⟨m', t, k, he, ht.trans hT, hk.trans hr, hQ _ hq⟩

theorem Hoare.op {o : Op} {m : Mem} {Q : Mem → Prop} (h : Q (o.eff m)) :
    Hoare (.op o) m Q 1 o.cost :=
  ⟨_, _, _, Exec.op o m, le_rfl, le_rfl, h⟩

theorem Hoare.seq {a b : Stmt} {m : Mem} {Q : Mem → Prop} {T1 T2 r1 r2 : ℕ}
    (h : Hoare a m (fun m1 => Hoare b m1 Q T2 r2) T1 r1) :
    Hoare (.seq a b) m Q (T1 + T2) (r1 + r2) := by
  obtain ⟨m1, t1, k1, he1, ht1, hk1, m2, t2, k2, he2, ht2, hk2, hq⟩ := h
  exact ⟨m2, _, _, Exec.seq he1 he2, by lia, by lia, hq⟩

/-- Sequencing with an intermediate assertion. -/
theorem Hoare.seq' {a b : Stmt} {m : Mem} {M Q : Mem → Prop} {T1 T2 r1 r2 : ℕ}
    (h1 : Hoare a m M T1 r1) (h2 : ∀ m1, M m1 → Hoare b m1 Q T2 r2) :
    Hoare (.seq a b) m Q (T1 + T2) (r1 + r2) :=
  Hoare.seq (h1.mono h2 le_rfl le_rfl)

/-- `while c do body`, with an invariant `I` and a decreasing measure `μ`. -/
theorem Hoare.loop {c : Cond} {body : Stmt} {I : Mem → Prop} {μ : Mem → ℕ} {T r : ℕ}
    (hjump : ∀ m, I m → m.N 0 < m.N 1)
    (hbody : ∀ m, I m → c.holds m → Hoare body m (fun m' => I m' ∧ μ m' < μ m) T r)
    (m : Mem) (hI : I m) :
    Hoare (.loop c body) m (fun m' => I m' ∧ ¬ c.holds m')
      (μ m * (T + 2) + 2) (μ m * (r + c.cost) + c.cost) := by
  induction hn : μ m using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    subst hn
    by_cases h : c.holds m
    · obtain ⟨m1, t1, k1, he1, ht1, hk1, hI1, hlt⟩ := hbody m hI h
      obtain ⟨m2, t2, k2, he2, ht2, hk2, hq⟩ := ih (μ m1) hlt m1 hI1 rfl
      refine ⟨m2, _, _, Exec.loopT h he1 (hjump _ hI1) he2, ?_, ?_, hq⟩
      · have : (μ m1 + 1) * (T + 2) ≤ μ m * (T + 2) := Nat.mul_le_mul_right _ hlt
        nlinarith
      · have : (μ m1 + 1) * (r + c.cost) ≤ μ m * (r + c.cost) := Nat.mul_le_mul_right _ hlt
        nlinarith
    · exact ⟨m, _, _, Exec.loopF h (hjump _ hI), by omega, by omega, hI, h⟩

/-! ### Straight-line blocks -/

/-- A list of straight-line instructions. -/
def block : List Op → Stmt
  | [] => .skip
  | o :: l => .seq (.op o) (block l)

noncomputable def effs (l : List Op) (m : Mem) : Mem := l.foldl (fun m o => o.eff m) m

def costs (l : List Op) : ℕ := (l.map Op.cost).sum

theorem exec_block (l : List Op) : ∀ m, Exec (block l) m (effs l m) l.length (costs l) := by
  induction l with
  | nil => intro m; exact Exec.skip m
  | cons o l ih =>
      intro m
      have h := Exec.seq (Exec.op o m) (ih (o.eff m))
      simpa [block, effs, costs, add_comm] using h

/-! ### Counting loops -/

/-- `N[i] := v`. -/
noncomputable def Mem.setN (m : Mem) (i v : ℕ) : Mem := ⟨m.R, Function.update m.N i v⟩

/-- `for N[i] = 0, …, N[n] - 1 do body`; uses `N[0] = 0` and `N[1] = 1`. -/
def forN (i n : ℕ) (body : Stmt) : Stmt :=
  .seq (.op (.nconst i 0)) (.loop (.nlt i n) (.seq body (.op (.nadd i i 1))))

/-- The rule for counting loops. `I k` is the invariant before iteration `k`; it is read on the
memory whose counter cell already holds `k`. -/
theorem Hoare.forN {i n K : ℕ} {body : Stmt} {I : ℕ → Mem → Prop} {T r : ℕ}
    (hi0 : i ≠ 0) (hi1 : i ≠ 1) (hin : i ≠ n) (m : Mem)
    (hz : m.N 0 = 0) (ho : m.N 1 = 1) (hn : m.N n = K) (hI : I 0 (m.setN i 0))
    (hbody : ∀ k, k < K → ∀ m1 : Mem, I k m1 → m1.N i = k → m1.N n = K → m1.N 0 = 0 →
      m1.N 1 = 1 →
      Hoare body m1 (fun m2 => I (k + 1) (m2.setN i (k + 1)) ∧ m2.N i = k ∧ m2.N n = K ∧
        m2.N 0 = 0 ∧ m2.N 1 = 1) T r) :
    Hoare (forN i n body) m (fun m' => I K m' ∧ m'.N i = K ∧ m'.N n = K ∧ m'.N 0 = 0 ∧
      m'.N 1 = 1) (K * (T + 3) + 3) (K * r) := by
  have hinit : Hoare (.op (.nconst i 0)) m (fun m1 => I (m1.N i) m1 ∧ m1.N i ≤ K ∧ m1.N n = K ∧
      m1.N 0 = 0 ∧ m1.N 1 = 1) 1 0 := by
    apply Hoare.op
    have e : (Op.nconst i 0).eff m = m.setN i 0 := rfl
    rw [e]
    simp [Mem.setN, Function.update_of_ne hin.symm, Function.update_of_ne hi0.symm,
      Function.update_of_ne hi1.symm, hz, ho, hn]
    simpa [Mem.setN] using hI
  have hloop : ∀ m1 : Mem, (I (m1.N i) m1 ∧ m1.N i ≤ K ∧ m1.N n = K ∧ m1.N 0 = 0 ∧ m1.N 1 = 1) →
      Hoare (.loop (.nlt i n) (.seq body (.op (.nadd i i 1)))) m1
        (fun m' => I K m' ∧ m'.N i = K ∧ m'.N n = K ∧ m'.N 0 = 0 ∧ m'.N 1 = 1)
        (K * (T + 3) + 2) (K * r) := by
    intro m1 h1
    have hL := Hoare.loop (c := .nlt i n) (body := .seq body (.op (.nadd i i 1)))
      (I := fun m1 => I (m1.N i) m1 ∧ m1.N i ≤ K ∧ m1.N n = K ∧ m1.N 0 = 0 ∧ m1.N 1 = 1)
      (μ := fun m => K - m.N i) (T := T + 1) (r := r)
      (fun m h => by rw [h.2.2.2.1, h.2.2.2.2]; exact Nat.one_pos)
      (fun m2 h hc => by
        obtain ⟨hI2, _, hn2, hz2, ho2⟩ := h
        simp only [Cond.holds, hn2] at hc
        have hb := hbody _ hc m2 hI2 rfl hn2 hz2 ho2
        have : Hoare (.seq body (.op (.nadd i i 1))) m2 (fun m' =>
            (I (m'.N i) m' ∧ m'.N i ≤ K ∧ m'.N n = K ∧ m'.N 0 = 0 ∧ m'.N 1 = 1) ∧
              K - m'.N i < K - m2.N i) (T + 1) (r + 0) := by
          refine Hoare.seq' hb (fun m3 h3 => ?_)
          obtain ⟨h31, h32, h33, h34, h35⟩ := h3
          apply Hoare.op
          have e : (Op.nadd i i 1).eff m3 = m3.setN i (m2.N i + 1) := by
            simp [Op.eff, Mem.setN, h32, h35]
          rw [e]
          have a1 : (m3.setN i (m2.N i + 1)).N i = m2.N i + 1 := by simp [Mem.setN]
          have a2 : (m3.setN i (m2.N i + 1)).N n = K := by
            simp [Mem.setN, Function.update_of_ne hin.symm, h33]
          have a3 : (m3.setN i (m2.N i + 1)).N 0 = 0 := by
            simp [Mem.setN, Function.update_of_ne hi0.symm, h34]
          have a4 : (m3.setN i (m2.N i + 1)).N 1 = 1 := by
            simp [Mem.setN, Function.update_of_ne hi1.symm, h35]
          rw [a1]
          exact ⟨⟨h31, hc, a2, a3, a4⟩, by lia⟩
        simpa using this)
      m1 h1
    refine hL.mono ?_ ?_ ?_
    · rintro m' ⟨⟨h1, h2, h3, h4, h5⟩, hc⟩
      simp only [Cond.holds, h3, not_lt] at hc
      have : m'.N i = K := le_antisymm h2 hc
      rw [this] at h1
      exact ⟨h1, this, h3, h4, h5⟩
    · have : (K - m1.N i) * (T + 3) ≤ K * (T + 3) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have e : T + 1 + 2 = T + 3 := rfl
      rw [e]; (clear * - this; omega)
    · have : (K - m1.N i) * r ≤ K * r := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      simpa [Cond.cost] using this
  exact (Hoare.seq' (a := .op (.nconst i 0)) hinit hloop).mono (fun _ h => h) (by (clear * - ; omega)) (by (clear * - ; omega))

/-! ### Index multiplication -/

/-- `N[d] := N[a] * N[b]` by repeated addition, with counter cell `c`. -/
def mulN (d a b c : ℕ) : Stmt :=
  .seq (.op (.nconst d 0)) (forN c b (.op (.nadd d d a)))

theorem Hoare.mulN {d a b c : ℕ} (m : Mem) (hz : m.N 0 = 0) (ho : m.N 1 = 1)
    (hd : d ≠ 0 ∧ d ≠ 1 ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c)
    (hc : c ≠ 0 ∧ c ≠ 1 ∧ c ≠ a ∧ c ≠ b) :
    Hoare (mulN d a b c) m
      (fun m' => m' = (m.setN d (m.N a * m.N b)).setN c (m.N b)) (m.N b * 4 + 4) 0 := by
  obtain ⟨d0, d1, da, db, dc⟩ := hd
  obtain ⟨c0, c1, ca, cb⟩ := hc
  have hinit : Hoare (.op (.nconst d 0)) m (fun m1 => m1 = m.setN d 0) 1 0 := by
    apply Hoare.op; rfl
  refine (Hoare.seq' hinit (fun m1 h1 => ?_)).mono (fun _ h => h)
    (show 1 + (m.N b * (1 + 3) + 3) ≤ _ by lia) (show 0 + m.N b * 0 ≤ _ by simp)
  subst h1
  have hloop := Hoare.forN (i := c) (n := b) (K := m.N b) (body := .op (.nadd d d a))
    (I := fun k m2 => m2 = (m.setN d (k * m.N a)).setN c k) (T := 1) (r := 0)
    c0 c1 cb (m.setN d 0)
    (by simp [Mem.setN, Function.update_of_ne d0.symm, hz])
    (by simp [Mem.setN, Function.update_of_ne d1.symm, ho])
    (by simp [Mem.setN, Function.update_of_ne db.symm])
    (by simp)
    (fun k _ m2 hI _ _ _ _ => by
      subst hI
      apply Hoare.op
      have e : (Op.nadd d d a).eff ((m.setN d (k * m.N a)).setN c k)
          = (m.setN d ((k + 1) * m.N a)).setN c k := by
        simp only [Op.eff, Mem.setN, Mem.mk.injEq, true_and]
        funext x
        rcases eq_or_ne x d with h1 | h1
        · subst h1
          rw [Function.update_self, Function.update_of_ne dc,
            Function.update_of_ne dc, Function.update_self, Function.update_of_ne ca.symm,
            Function.update_of_ne da.symm, Function.update_self, add_mul, one_mul]
        · rw [Function.update_of_ne h1]
          rcases eq_or_ne x c with h2 | h2
          · subst h2; simp
          · simp [h1, h2]
      rw [e]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [Mem.setN]
      · simp [Mem.setN]
      · simp [Mem.setN, Function.update_of_ne cb.symm, Function.update_of_ne db.symm]
      · simp [Mem.setN, Function.update_of_ne c0.symm, Function.update_of_ne d0.symm, hz]
      · simp [Mem.setN, Function.update_of_ne c1.symm, Function.update_of_ne d1.symm, ho])
  refine hloop.mono (fun m' h => ?_) le_rfl le_rfl
  rw [h.1, mul_comm]

/-! ### The closed program -/

end VecBalPoly.Dev.RAM
end

section
set_option autoImplicit false
set_option linter.all false

namespace VecBalPoly.Dev.D1P

open VecBalPoly.Dev.RAM MatMulTimeLP Finset

/-- Termination in a memory satisfying `Q` with at most `r` counted real operations. -/
def H (S : Stmt) (m : Mem) (Q : Mem → Prop) (r : ℕ) : Prop :=
  ∃ (m' : Mem) (t k : ℕ), Exec S m m' t k ∧ k ≤ r ∧ Q m'

theorem H.mono {S : Stmt} {m : Mem} {Q Q' : Mem → Prop} {r r' : ℕ} (h : H S m Q r)
    (hQ : ∀ m', Q m' → Q' m') (hr : r ≤ r') : H S m Q' r' := by
  obtain ⟨m', t, k, he, hk, hq⟩ := h
  exact ⟨m', t, k, he, hk.trans hr, hQ _ hq⟩

theorem H.skip {m : Mem} {Q : Mem → Prop} {r : ℕ} (h : Q m) : H .skip m Q r :=
  ⟨m, 0, 0, Exec.skip m, Nat.zero_le _, h⟩

theorem H.seq {a b : Stmt} {m : Mem} {M Q : Mem → Prop} {r1 r2 : ℕ}
    (h1 : H a m M r1) (h2 : ∀ m1, M m1 → H b m1 Q r2) : H (.seq a b) m Q (r1 + r2) := by
  obtain ⟨m1, t1, k1, he1, hk1, hm⟩ := h1
  obtain ⟨m2, t2, k2, he2, hk2, hq⟩ := h2 m1 hm
  exact ⟨m2, _, _, Exec.seq he1 he2, by lia, hq⟩

theorem H.block {l : List Op} {m : Mem} {Q : Mem → Prop} (h : Q (effs l m)) :
    H (RAM.block l) m Q (costs l) :=
  ⟨_, _, _, exec_block l m, le_rfl, h⟩

theorem H.ite {c : Cond} {a b : Stmt} {m : Mem} {Q : Mem → Prop} {r : ℕ}
    (ht : c.holds m → H a m Q r)
    (hf : ¬ c.holds m → H b m (fun m' => Q m' ∧ m'.N 0 < m'.N 1) r) :
    H (.ite c a b) m Q (r + c.cost) := by
  by_cases h : c.holds m
  · obtain ⟨m', t, k, he, hk, hq⟩ := ht h
    exact ⟨m', _, _, Exec.iteT h he, by lia, hq⟩
  · obtain ⟨m', t, k, he, hk, hq, hj⟩ := hf h
    exact ⟨m', _, _, Exec.iteF h he hj, by (clear * - hk; omega), hq⟩

theorem H.loop {c : Cond} {body : Stmt} {I : Mem → Prop} {μ : Mem → ℕ} {r : ℕ}
    (hjump : ∀ m, I m → m.N 0 < m.N 1)
    (hbody : ∀ m, I m → c.holds m → H body m (fun m' => I m' ∧ μ m' < μ m) r)
    (m : Mem) (hI : I m) :
    H (.loop c body) m (fun m' => I m' ∧ ¬ c.holds m') (μ m * (r + c.cost) + c.cost) := by
  induction hn : μ m using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    subst hn
    by_cases h : c.holds m
    · obtain ⟨m1, t1, k1, he1, hk1, hI1, hlt⟩ := hbody m hI h
      obtain ⟨m2, t2, k2, he2, hk2, hq⟩ := ih (μ m1) hlt m1 hI1 rfl
      refine ⟨m2, _, _, Exec.loopT h he1 (hjump _ hI1) he2, ?_, hq⟩
      have : (μ m1 + 1) * (r + c.cost) ≤ μ m * (r + c.cost) := Nat.mul_le_mul_right _ hlt
      nlinarith
    · exact ⟨m, _, _, Exec.loopF h (hjump _ hI), by omega, hI, h⟩

/-- Counting loop `for N[c] < N[bnd]`. `J k` is the invariant before iteration `k`; it must not
depend on the counter cell. The body keeps all index cells `≤ c`. -/
theorem H.for_ {c bnd K : ℕ} {body : Stmt} {J : ℕ → Mem → Prop} {r : ℕ}
    (hc : 1 < c) (hb : bnd < c) (m : Mem)
    (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) (hK : m.N bnd = K)
    (hJset : ∀ k m' v, J k m' → J k (m'.setN c v))
    (hJ : J 0 m)
    (hbody : ∀ k, k < K → ∀ m1 : Mem, J k m1 → m1.N c = k → (∀ x < c, m1.N x = m.N x) →
      H body m1 (fun m2 => J (k + 1) m2 ∧ ∀ x ≤ c, m2.N x = m1.N x) r) :
    H (forN c bnd body) m (fun m' => J K m' ∧ ∀ x < c, m'.N x = m.N x) (K * r) := by
  have hloop : ∀ d k, d + k = K → ∀ m1 : Mem, J k m1 → m1.N c = k → (∀ x < c, m1.N x = m.N x) →
      H (.loop (.nlt c bnd) (.seq body (.op (.nadd c c 1)))) m1
        (fun m' => J K m' ∧ ∀ x < c, m'.N x = m.N x) (d * r) := by
    intro d
    induction d with
    | zero =>
        intro k hk m1 hJ1 hc1 hN
        have e : k = K := by (clear * - hk; omega)
        have hf : ¬ Cond.holds (.nlt c bnd) m1 := by
          simp only [Cond.holds, hc1, hN bnd hb, hK]; (clear * - hk; omega)
        have hj : m1.N 0 < m1.N 1 := by
          rw [hN 0 (by omega), hN 1 hc, h0, h1]; exact Nat.one_pos
        exact ⟨m1, _, _, Exec.loopF hf hj, by simp [Cond.cost], e ▸ hJ1, hN⟩
    | succ d ih =>
        intro k hk m1 hJ1 hc1 hN
        have ht : Cond.holds (.nlt c bnd) m1 := by
          simp only [Cond.holds, hc1, hN bnd hb, hK]; (clear * - hk; omega)
        obtain ⟨m2, t2, k2, he2, hk2, hJ2, hN2⟩ := hbody k (by omega) m1 hJ1 hc1 hN
        set m3 := m2.setN c (k + 1) with hm3
        have e3 : (Op.nadd c c 1).eff m2 = m3 := by
          simp only [Op.eff, hm3, Mem.setN]
          rw [hN2 c le_rfl, hc1, hN2 1 (by omega), hN 1 hc, h1]
        have hb2 : Exec (.seq body (.op (.nadd c c 1))) m1 m3 (t2 + 1) (k2 + 0) :=
          Exec.seq he2 (e3 ▸ Exec.op (.nadd c c 1) m2)
        have hN3 : ∀ x < c, m3.N x = m.N x := by
          intro x hx
          simp only [hm3, Mem.setN, Function.update_of_ne (Nat.ne_of_lt hx)]
          rw [hN2 x hx.le, hN x hx]
        have hc3 : m3.N c = k + 1 := by simp [hm3, Mem.setN]
        have hj : m3.N 0 < m3.N 1 := by
          rw [hN3 0 (by omega), hN3 1 hc, h0, h1]; exact Nat.one_pos
        obtain ⟨m4, t4, k4, he4, hk4, hq⟩ :=
          ih (k + 1) (by (clear * - hk; omega)) m3 (hJset _ _ _ hJ2) hc3 hN3
        refine ⟨m4, _, _, Exec.loopT ht hb2 hj he4, ?_, hq⟩
        simp only [Cond.cost]
        rw [Nat.succ_mul]; (clear * - hk2 hk4; omega)
  set m1 := m.setN c 0 with hm1
  have e1 : (Op.nconst c 0).eff m = m1 := rfl
  have hN1 : ∀ x < c, m1.N x = m.N x := fun x hx => by
    simp [hm1, Mem.setN, Function.update_of_ne (Nat.ne_of_lt hx)]
  obtain ⟨m4, t4, k4, he4, hk4, hq⟩ :=
    hloop K 0 (by (clear * - ; omega)) m1 (hJset _ _ _ hJ) (by simp [hm1, Mem.setN]) hN1
  have h0e : Exec (.op (.nconst c 0)) m m1 1 0 := e1 ▸ Exec.op (.nconst c 0) m
  exact ⟨m4, _, _, Exec.seq h0e he4, by (clear * - hk4; omega), hq⟩

/-! ### Straight-line real code with indexed addresses -/

/-- The address `N[base] + N[i] * N[w] + N[j]`. -/
structure Ad where
  base : ℕ
  i : ℕ
  w : ℕ
  j : ℕ

def Ad.val (a : Ad) (N : ℕ → ℕ) : ℕ := N a.base + N a.i * N a.w + N a.j

def Ad.ok (a : Ad) : Prop := a.base < 100 ∧ a.i < 100 ∧ a.w < 100 ∧ a.j < 100

/-- Micro-instructions. -/
inductive RI where
  | load (reg : ℕ) (a : Ad)
  | store (a : Ad) (reg : ℕ)
  | add (d x y : ℕ)
  | sub (d x y : ℕ)
  | mul (d x y : ℕ)
  | div (d x y : ℕ)
  | const (d : ℕ) (q : ℚ)

noncomputable def RI.sem (N : ℕ → ℕ) (R : ℕ → ℝ) : RI → (ℕ → ℝ)
  | .load reg a => Function.update R reg (R (a.val N))
  | .store a reg => Function.update R (a.val N) (R reg)
  | .add d x y => Function.update R d (R x + R y)
  | .sub d x y => Function.update R d (R x - R y)
  | .mul d x y => Function.update R d (R x * R y)
  | .div d x y => Function.update R d (R x / R y)
  | .const d q => Function.update R d (q : ℝ)

def RI.cost : RI → ℕ
  | .add _ _ _ => 1
  | .sub _ _ _ => 1
  | .mul _ _ _ => 1
  | .div _ _ _ => 1
  | _ => 0

def RI.ok : RI → Prop
  | .load _ a => a.ok
  | .store a _ => a.ok
  | _ => True

/-- `N[100] := address`. -/
def addrS (a : Ad) : Stmt :=
  .seq (mulN 100 a.i a.w 101) (RAM.block [.nadd 100 100 a.base, .nadd 100 100 a.j])

def RI.stmt : RI → Stmt
  | .load reg a => .seq (addrS a) (.op (.rload reg 100))
  | .store a reg => .seq (addrS a) (.op (.rstore 100 reg))
  | .add d x y => .op (.radd d x y)
  | .sub d x y => .op (.rsub d x y)
  | .mul d x y => .op (.rmul d x y)
  | .div d x y => .op (.rdiv d x y)
  | .const d q => .op (.rconst d q)

def code : List RI → Stmt
  | [] => .skip
  | x :: l => .seq x.stmt (code l)

noncomputable def run (N : ℕ → ℕ) (l : List RI) (R : ℕ → ℝ) : ℕ → ℝ :=
  l.foldl (fun R x => x.sem N R) R

def cost (l : List RI) : ℕ := (l.map RI.cost).sum

/-- The real cell which an instruction writes. -/
def RI.dst (N : ℕ → ℕ) : RI → ℕ
  | .load reg _ => reg
  | .store a _ => a.val N
  | .add d _ _ => d
  | .sub d _ _ => d
  | .mul d _ _ => d
  | .div d _ _ => d
  | .const d _ => d

lemma run_cons (N : ℕ → ℕ) (x : RI) (l : List RI) (R : ℕ → ℝ) :
    run N (x :: l) R = run N l (x.sem N R) := rfl

lemma run_nil (N : ℕ → ℕ) (R : ℕ → ℝ) : run N [] R = R := rfl

lemma sem_frame (N : ℕ → ℕ) (x : RI) (R : ℕ → ℝ) (a : ℕ) (h : a ≠ x.dst N) :
    x.sem N R a = R a := by
  cases x <;> exact Function.update_of_ne h _ _

lemma run_frame (N : ℕ → ℕ) (l : List RI) (R : ℕ → ℝ) (a : ℕ) (h : ∀ x ∈ l, a ≠ x.dst N) :
    run N l R a = R a := by
  unfold run
  induction l generalizing R with
  | nil => rfl
  | cons x l ih =>
      rw [List.foldl_cons, ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy)),
        sem_frame N x R a (h x (by simp))]

lemma H_addr (a : Ad) (ha : a.ok) (m : Mem) (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) :
    H (addrS a) m (fun m' => m'.R = m.R ∧ m'.N 100 = a.val m.N ∧ ∀ x < 100, m'.N x = m.N x) 0 := by
  obtain ⟨hb, hi, hw, hj⟩ := ha
  obtain ⟨m1, t, k, he, _, hk, h⟩ := Hoare.mulN (d := 100) (a := a.i) (b := a.w) (c := 101) m
    h0 h1 ⟨by decide, by decide, by lia, by lia, by decide⟩ ⟨by decide, by decide, by lia, by lia⟩
  have h2 : H (RAM.block [.nadd 100 100 a.base, .nadd 100 100 a.j]) m1
      (fun m' => m'.R = m.R ∧ m'.N 100 = a.val m.N ∧ ∀ x < 100, m'.N x = m.N x) 0 := by
    apply H.block
    subst h
    have e1 : a.base ≠ 100 := by (clear * - hb; omega)
    have e2 : a.base ≠ 101 := by (clear * - hb; omega)
    have e3 : a.j ≠ 100 := by (clear * - hj; omega)
    have e4 : a.j ≠ 101 := by (clear * - hj; omega)
    refine ⟨rfl, ?_, fun x hx => ?_⟩
    · simp [effs, Op.eff, Mem.setN, Function.update_apply, e1, e2, e3, e4, Ad.val]
      (clear * - ; omega)
    · have f1 : x ≠ 100 := by (clear * - hx; omega)
      have f2 : x ≠ 101 := by (clear * - hx; omega)
      simp [effs, Op.eff, Mem.setN, Function.update_apply, f1, f2]
  have h3 : H (mulN 100 a.i a.w 101) m (fun m' => m' = m1) 0 :=
    ⟨m1, t, k, he, hk, rfl⟩
  exact H.seq h3 (fun m' e => e ▸ h2)

lemma H_ri (x : RI) (hx : x.ok) (m : Mem) (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) :
    H x.stmt m (fun m' => m'.R = x.sem m.N m.R ∧ ∀ y < 100, m'.N y = m.N y) x.cost := by
  have simple : ∀ o : Op, (o.eff m).R = x.sem m.N m.R → (o.eff m).N = m.N → o.cost = x.cost →
      H (.op o) m (fun m' => m'.R = x.sem m.N m.R ∧ ∀ y < 100, m'.N y = m.N y) x.cost := by
    intro o hR hN hc
    exact ⟨_, _, _, Exec.op o m, hc.le, hR, fun y _ => by rw [hN]⟩
  cases x with
  | load reg a =>
      have h := H_addr a hx m h0 h1
      refine H.seq (r2 := 0) h (fun m1 ⟨hR, hA, hN⟩ => ?_)
      refine ⟨_, _, _, Exec.op _ m1, le_rfl, ?_, fun y hy => hN y hy⟩
      simp only [Op.eff, RI.sem, hR, hA]
  | store a reg =>
      have h := H_addr a hx m h0 h1
      refine H.seq (r2 := 0) h (fun m1 ⟨hR, hA, hN⟩ => ?_)
      refine ⟨_, _, _, Exec.op _ m1, le_rfl, ?_, fun y hy => hN y hy⟩
      simp only [Op.eff, RI.sem, hR, hA]
  | add d x y => exact simple (.radd d x y) rfl rfl rfl
  | sub d x y => exact simple (.rsub d x y) rfl rfl rfl
  | mul d x y => exact simple (.rmul d x y) rfl rfl rfl
  | div d x y => exact simple (.rdiv d x y) rfl rfl rfl
  | const d q => exact simple (.rconst d q) rfl rfl rfl

lemma Ad_val_congr (a : Ad) (ha : a.ok) (N N' : ℕ → ℕ) (h : ∀ y < 100, N' y = N y) :
    a.val N' = a.val N := by
  unfold Ad.val
  rw [h _ ha.1, h _ ha.2.1, h _ ha.2.2.1, h _ ha.2.2.2]

lemma sem_congr (x : RI) (hx : x.ok) (N N' : ℕ → ℕ) (h : ∀ y < 100, N' y = N y) (R : ℕ → ℝ) :
    x.sem N' R = x.sem N R := by
  cases x <;> simp only [RI.sem]
  all_goals rw [Ad_val_congr _ hx N N' h]

theorem H_code (l : List RI) (hl : ∀ x ∈ l, x.ok) (m : Mem) (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) :
    H (code l) m (fun m' => m'.R = run m.N l m.R ∧ ∀ y < 100, m'.N y = m.N y) (cost l) := by
  induction l generalizing m with
  | nil => exact H.skip ⟨rfl, fun _ _ => rfl⟩
  | cons x l ih =>
      have hx := hl x (by simp)
      have hl' : ∀ y ∈ l, y.ok := fun y hy => hl y (by simp [hy])
      have e : cost (x :: l) = x.cost + cost l := by simp [cost]
      rw [e]
      refine H.seq (H_ri x hx m h0 h1) (fun m1 ⟨hR, hN⟩ => ?_)
      refine (ih hl' m1 (by rw [hN 0 (by decide), h0]) (by rw [hN 1 (by decide), h1])).mono
        (fun m2 ⟨hR2, hN2⟩ => ⟨?_, fun y hy => by rw [hN2 y hy, hN y hy]⟩) le_rfl
      rw [hR2, hR]
      unfold run
      rw [List.foldl_cons]
      have : ∀ (l : List RI), (∀ y ∈ l, y.ok) → ∀ R,
          l.foldl (fun R x => x.sem m1.N R) R = l.foldl (fun R x => x.sem m.N R) R := by
        intro l
        induction l with
        | nil => intro _ R; rfl
        | cons z l ih2 =>
            intro h R
            rw [List.foldl_cons, List.foldl_cons, sem_congr z (h z (by simp)) m.N m1.N hN]
            exact ih2 (fun y hy => h y (by simp [hy])) _
      exact this l hl' _

end VecBalPoly.Dev.D1P
end

section
set_option autoImplicit false
set_option linter.all false

/-!
Relocation of an arbitrary admissible real RAM program into a virtual memory: virtual real cell `i`
is host real cell `4 * i + br`, virtual index cell `i` is host index cell `3 * i + cr`.
-/

namespace VecBalPoly.Dev.Reloc

open VecBalPoly VecBalPoly.Dev.RAM MatMulTimeLP

/-! ### Position-dependent code fragments -/

structure Frag where
  size : ℕ
  code : ℕ → Program
  len : ∀ off, (code off).length = size
  adm : ∀ off, Admissible (code off)

/-- From `m`, the fragment runs to its end in a memory satisfying `Q` with at most `r` real ops. -/
def FH (F : Frag) (m : Mem) (Q : Mem → Prop) (r : ℕ) : Prop :=
  ∀ (P : Program) (off : ℕ), CodeAt P off (F.code off) →
    ∃ (m' : Mem) (t k : ℕ), Run P ⟨off, m.R, m.N⟩ t k ⟨off + F.size, m'.R, m'.N⟩ ∧ k ≤ r ∧ Q m'

theorem FH.mono {F : Frag} {m : Mem} {Q Q' : Mem → Prop} {r r' : ℕ} (h : FH F m Q r)
    (hQ : ∀ m', Q m' → Q' m') (hr : r ≤ r') : FH F m Q' r' := by
  intro P off hc
  obtain ⟨m', t, k, h1, h2, h3⟩ := h P off hc
  exact ⟨m', t, k, h1, h2.trans hr, hQ _ h3⟩

noncomputable def Frag.seq (a b : Frag) : Frag where
  size := a.size + b.size
  code := fun off => a.code off ++ b.code (off + a.size)
  len := fun off => by rw [List.length_append, a.len, b.len]
  adm := fun off i hi => by
    rcases List.mem_append.1 hi with h | h
    exacts [a.adm _ i h, b.adm _ i h]

theorem FH.seq {a b : Frag} {m : Mem} {M Q : Mem → Prop} {r1 r2 : ℕ}
    (h1 : FH a m M r1) (h2 : ∀ m1, M m1 → FH b m1 Q r2) : FH (a.seq b) m Q (r1 + r2) := by
  intro P off hc
  have hc' : CodeAt P off (a.code off ++ b.code (off + a.size)) := hc
  obtain ⟨m1, t1, k1, e1, le1, q1⟩ := h1 P off hc'.left
  have hr := hc'.right
  rw [a.len] at hr
  obtain ⟨m2, t2, k2, e2, le2, q2⟩ := h2 m1 q1 P _ hr
  refine ⟨m2, t1 + t2, k1 + k2, ?_, Nat.add_le_add le1 le2, q2⟩
  have := e1.trans e2
  have e : off + a.size + b.size = off + (a.seq b).size := by
    simp only [Frag.seq]; omega
  rwa [e] at this

noncomputable def Frag.ofStmt (S : Stmt) : Frag where
  size := S.size
  code := fun off => compile S off
  len := fun off => compile_length S off
  adm := fun off => compile_admissible S off

theorem FH.ofExec {S : Stmt} {m m' : Mem} {t k r : ℕ} {Q : Mem → Prop}
    (h : Exec S m m' t k) (hk : k ≤ r) (hq : Q m') : FH (Frag.ofStmt S) m Q r :=
  fun P off hc => ⟨m', t, k, exec_run h off hc, hk, hq⟩

/-- `if N[a] < N[b] then F`. -/
noncomputable def Frag.guard (a b : ℕ) (F : Frag) : Frag where
  size := F.size + 2
  code := fun off => [Instr.nblt a b (off + 2)] ++ ([Instr.nblt 0 1 (off + 2 + F.size)] ++
    F.code (off + 2))
  len := fun off => by simp [F.len]
  adm := fun off i hi => by
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with h | h | h
    · subst h; simp [InstrAdmissible]
    · subst h; simp [InstrAdmissible]
    · exact F.adm _ i h

theorem FH.guard {a b : ℕ} {F : Frag} {m : Mem} {Q : Mem → Prop} {r : ℕ}
    (ht : m.N a < m.N b → FH F m Q r)
    (hf : ¬ m.N a < m.N b → Q m ∧ m.N 0 < m.N 1) : FH (Frag.guard a b F) m Q r := by
  intro P off hc
  have hc' : CodeAt P off ([Instr.nblt a b (off + 2)] ++
      ([Instr.nblt 0 1 (off + 2 + F.size)] ++ F.code (off + 2))) := hc
  have e : off + 2 + F.size = off + (Frag.guard a b F).size := by
    simp only [Frag.guard]; omega
  by_cases h : m.N a < m.N b
  · have s1 := run_cond_true (Cond.nlt a b) m hc'.head h
    have hb : CodeAt P (off + 2) (F.code (off + 2)) := hc'.tail.tail
    obtain ⟨m', t, k, e1, le1, q⟩ := ht h P _ hb
    refine ⟨m', 1 + t, (Cond.nlt a b).cost + k, s1.trans (e ▸ e1), ?_, q⟩
    simp only [Cond.cost]; omega
  · obtain ⟨hq, h01⟩ := hf h
    have s1 := run_cond_false (Cond.nlt a b) m hc'.head h
    have s2 := run_jump m hc'.tail.head h01
    refine ⟨m, 1 + 1, (Cond.nlt a b).cost + 0, e ▸ s1.trans s2, ?_, hq⟩
    simp [Cond.cost]

noncomputable def Frag.prog (F : Frag) : Program := F.code 0 ++ [Instr.halt]

theorem Frag.prog_admissible (F : Frag) : Admissible F.prog := by
  intro i hi
  rcases List.mem_append.1 hi with h | h
  · exact F.adm 0 i h
  · rw [List.mem_singleton] at h; subst h; simp [InstrAdmissible]

theorem FH.run_prog {F : Frag} {input : List ℝ} {Q : Mem → Prop} {r : ℕ}
    (h : FH F ⟨fun i => input.getD i 0, fun _ => 0⟩ Q r) (ω : Tape) :
    ∃ (t : ℕ) (m' : Mem), HaltsAt F.prog input ω t ∧ realOps F.prog input ω t ≤ r ∧
      (stateAt F.prog input ω t).R = m'.R ∧ Q m' := by
  have hc : CodeAt F.prog 0 (F.code 0) := ⟨[], [Instr.halt], by simp [Frag.prog], rfl⟩
  obtain ⟨m', t, k, hr, hk, hq⟩ := h _ _ hc
  have hr' : Run F.prog (MatMulTimeLP.initState input) t k ⟨0 + F.size, m'.R, m'.N⟩ := hr
  obtain ⟨e1, e2, e3⟩ := run_stateAt hr' ω
  refine ⟨t, m', ⟨?_, e2⟩, e3 ▸ hk, by rw [e1], hq⟩
  rw [e1]
  right
  simp [Frag.prog, F.len]

/-! ### Runs of a halting admissible program -/

theorem step_indep {P : Program} (hP : Admissible P) (s : State) (ω ω' : Tape) (t t' : ℕ) :
    step P ω t s = step P ω' t' s := by
  unfold step
  rcases h : P[s.pc]? with _ | ins
  · rfl
  · have := hP ins (List.mem_of_getElem? h)
    cases ins <;> simp_all [InstrAdmissible]

theorem run_of_halts {P : Program} (hP : Admissible P) {input : List ℝ} {ω : Tape} {t : ℕ}
    (h : HaltsAt P input ω t) :
    Run P (MatMulTimeLP.initState input) t (realOps P input ω t) (stateAt P input ω t) := by
  classical
  have key : ∀ k ≤ t, Run P (MatMulTimeLP.initState input) k (realOps P input ω k)
      (stateAt P input ω k) := by
    intro k
    induction k with
    | zero =>
        intro _
        have : realOps P input ω 0 = 0 := by simp [realOps]
        rw [this]
        exact Run.refl _
    | succ k ih =>
        intro hk
        have hr := ih (by omega)
        have hnh : ¬ IsHalted P (stateAt P input ω k) := h.2 k (by omega)
        have e : realOps P input ω (k + 1) = realOps P input ω k
            + (if IsRealOp P[(stateAt P input ω k).pc]? then 1 else 0) := by
          unfold realOps
          rw [Finset.range_add_one, Finset.filter_insert]
          split_ifs with h1
          · rw [Finset.card_insert_of_notMem (by simp)]
          · rfl
        rw [e]
        refine Run.snoc hr hnh (fun ω' t0 => ?_) (fun _ => ?_)
        · exact step_indep hP _ _ _ _ _
        · congr
  exact key t le_rfl

/-! ### Straight-line runs -/

theorem run_ops {P : Program} (l : List Op) : ∀ (off : ℕ) (m : Mem),
    CodeAt P off (l.map Op.toInstr) →
    Run P ⟨off, m.R, m.N⟩ l.length (costs l) ⟨off + l.length, (effs l m).R, (effs l m).N⟩ := by
  induction l with
  | nil => intro off m _; exact Run.refl _
  | cons o l ih =>
      intro off m hc
      have hc' : CodeAt P off ([o.toInstr] ++ l.map Op.toInstr) := hc
      have h1 := run_op o m hc'.head
      have h2 := ih (off + 1) (o.eff m) hc'.tail
      have h3 := h1.trans h2
      have e1 : 1 + l.length = (o :: l).length := by simp [add_comm]
      have e2 : o.cost + costs l = costs (o :: l) := by simp [costs]
      have e3 : off + 1 + l.length = off + (o :: l).length := by simp; omega
      rw [e1, e2, e3] at h3
      exact h3

/-! ### The translation -/

def pad (l : List Op) : List Op := l ++ List.replicate (5 - l.length) (.nconst 901 0)

noncomputable def rq (c : ℝ) : ℚ :=
  open Classical in if h : ∃ q : ℚ, c = (q : ℝ) then h.choose else 0

lemma rq_spec (c : ℝ) (h : ∃ q : ℚ, c = (q : ℝ)) : (rq c : ℝ) = c := by
  unfold rq; rw [dif_pos h]; exact h.choose_spec.symm

/-- The straight-line translation (empty for jumps, halt and inadmissible instructions). -/
noncomputable def trOps (br cr : ℕ) : Instr → List Op
  | .rconst i c => [.rconst (4 * i + br) (rq c)]
  | .radd i j k => [.radd (4 * i + br) (4 * j + br) (4 * k + br)]
  | .rsub i j k => [.rsub (4 * i + br) (4 * j + br) (4 * k + br)]
  | .rmul i j k => [.rmul (4 * i + br) (4 * j + br) (4 * k + br)]
  | .rdiv i j k => [.rdiv (4 * i + br) (4 * j + br) (4 * k + br)]
  | .rload i j => [.nadd 900 (3 * j + cr) (3 * j + cr), .nadd 900 900 900, .nconst 901 br,
      .nadd 900 900 901, .rload (4 * i + br) 900]
  | .rstore i j => [.nadd 900 (3 * i + cr) (3 * i + cr), .nadd 900 900 900, .nconst 901 br,
      .nadd 900 900 901, .rstore 900 (4 * j + br)]
  | .nconst i v => [.nconst (3 * i + cr) v]
  | .nadd i j k => [.nadd (3 * i + cr) (3 * j + cr) (3 * k + cr)]
  | .nsub i j k => [.nsub (3 * i + cr) (3 * j + cr) (3 * k + cr)]
  | .nload i j => [.nadd 900 (3 * j + cr) (3 * j + cr), .nadd 900 900 (3 * j + cr),
      .nconst 901 cr, .nadd 900 900 901, .nload (3 * i + cr) 900]
  | .nstore i j => [.nadd 900 (3 * i + cr) (3 * i + cr), .nadd 900 900 (3 * i + cr),
      .nconst 901 cr, .nadd 900 900 901, .nstore 900 (3 * j + cr)]
  | _ => []

/-- The block of host code of one instruction; `T` maps virtual jump targets, `E` is the exit. -/
noncomputable def blk (br cr : ℕ) (T : ℕ → ℕ) (E : ℕ) : Instr → List Instr
  | .rblt i j l => [.rblt (4 * i + br) (4 * j + br) (T l)] ++
      (List.replicate 4 (Op.nconst 901 0)).map Op.toInstr
  | .nblt i j l => [.nblt (3 * i + cr) (3 * j + cr) (T l)] ++
      (List.replicate 4 (Op.nconst 901 0)).map Op.toInstr
  | .halt => [.nblt 0 1 E] ++ (List.replicate 4 (Op.nconst 901 0)).map Op.toInstr
  | ins => (pad (trOps br cr ins)).map Op.toInstr

lemma blk_length (br cr : ℕ) (T : ℕ → ℕ) (E : ℕ) (ins : Instr) :
    (blk br cr T E ins).length = 5 := by
  cases ins <;> simp [blk, pad, trOps]

lemma blk_adm (br cr : ℕ) (T : ℕ → ℕ) (E : ℕ) (ins : Instr) :
    Admissible (blk br cr T E ins) := by
  have ho : ∀ l : List Op, ∀ i ∈ l.map Op.toInstr, InstrAdmissible i := by
    intro l i hi
    obtain ⟨o, _, rfl⟩ := List.mem_map.1 hi
    exact op_admissible o
  intro i hi
  cases ins <;> simp only [blk] at hi
  case rblt a b l =>
    rcases List.mem_append.1 hi with h | h
    · rw [List.mem_singleton] at h; subst h; simp [InstrAdmissible]
    · exact ho _ _ h
  case nblt a b l =>
    rcases List.mem_append.1 hi with h | h
    · rw [List.mem_singleton] at h; subst h; simp [InstrAdmissible]
    · exact ho _ _ h
  case halt =>
    rcases List.mem_append.1 hi with h | h
    · rw [List.mem_singleton] at h; subst h; simp [InstrAdmissible]
    · exact ho _ _ h
  all_goals exact ho _ _ hi

def tgt (off len l : ℕ) : ℕ := off + 5 * min l len

noncomputable def rcode (br cr : ℕ) (P : Program) (off : ℕ) : Program :=
  P.flatMap (blk br cr (tgt off P.length) (off + 5 * P.length))

lemma flatMap_len5 (f : Instr → List Instr) (hf : ∀ i, (f i).length = 5) (l : List Instr) :
    (l.flatMap f).length = 5 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, hf, ih]; omega

noncomputable def reloc (br cr : ℕ) (P : Program) : Frag where
  size := 5 * P.length
  code := rcode br cr P
  len := fun off => flatMap_len5 _ (fun i => blk_length _ _ _ _ i) P
  adm := fun off i hi => by
    obtain ⟨a, _, h⟩ := List.mem_flatMap.1 hi
    exact blk_adm _ _ _ _ a i h

lemma codeAt_blk (br cr : ℕ) (P : Program) (P' : Program) (off : ℕ)
    (hc : CodeAt P' off (rcode br cr P off)) (j : ℕ) (ins : Instr) (hj : P[j]? = some ins) :
    CodeAt P' (off + 5 * j) (blk br cr (tgt off P.length) (off + 5 * P.length) ins) := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hj
  set f := blk br cr (tgt off P.length) (off + 5 * P.length) with hf
  have hsplit : P = P.take j ++ (ins :: P.drop (j + 1)) := by
    rw [← he, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have h1 : rcode br cr P off = (P.take j).flatMap f ++ (f ins ++ (P.drop (j + 1)).flatMap f) := by
    unfold rcode
    rw [← hf]
    conv_lhs => rw [hsplit]
    rw [← hsplit, ← List.flatMap_cons, ← List.flatMap_append, ← hsplit]
  rw [h1] at hc
  have h2 := hc.right.left
  have hl : ((P.take j).flatMap f).length = 5 * j := by
    rw [flatMap_len5 f (fun i => blk_length _ _ _ _ i), List.length_take,
      Nat.min_eq_left hlt.le]
  rwa [hl] at h2

/-! ### The simulation -/

structure Sim (br cr : ℕ) (h : Mem) (R : ℕ → ℝ) (N : ℕ → ℕ) : Prop where
  R : ∀ i, h.R (4 * i + br) = R i
  N : ∀ i, h.N (3 * i + cr) = N i

/-- Host cells outside the virtual region and the scratch cells are unchanged. -/
structure Fr (br cr : ℕ) (h h' : Mem) : Prop where
  R : ∀ a, a % 4 ≠ br → h'.R a = h.R a
  N : ∀ a, a ≠ 900 → a ≠ 901 → (∀ i, a ≠ 3 * i + cr) → h'.N a = h.N a

lemma Fr.refl (br cr : ℕ) (h : Mem) : Fr br cr h h := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

lemma Fr.trans {br cr : ℕ} {a b c : Mem} (h1 : Fr br cr a b) (h2 : Fr br cr b c) :
    Fr br cr a c :=
  ⟨fun x hx => by rw [h2.R x hx, h1.R x hx],
    fun x a b c => by rw [h2.N x a b c, h1.N x a b c]⟩

section
variable {br cr : ℕ}

lemma upd_R (hbr : br < 4) {h : Mem} {R : ℕ → ℝ} (hR : ∀ i, h.R (4 * i + br) = R i)
    (i : ℕ) (v : ℝ) : (∀ j, Function.update h.R (4 * i + br) v (4 * j + br)
      = Function.update R i v j) ∧
    (∀ a, a % 4 ≠ br → Function.update h.R (4 * i + br) v a = h.R a) := by
  refine ⟨fun j => ?_, fun a ha => ?_⟩
  · rcases eq_or_ne j i with e | e
    · subst e; simp
    · rw [Function.update_of_ne e, Function.update_of_ne (by omega), hR]
  · rw [Function.update_of_ne]
    omega

lemma upd_N {h : ℕ → ℕ} {N : ℕ → ℕ} (hN : ∀ i, h (3 * i + cr) = N i)
    (i : ℕ) (v : ℕ) : (∀ j, Function.update h (3 * i + cr) v (3 * j + cr)
      = Function.update N i v j) ∧
    (∀ a, (∀ k, a ≠ 3 * k + cr) → Function.update h (3 * i + cr) v a = h a) := by
  refine ⟨fun j => ?_, fun a ha => ?_⟩
  · rcases eq_or_ne j i with e | e
    · subst e; simp
    · rw [Function.update_of_ne e, Function.update_of_ne (by omega), hN]
  · rw [Function.update_of_ne (ha i)]

end

/-- The effect of a straight-line block on the host simulates one virtual step. -/
lemma sim_ops {br cr : ℕ} (hbr : br < 4) (hcr : 1000 ≤ cr) (P : Program) (ω : Tape) (t0 : ℕ)
    (v : State) (ins : Instr) (hi : P[v.pc]? = some ins) (ha : InstrAdmissible ins)
    (h1 : ins ≠ Instr.halt) (h2 : ∀ i j l, ins ≠ Instr.rblt i j l)
    (h3 : ∀ i j l, ins ≠ Instr.nblt i j l)
    (h : Mem) (hs : Sim br cr h v.R v.N) :
    (step P ω t0 v).pc = v.pc + 1 ∧
    Sim br cr (effs (pad (trOps br cr ins)) h) (step P ω t0 v).R (step P ω t0 v).N ∧
    Fr br cr h (effs (pad (trOps br cr ins)) h) ∧
    (∀ (_ : DecidablePred (fun o => IsRealOp o)),
      costs (pad (trOps br cr ins)) = if IsRealOp (some ins) then 1 else 0) := by
  obtain ⟨hR, hN⟩ := hs
  have e900 : ∀ k, 3 * k + cr ≠ 900 := fun k => by omega
  have e901 : ∀ k, 3 * k + cr ≠ 901 := fun k => by omega
  have padN : ∀ (n : ℕ) (m : Mem), (effs (List.replicate n (Op.nconst 901 0)) m).R = m.R ∧
      ∀ a, a ≠ 901 → (effs (List.replicate n (Op.nconst 901 0)) m).N a = m.N a := by
    intro n
    induction n with
    | zero => intro m; exact ⟨rfl, fun _ _ => rfl⟩
    | succ n ih =>
        intro m
        have e : effs (List.replicate (n + 1) (Op.nconst 901 0)) m
            = effs (List.replicate n (Op.nconst 901 0)) ((Op.nconst 901 0).eff m) := rfl
        obtain ⟨a, b⟩ := ih ((Op.nconst 901 0).eff m)
        rw [e]
        refine ⟨by rw [a]; rfl, fun x hx => ?_⟩
        rw [b x hx]
        exact Function.update_of_ne hx _ _
  have effs_app : ∀ (a b : List Op) (m : Mem), effs (a ++ b) m = effs b (effs a m) := by
    intro a b m; simp [effs, List.foldl_append]
  -- it suffices to treat the unpadded translation
  have reduce : ∀ (m1 : Mem) (R' : ℕ → ℝ) (N' : ℕ → ℕ),
      effs (trOps br cr ins) h = m1 → (∀ i, m1.R (4 * i + br) = R' i) →
      (∀ i, m1.N (3 * i + cr) = N' i) → (∀ a, a % 4 ≠ br → m1.R a = h.R a) →
      (∀ a, a ≠ 900 → a ≠ 901 → (∀ i, a ≠ 3 * i + cr) → m1.N a = h.N a) →
      Sim br cr (effs (pad (trOps br cr ins)) h) R' N' ∧
        Fr br cr h (effs (pad (trOps br cr ins)) h) := by
    intro m1 R' N' e a b c d
    unfold pad
    rw [effs_app, e]
    obtain ⟨pR, pN⟩ := padN (5 - (trOps br cr ins).length) m1
    refine ⟨⟨fun i => by rw [pR]; exact a i, fun i => by rw [pN _ (e901 i)]; exact b i⟩,
      ⟨fun x hx => by rw [pR]; exact c x hx, fun x x0 x1 x2 => by rw [pN x x1]; exact d x x0 x1 x2⟩⟩
  have costpad : costs (pad (trOps br cr ins)) = costs (trOps br cr ins) := by
    simp [pad, costs, Op.cost]
  rw [costpad]
  have realcase : ∀ (i : ℕ) (x : ℝ) (y : ℝ), x = y →
      step P ω t0 v = ⟨v.pc + 1, Function.update v.R i y, v.N⟩ →
      effs (trOps br cr ins) h = ⟨Function.update h.R (4 * i + br) x, h.N⟩ →
      (step P ω t0 v).pc = v.pc + 1 ∧
      Sim br cr (effs (pad (trOps br cr ins)) h) (step P ω t0 v).R (step P ω t0 v).N ∧
      Fr br cr h (effs (pad (trOps br cr ins)) h) := by
    intro i x y hxy hst he
    subst hxy
    rw [hst]
    obtain ⟨u1, u2⟩ := upd_R hbr hR i x
    exact ⟨rfl, reduce _ _ _ he u1 hN u2 (fun _ _ _ _ => rfl)⟩
  have idxcase : ∀ (i x : ℕ) (N0 : ℕ → ℕ),
      step P ω t0 v = ⟨v.pc + 1, v.R, Function.update v.N i x⟩ →
      effs (trOps br cr ins) h = ⟨h.R, Function.update N0 (3 * i + cr) x⟩ →
      (∀ j, N0 (3 * j + cr) = v.N j) →
      (∀ a, a ≠ 900 → a ≠ 901 → N0 a = h.N a) →
      (step P ω t0 v).pc = v.pc + 1 ∧
      Sim br cr (effs (pad (trOps br cr ins)) h) (step P ω t0 v).R (step P ω t0 v).N ∧
      Fr br cr h (effs (pad (trOps br cr ins)) h) := by
    intro i x N0 hst he hN0 hfr
    rw [hst]
    obtain ⟨u1, u2⟩ := upd_N (cr := cr) hN0 i x
    refine ⟨rfl, reduce _ _ _ he hR u1 (fun _ _ => rfl) (fun a a0 a1 a2 => ?_)⟩
    change Function.update N0 (3 * i + cr) x a = h.N a
    rw [u2 a a2, hfr a a0 a1]
  have assoc : ∀ {A B C D : Prop}, (A ∧ B ∧ C) → D → A ∧ B ∧ C ∧ D :=
    fun h d => ⟨h.1, h.2.1, h.2.2, d⟩
  cases ins with
  | halt => exact absurd rfl h1
  | rblt i j l => exact absurd rfl (h2 i j l)
  | nblt i j l => exact absurd rfl (h3 i j l)
  | rsqrt i j => exact absurd ha (by simp [InstrAdmissible])
  | gauss i => exact absurd ha (by simp [InstrAdmissible])
  | unif i => exact absurd ha (by simp [InstrAdmissible])
  | rconst i c =>
      refine assoc (realcase i (rq c : ℝ) c (rq_spec c ha) (by simp [step, hi]) rfl)
        (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
  | radd i j k =>
      refine assoc (realcase i (h.R (4 * j + br) + h.R (4 * k + br)) _ (by rw [hR, hR])
        (by simp [step, hi]) rfl) (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
  | rsub i j k =>
      refine assoc (realcase i (h.R (4 * j + br) - h.R (4 * k + br)) _ (by rw [hR, hR])
        (by simp [step, hi]) rfl) (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
  | rmul i j k =>
      refine assoc (realcase i (h.R (4 * j + br) * h.R (4 * k + br)) _ (by rw [hR, hR])
        (by simp [step, hi]) rfl) (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
  | rdiv i j k =>
      refine assoc (realcase i (h.R (4 * j + br) / h.R (4 * k + br)) _ (by rw [hR, hR])
        (by simp [step, hi]) rfl) (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
  | nconst i x =>
      refine assoc (idxcase i x h.N (by simp [step, hi]) rfl hN (fun _ _ _ => rfl))
        (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
  | nadd i j k =>
      refine assoc (idxcase i (v.N j + v.N k) h.N (by simp [step, hi]) ?_ hN (fun _ _ _ => rfl))
        (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
      simp [trOps, effs, Op.eff, hN]
  | nsub i j k =>
      refine assoc (idxcase i (v.N j - v.N k) h.N (by simp [step, hi]) ?_ hN (fun _ _ _ => rfl))
        (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
      simp [trOps, effs, Op.eff, hN]
  | rload i j =>
      refine assoc ?_ (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
      set a := v.N j with haa
      set N1 := Function.update (Function.update h.N 900 (4 * a + br)) 901 br with hN1
      have he : effs (trOps br cr (.rload i j)) h
          = ⟨Function.update h.R (4 * i + br) (h.R (4 * a + br)), N1⟩ := by
        have e1 : a + a + (a + a) + br = 4 * a + br := by omega
        simp only [trOps, effs, List.foldl_cons, List.foldl_nil, Op.eff, Mem.mk.injEq, hN1]
        have f1 : Function.update (Function.update (Function.update (Function.update h.N 900
              (h.N (3 * j + cr) + h.N (3 * j + cr))) 900
              (Function.update h.N 900 (h.N (3 * j + cr) + h.N (3 * j + cr)) 900
                + Function.update h.N 900 (h.N (3 * j + cr) + h.N (3 * j + cr)) 900)) 901 br) 900
              (a + a + (a + a) + br)
            = Function.update (Function.update h.N 900 (4 * a + br)) 901 br := by
          funext x
          simp only [Function.update_apply]
          split_ifs <;> omega
        have f2 : (Function.update (Function.update (Function.update h.N 900
              (h.N (3 * j + cr) + h.N (3 * j + cr))) 900
              (Function.update h.N 900 (h.N (3 * j + cr) + h.N (3 * j + cr)) 900
                + Function.update h.N 900 (h.N (3 * j + cr) + h.N (3 * j + cr)) 900)) 901 br) 900
            = a + a + (a + a) := by
          simp [Function.update_apply, hN j, ← haa]
        have f3 : (Function.update (Function.update (Function.update h.N 900
              (h.N (3 * j + cr) + h.N (3 * j + cr))) 900
              (Function.update h.N 900 (h.N (3 * j + cr) + h.N (3 * j + cr)) 900
                + Function.update h.N 900 (h.N (3 * j + cr) + h.N (3 * j + cr)) 900)) 901 br) 901
            = br := by simp
        rw [f2, f3, f1]
        have f4 : Function.update (Function.update h.N 900 (4 * a + br)) 901 br 900
            = 4 * a + br := by simp [Function.update_apply]
        rw [f4]
        exact ⟨rfl, rfl⟩
      have hst : step P ω t0 v = ⟨v.pc + 1, Function.update v.R i (v.R a), v.N⟩ := by
        simp [step, hi, ← haa]
      rw [hst]
      obtain ⟨u1, u2⟩ := upd_R hbr hR i (h.R (4 * a + br))
      refine ⟨rfl, reduce _ _ _ he (fun x => (u1 x).trans (by rw [hR])) (fun x => ?_) u2
        (fun x x0 x1 _ => ?_)⟩
      · change N1 (3 * x + cr) = v.N x
        rw [hN1, Function.update_of_ne (e901 x), Function.update_of_ne (e900 x), hN]
      · change N1 x = h.N x
        rw [hN1, Function.update_of_ne x1, Function.update_of_ne x0]
  | rstore i j =>
      refine assoc ?_ (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
      set a := v.N i with haa
      set N1 := Function.update (Function.update h.N 900 (4 * a + br)) 901 br with hN1
      have he : effs (trOps br cr (.rstore i j)) h
          = ⟨Function.update h.R (4 * a + br) (h.R (4 * j + br)), N1⟩ := by
        simp only [trOps, effs, List.foldl_cons, List.foldl_nil, Op.eff, Mem.mk.injEq, hN1]
        have f2 : (Function.update (Function.update (Function.update h.N 900
              (h.N (3 * i + cr) + h.N (3 * i + cr))) 900
              (Function.update h.N 900 (h.N (3 * i + cr) + h.N (3 * i + cr)) 900
                + Function.update h.N 900 (h.N (3 * i + cr) + h.N (3 * i + cr)) 900)) 901 br) 900
            = a + a + (a + a) := by
          simp [Function.update_apply, hN i, ← haa]
        have f3 : (Function.update (Function.update (Function.update h.N 900
              (h.N (3 * i + cr) + h.N (3 * i + cr))) 900
              (Function.update h.N 900 (h.N (3 * i + cr) + h.N (3 * i + cr)) 900
                + Function.update h.N 900 (h.N (3 * i + cr) + h.N (3 * i + cr)) 900)) 901 br) 901
            = br := by simp
        have f1 : Function.update (Function.update (Function.update (Function.update h.N 900
              (h.N (3 * i + cr) + h.N (3 * i + cr))) 900
              (Function.update h.N 900 (h.N (3 * i + cr) + h.N (3 * i + cr)) 900
                + Function.update h.N 900 (h.N (3 * i + cr) + h.N (3 * i + cr)) 900)) 901 br) 900
              (a + a + (a + a) + br)
            = Function.update (Function.update h.N 900 (4 * a + br)) 901 br := by
          funext x
          simp only [Function.update_apply, hN i, ← haa]
          split_ifs <;> omega
        rw [f2, f3, f1]
        have f4 : Function.update (Function.update h.N 900 (4 * a + br)) 901 br 900
            = 4 * a + br := by simp [Function.update_apply]
        rw [f4]
        exact ⟨rfl, rfl⟩
      have hst : step P ω t0 v = ⟨v.pc + 1, Function.update v.R a (v.R j), v.N⟩ := by
        simp [step, hi, ← haa]
      rw [hst]
      obtain ⟨u1, u2⟩ := upd_R hbr hR a (h.R (4 * j + br))
      refine ⟨rfl, reduce _ _ _ he (fun x => (u1 x).trans (by rw [hR])) (fun x => ?_) u2
        (fun x x0 x1 _ => ?_)⟩
      · change N1 (3 * x + cr) = v.N x
        rw [hN1, Function.update_of_ne (e901 x), Function.update_of_ne (e900 x), hN]
      · change N1 x = h.N x
        rw [hN1, Function.update_of_ne x1, Function.update_of_ne x0]
  | nload i j =>
      refine assoc ?_ (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
      set a := v.N j with haa
      set N0 := Function.update (Function.update h.N 900 (3 * a + cr)) 901 cr with hN0
      have hN0v : ∀ x, N0 (3 * x + cr) = v.N x := fun x => by
        rw [hN0, Function.update_of_ne (e901 x), Function.update_of_ne (e900 x), hN]
      have hN0f : ∀ x, x ≠ 900 → x ≠ 901 → N0 x = h.N x := fun x x0 x1 => by
        rw [hN0, Function.update_of_ne x1, Function.update_of_ne x0]
      refine idxcase i (v.N a) N0 (by simp [step, hi, ← haa]) ?_ hN0v hN0f
      have pre : effs [Op.nadd 900 (3 * j + cr) (3 * j + cr), .nadd 900 900 (3 * j + cr),
          .nconst 901 cr, .nadd 900 900 901] h = ⟨h.R, N0⟩ := by
        simp only [effs, List.foldl_cons, List.foldl_nil, Op.eff, Mem.mk.injEq, true_and, hN0]
        funext x
        have g : 3 * j + cr ≠ 900 := e900 j
        simp only [Function.update_apply, if_neg g, hN j, ← haa]
        split_ifs <;> omega
      have e : effs (trOps br cr (.nload i j)) h
          = (Op.nload (3 * i + cr) 900).eff (effs [Op.nadd 900 (3 * j + cr) (3 * j + cr),
            .nadd 900 900 (3 * j + cr), .nconst 901 cr, .nadd 900 900 901] h) := rfl
      rw [e, pre]
      have f : N0 900 = 3 * a + cr := by simp [hN0, Function.update_apply]
      simp only [Op.eff, f, hN0v]
  | nstore i j =>
      refine assoc ?_ (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
      set a := v.N i with haa
      set N0 := Function.update (Function.update h.N 900 (3 * a + cr)) 901 cr with hN0
      have hN0v : ∀ x, N0 (3 * x + cr) = v.N x := fun x => by
        rw [hN0, Function.update_of_ne (e901 x), Function.update_of_ne (e900 x), hN]
      have hN0f : ∀ x, x ≠ 900 → x ≠ 901 → N0 x = h.N x := fun x x0 x1 => by
        rw [hN0, Function.update_of_ne x1, Function.update_of_ne x0]
      refine idxcase a (v.N j) N0 (by simp [step, hi, ← haa]) ?_ hN0v hN0f
      have pre : effs [Op.nadd 900 (3 * i + cr) (3 * i + cr), .nadd 900 900 (3 * i + cr),
          .nconst 901 cr, .nadd 900 900 901] h = ⟨h.R, N0⟩ := by
        simp only [effs, List.foldl_cons, List.foldl_nil, Op.eff, Mem.mk.injEq, true_and, hN0]
        funext x
        have g : 3 * i + cr ≠ 900 := e900 i
        simp only [Function.update_apply, if_neg g, hN i, ← haa]
        split_ifs <;> omega
      have e : effs (trOps br cr (.nstore i j)) h
          = (Op.nstore 900 (3 * j + cr)).eff (effs [Op.nadd 900 (3 * i + cr) (3 * i + cr),
            .nadd 900 900 (3 * i + cr), .nconst 901 cr, .nadd 900 900 901] h) := rfl
      rw [e, pre]
      have f : N0 900 = 3 * a + cr := by simp [hN0, Function.update_apply]
      simp only [Op.eff, f, hN0v]

lemma pad_length (br cr : ℕ) (ins : Instr) : (pad (trOps br cr ins)).length = 5 := by
  cases ins <;> simp [pad, trOps]

/-- The nops after a branch which was not taken. -/
lemma run_nops {P : Program} (off : ℕ) (m : Mem)
    (hc : CodeAt P off ((List.replicate 4 (Op.nconst 901 0)).map Op.toInstr)) :
    ∃ m' : Mem, Run P ⟨off, m.R, m.N⟩ 4 0 ⟨off + 4, m'.R, m'.N⟩ ∧ m'.R = m.R ∧
      ∀ a, a ≠ 901 → m'.N a = m.N a := by
  have h := run_ops _ off m hc
  refine ⟨_, h, rfl, fun a ha => ?_⟩
  simp [effs, Op.eff, List.replicate, Function.update_of_ne ha]

lemma sim_step {br cr : ℕ} (hbr : br < 4) (hcr : 1000 ≤ cr) (P P' : Program) (off : ℕ)
    (hc : CodeAt P' off (rcode br cr P off)) (ω : Tape) (t0 : ℕ) (v : State) (ins : Instr)
    (hi : P[v.pc]? = some ins) (ha : InstrAdmissible ins) (h1 : ins ≠ Instr.halt)
    (h : Mem) (hs : Sim br cr h v.R v.N) (z : h.N 0 = 0) (o : h.N 1 = 1) :
    ∃ (h' : Mem) (t k : ℕ),
      Run P' ⟨tgt off P.length v.pc, h.R, h.N⟩ t k
        ⟨tgt off P.length (step P ω t0 v).pc, h'.R, h'.N⟩ ∧
      Sim br cr h' (step P ω t0 v).R (step P ω t0 v).N ∧ Fr br cr h h' ∧
      (∀ (_ : DecidablePred (fun o => IsRealOp o)), k = if IsRealOp (some ins) then 1 else 0) := by
  classical
  have hlt : v.pc < P.length := (List.getElem?_eq_some_iff.1 hi).1
  have e0 : tgt off P.length v.pc = off + 5 * v.pc := by
    unfold tgt; rw [Nat.min_eq_left hlt.le]
  have e1 : tgt off P.length (v.pc + 1) = off + 5 * v.pc + 5 := by
    unfold tgt; rw [Nat.min_eq_left hlt]; omega
  have hb := codeAt_blk br cr P P' off hc v.pc ins hi
  rw [e0]
  have e901 : ∀ k, 3 * k + cr ≠ 901 := fun k => by omega
  -- a branch: `c` is the host condition
  have branch : ∀ (c : Cond) (l : ℕ) (b : Prop) [Decidable b],
      blk br cr (tgt off P.length) (off + 5 * P.length) ins
        = [c.instr (tgt off P.length l)] ++ (List.replicate 4 (Op.nconst 901 0)).map Op.toInstr →
      (c.holds h ↔ b) →
      step P ω t0 v = (if b then ⟨l, v.R, v.N⟩ else ⟨v.pc + 1, v.R, v.N⟩) →
      c.cost = (if IsRealOp (some ins) then 1 else 0) →
      ∃ (h' : Mem) (t k : ℕ),
        Run P' ⟨off + 5 * v.pc, h.R, h.N⟩ t k
          ⟨tgt off P.length (step P ω t0 v).pc, h'.R, h'.N⟩ ∧
        Sim br cr h' (step P ω t0 v).R (step P ω t0 v).N ∧ Fr br cr h h' ∧
        (∀ (_ : DecidablePred (fun o => IsRealOp o)), k = if IsRealOp (some ins) then 1 else 0) := by
    intro c l b _ hblk hcond hst hcost
    rw [hblk] at hb
    rw [hst]
    have fin : ∀ k : ℕ, k = c.cost → ∀ (_ : DecidablePred (fun o => IsRealOp o)),
        k = if IsRealOp (some ins) then 1 else 0 := by
      intro k hk _
      rw [hk, hcost]; congr
    by_cases hbb : b
    · rw [if_pos hbb]
      have r := run_cond_true c h hb.head (hcond.2 hbb)
      exact ⟨h, 1, c.cost, r, hs, Fr.refl _ _ _, fin _ rfl⟩
    · rw [if_neg hbb]
      have r := run_cond_false c h hb.head (fun x => hbb (hcond.1 x))
      obtain ⟨m', r2, hR', hN'⟩ := run_nops (off + 5 * v.pc + 1) h hb.tail
      have r3 := r.trans r2
      refine ⟨m', 1 + 4, c.cost + 0, ?_, ⟨fun i => by rw [hR']; exact hs.R i,
        fun i => by rw [hN' _ (e901 i)]; exact hs.N i⟩,
        ⟨fun a _ => by rw [hR'], fun a _ x _ => hN' a x⟩, fin _ (Nat.add_zero _)⟩
      change Run P' _ _ _ ⟨tgt off P.length (v.pc + 1), m'.R, m'.N⟩
      rw [e1]
      exact r3
  by_cases hr : ∃ i j l, ins = Instr.rblt i j l
  · obtain ⟨i, j, l, rfl⟩ := hr
    refine branch (.rlt (4 * i + br) (4 * j + br)) l (v.R i < v.R j) rfl ?_
      (by simp [step, hi]) (by simp [Cond.cost, IsRealOp])
    simp [Cond.holds, hs.R]
  by_cases hn : ∃ i j l, ins = Instr.nblt i j l
  · obtain ⟨i, j, l, rfl⟩ := hn
    refine branch (.nlt (3 * i + cr) (3 * j + cr)) l (v.N i < v.N j) rfl ?_
      (by simp [step, hi]) (by simp [Cond.cost, IsRealOp])
    simp [Cond.holds, hs.N]
  have h2 : ∀ i j l, ins ≠ Instr.rblt i j l := fun i j l e => hr ⟨i, j, l, e⟩
  have h3 : ∀ i j l, ins ≠ Instr.nblt i j l := fun i j l e => hn ⟨i, j, l, e⟩
  obtain ⟨p1, p2, p3, p4⟩ := sim_ops hbr hcr P ω t0 v ins hi ha h1 h2 h3 h hs
  have hblk : blk br cr (tgt off P.length) (off + 5 * P.length) ins
      = (pad (trOps br cr ins)).map Op.toInstr := by
    cases ins
    case halt => exact absurd rfl h1
    case rblt i j l => exact absurd rfl (h2 i j l)
    case nblt i j l => exact absurd rfl (h3 i j l)
    all_goals rfl
  rw [hblk] at hb
  have r := run_ops _ _ h hb
  rw [pad_length] at r
  refine ⟨effs (pad (trOps br cr ins)) h, 5, costs (pad (trOps br cr ins)), ?_, p2, p3, p4⟩
  rw [p1, e1]
  exact r

theorem sim_run {br cr : ℕ} (hbr : br < 4) (hcr : 1000 ≤ cr) {P : Program} (hP : Admissible P)
    (P' : Program) (off : ℕ) (hc : CodeAt P' off (rcode br cr P off)) {v s : State} {t r : ℕ}
    (hrun : Run P v t r s) (h : Mem) (hs : Sim br cr h v.R v.N) (z : h.N 0 = 0) (o : h.N 1 = 1) :
    ∃ (h' : Mem) (t' : ℕ),
      Run P' ⟨tgt off P.length v.pc, h.R, h.N⟩ t' r ⟨tgt off P.length s.pc, h'.R, h'.N⟩ ∧
      Sim br cr h' s.R s.N ∧ Fr br cr h h' := by
  classical
  induction hrun with
  | refl => exact ⟨h, 0, Run.refl _, hs, Fr.refl _ _ _⟩
  | @snoc s1 s2 t r c _ hh hst hcost ih =>
      obtain ⟨h1, t1, r1, hs1, f1⟩ := ih
      have z1 : h1.N 0 = 0 := by
        rw [f1.N 0 (by decide) (by decide) (fun i => by omega), z]
      have o1 : h1.N 1 = 1 := by
        rw [f1.N 1 (by decide) (by decide) (fun i => by omega), o]
      rcases hi : P[s1.pc]? with _ | ins
      · exact absurd (Or.inl hi) hh
      have hnh : ins ≠ Instr.halt := fun e => hh (Or.inr (by rw [hi, e]))
      obtain ⟨h2, t2, k2, r2, hs2, f2, hk⟩ := sim_step hbr hcr P P' off hc (fun _ => (0, 0)) 0 s1
        ins hi (hP ins (List.mem_of_getElem? hi)) hnh h1 hs1 z1 o1
      rw [hst] at r2 hs2
      have ec : c = k2 := by
        rw [hcost (Classical.decPred _), hk (Classical.decPred _), hi]
      subst ec
      exact ⟨h2, _, r1.trans r2, hs2, f1.trans f2⟩

/-- Relocated code simulates a halting run of `P`. -/
theorem FH_reloc {br cr : ℕ} (hbr : br < 4) (hcr : 1000 ≤ cr) {P : Program} (hP : Admissible P)
    {R : ℕ → ℝ} {N : ℕ → ℕ} {s : State} {t r : ℕ} (hrun : Run P ⟨0, R, N⟩ t r s)
    (hh : IsHalted P s) (h : Mem) (hs : Sim br cr h R N) (z : h.N 0 = 0) (o : h.N 1 = 1) :
    FH (reloc br cr P) h (fun h' => Sim br cr h' s.R s.N ∧ Fr br cr h h') r := by
  intro P' off hc
  have hc' : CodeAt P' off (rcode br cr P off) := hc
  obtain ⟨h', t', r1, hs1, f1⟩ := sim_run hbr hcr hP P' off hc' hrun h hs z o
  have e0 : tgt off P.length 0 = off := by simp [tgt]
  rw [e0] at r1
  rcases hh with hnone | hhalt
  · have hge : P.length ≤ s.pc := List.getElem?_eq_none_iff.1 hnone
    have e : tgt off P.length s.pc = off + (reloc br cr P).size := by
      unfold tgt reloc; rw [Nat.min_eq_right hge]
    rw [e] at r1
    exact ⟨h', _, _, r1, le_rfl, hs1, f1⟩
  · have hlt : s.pc < P.length := (List.getElem?_eq_some_iff.1 hhalt).1
    have e : tgt off P.length s.pc = off + 5 * s.pc := by
      unfold tgt; rw [Nat.min_eq_left hlt.le]
    rw [e] at r1
    have hb := codeAt_blk br cr P P' off hc' s.pc _ hhalt
    have z1 : h'.N 0 = 0 := by rw [f1.N 0 (by decide) (by decide) (fun i => by omega), z]
    have o1 : h'.N 1 = 1 := by rw [f1.N 1 (by decide) (by decide) (fun i => by omega), o]
    have r2 := run_jump h' hb.head (by rw [z1, o1]; exact Nat.one_pos)
    have r3 := r1.trans r2
    rw [Nat.add_zero] at r3
    exact ⟨h', _, _, r3, le_rfl, hs1, f1⟩

/-- Relocated code of a program which halts on `input`: the form used for black boxes. -/
theorem FH_reloc_halts {br cr : ℕ} (hbr : br < 4) (hcr : 1000 ≤ cr) {P : Program}
    (hP : Admissible P) {input : List ℝ} {ω : Tape} {t r : ℕ} (hh : HaltsAt P input ω t)
    (hr : realOps P input ω t ≤ r) (h : Mem)
    (hR : ∀ i, h.R (4 * i + br) = input.getD i 0) (hN : ∀ i, h.N (3 * i + cr) = 0)
    (z : h.N 0 = 0) (o : h.N 1 = 1) :
    FH (reloc br cr P) h (fun h' => (∀ i, h'.R (4 * i + br) = (stateAt P input ω t).R i) ∧
      Fr br cr h h') r := by
  have run := run_of_halts hP hh
  have run' : Run P ⟨0, fun i => input.getD i 0, fun _ => 0⟩ t (realOps P input ω t)
      (stateAt P input ω t) := run
  exact (FH_reloc hbr hcr hP run' hh.1 h ⟨hR, hN⟩ z o).mono (fun h' q => ⟨q.1.R, q.2⟩) hr

end VecBalPoly.Dev.Reloc
end

section
set_option autoImplicit false
set_option linter.all false

/-! Loop rules on the real cells, and recovery of `m`, `n` from the real cells `0`, `1`. -/

namespace VecBalPoly.Dev.L21

open VecBalPoly.Dev.RAM VecBalPoly.Dev.D1P MatMulTimeLP Finset

/-- A counting loop with an invariant on the real cells only. -/
theorem H_forR {c bnd K r : ℕ} {body : Stmt} (J : ℕ → (ℕ → ℝ) → Prop) (hc : 1 < c) (hb : bnd < c)
    (m : Mem) (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) (hK : m.N bnd = K) (hJ : J 0 m.R)
    (hbody : ∀ k, k < K → ∀ m1 : Mem, J k m1.R → m1.N c = k → (∀ x < c, m1.N x = m.N x) →
      H body m1 (fun m2 => J (k + 1) m2.R ∧ ∀ x ≤ c, m2.N x = m1.N x) r) :
    H (forN c bnd body) m (fun m' => J K m'.R ∧ ∀ x < c, m'.N x = m.N x) (K * r) :=
  H.for_ (J := fun k m => J k m.R) hc hb m h0 h1 hK (fun _ _ _ h => h) hJ hbody

/-- Straight-line code, in the form used inside loops. -/
theorem H_codeK {l : List RI} {m : Mem} {Q : Mem → Prop} {c r : ℕ} (hl : ∀ x ∈ l, x.ok)
    (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) (hr : cost l ≤ r) (hc : c < 100)
    (h : ∀ m' : Mem, m'.R = run m.N l m.R → (∀ y < 100, m'.N y = m.N y) → Q m') :
    H (code l) m Q r :=
  (H_code l hl m h0 h1).mono (fun m' hm => h m' hm.1 hm.2) hr

/-- `for i < K: body`, where iteration `i` rewrites the single cell `t i` to `val i`. -/
theorem H_map1 {c bnd K r : ℕ} {body : Stmt} (t : ℕ → ℕ) (val : ℕ → ℝ) (W : ℕ → Prop)
    (hc : 1 < c) (hb : bnd < c) (m : Mem) (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) (hK : m.N bnd = K)
    (tinj : ∀ i < K, ∀ j < K, t i = t j → i = j) (tW : ∀ i < K, ¬ W (t i))
    (hbody : ∀ i, i < K → ∀ m1 : Mem, m1.N c = i → (∀ x < c, m1.N x = m.N x) →
      (∀ a, ¬ W a → (∀ i' < i, a ≠ t i') → m1.R a = m.R a) →
      H body m1 (fun m2 => m2.R (t i) = val i ∧ (∀ a, ¬ W a → a ≠ t i → m2.R a = m1.R a) ∧
        ∀ x ≤ c, m2.N x = m1.N x) r) :
    H (forN c bnd body) m (fun m' => (∀ i < K, m'.R (t i) = val i) ∧
      (∀ a, ¬ W a → (∀ i < K, a ≠ t i) → m'.R a = m.R a) ∧ ∀ x < c, m'.N x = m.N x) (K * r) := by
  refine (H_forR (fun k R => (∀ i < k, R (t i) = val i) ∧
    (∀ a, ¬ W a → (∀ i < k, a ≠ t i) → R a = m.R a)) hc hb m h0 h1 hK
    ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl⟩ (fun k hk m1 hJ hck hN => ?_)).mono
    (fun m' h => ⟨h.1.1, h.1.2, h.2⟩) le_rfl
  obtain ⟨J1, J2⟩ := hJ
  refine (hbody k hk m1 hck hN J2).mono (fun m2 h => ?_) le_rfl
  obtain ⟨e1, e2, e3⟩ := h
  refine ⟨⟨fun i hi => ?_, fun a ha hne => ?_⟩, e3⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · rw [e2 _ (tW i (h.trans hk)) (fun e => ?_), J1 i h]
      have := tinj i (h.trans hk) k hk e
      (clear * - hck h this; omega)
    · subst h; exact e1
  · rw [e2 a ha (hne k (Nat.lt_succ_self _))]
    exact J2 a ha (fun i hi => hne i (Nat.lt_succ_of_lt hi))

/-- Two nested loops, iteration `(i, j)` rewriting the single cell `t i j`. -/
theorem H_map2 {ci cj bi bj K L r : ℕ} {body : Stmt} (t : ℕ → ℕ → ℕ) (val : ℕ → ℕ → ℝ)
    (W : ℕ → Prop) (hci : 1 < ci) (hij : ci < cj) (hbi : bi < ci) (hbj : bj < ci) (m : Mem)
    (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) (hK : m.N bi = K) (hL : m.N bj = L)
    (tinj : ∀ i < K, ∀ j < L, ∀ i' < K, ∀ j' < L, t i j = t i' j' → i = i' ∧ j = j')
    (tW : ∀ i < K, ∀ j < L, ¬ W (t i j))
    (hbody : ∀ i, i < K → ∀ j, j < L → ∀ m1 : Mem, m1.N ci = i → m1.N cj = j →
      (∀ x < ci, m1.N x = m.N x) →
      (∀ a, ¬ W a → (∀ i' < K, ∀ j' < L, (i' < i ∨ (i' = i ∧ j' < j)) → a ≠ t i' j') →
        m1.R a = m.R a) →
      H body m1 (fun m2 => m2.R (t i j) = val i j ∧
        (∀ a, ¬ W a → a ≠ t i j → m2.R a = m1.R a) ∧ ∀ x ≤ cj, m2.N x = m1.N x) r) :
    H (forN ci bi (forN cj bj body)) m (fun m' => (∀ i < K, ∀ j < L, m'.R (t i j) = val i j) ∧
      (∀ a, ¬ W a → (∀ i < K, ∀ j < L, a ≠ t i j) → m'.R a = m.R a) ∧
      ∀ x < ci, m'.N x = m.N x) (K * (L * r)) := by
  refine (H_forR (fun k R => (∀ i < k, ∀ j < L, R (t i j) = val i j) ∧
    (∀ a, ¬ W a → (∀ i < k, ∀ j < L, a ≠ t i j) → R a = m.R a)) hci hbi m h0 h1 hK
    ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl⟩ (fun i hi m1 hJ hck hN => ?_)).mono
    (fun m' h => ⟨h.1.1, h.1.2, h.2⟩) le_rfl
  obtain ⟨J1, J2⟩ := hJ
  have inner := H_map1 (c := cj) (bnd := bj) (K := L) (r := r) (body := body) (t i) (val i) W
    (by omega) (by omega) m1 (by rw [hN 0 (by omega), h0]) (by rw [hN 1 hci, h1])
    (by rw [hN bj hbj, hL]) (fun a ha b hb e => (tinj i hi a ha i hi b hb e).2) (tW i hi)
    (fun j hj m2 hcj hN2 fr => by
      refine hbody i hi j hj m2 (by rw [hN2 ci hij, hck]) hcj
        (fun x hx => by rw [hN2 x (by (clear * - hij hx; omega)), hN x hx]) (fun a ha hne => ?_)
      rw [fr a ha (fun j' hj' => hne i hi j' (hj'.trans hj) (Or.inr ⟨rfl, hj'⟩))]
      exact J2 a ha (fun i' hi' j' hj' => hne i' (hi'.trans hi) j' hj' (Or.inl hi')))
  refine inner.mono (fun m3 h => ?_) le_rfl
  obtain ⟨e1, e2, e3⟩ := h
  refine ⟨⟨fun i' hi' j hj => ?_, fun a ha hne => ?_⟩, fun x hx => e3 x (by (clear * - hij hx; omega))⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
    · rw [e2 _ (tW i' (h.trans hi) j hj) (fun j' hj' e => ?_), J1 i' h j hj]
      have := (tinj i' (h.trans hi) j hj i hi j' hj' e).1
      (clear * - hck h this; omega)
    · subst h; exact e1 j hj
  · rw [e2 a ha (fun j hj => hne i (Nat.lt_succ_self _) j hj)]
    exact J2 a ha (fun i' hi' j hj => hne i' (Nat.lt_succ_of_lt hi') j hj)

def decodeA : Stmt :=
  .seq (RAM.block [.nconst 0 0, .nconst 1 1, .radd 0 0 1, .rmul 0 0 0, .radd 0 0 1, .rconst 1 1,
      .nconst 40 0, .nconst 47 0])
    (.seq (.loop (.rlt 1 0) (RAM.block [.radd 1 1 1, .nadd 40 40 1]))
      (RAM.block [.radd 1 1 1, .nadd 40 40 1]))

def decodeB : Stmt :=
  forN 41 40 (.seq (.op (.radd 0 0 0))
    (.ite (.rlt 0 1) (.op (.nadd 47 47 47))
      (RAM.block [.rsub 0 0 1, .nadd 47 47 47, .nadd 47 47 1])))

def decodeC : Stmt :=
  .seq (RAM.block [.nconst 42 0, .nconst 43 1, .nconst 44 1, .nadd 45 47 1])
    (.seq (.loop (.nlt 44 45)
        (.seq (RAM.block [.nadd 42 43 0, .nadd 43 43 1]) (mulN 44 43 43 46)))
      (.seq (mulN 44 42 42 46) (RAM.block [.nsub 3 47 44, .nsub 2 42 3])))

def decode : Stmt := .seq decodeA (.seq decodeB decodeC)

lemma decodeA_spec (f : ℕ) (m0 : Mem) (m n : ℕ) (hR0 : m0.R 0 = m) (hR1 : m0.R 1 = n)
    (hf : f = (m + n) * (m + n) + n) (J0 : ℕ) (hJ0 : f < 2 ^ J0) :
    H decodeA m0 (fun m' => ∃ J, J ≤ J0 + 1 ∧ f < 2 ^ J ∧ m'.R 0 = f ∧ m'.R 1 = 2 ^ J ∧
      m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 40 = J ∧ m'.N 47 = 0 ∧
      ∀ a, a ≠ 0 → a ≠ 1 → m'.R a = m0.R a) (2 * J0 + 6) := by
  have h1 : H (RAM.block [.nconst 0 0, .nconst 1 1, .radd 0 0 1, .rmul 0 0 0, .radd 0 0 1,
      .rconst 1 1, .nconst 40 0, .nconst 47 0]) m0 (fun m' => m'.R 0 = f ∧ m'.R 1 = 2 ^ 0 ∧
      m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 40 = 0 ∧ m'.N 47 = 0 ∧
      ∀ a, a ≠ 0 → a ≠ 1 → m'.R a = m0.R a) 3 := by
    apply H.block
    simp only [effs, List.foldl, Op.eff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun a a0 a1 => ?_⟩
    · simp [Function.update_apply, hR0, hR1, hf]
    · simp
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp [Function.update_apply, a0, a1]
  refine (H.seq (r2 := 2 * J0 + 3) h1 (fun m1 h => ?_)).mono (fun _ h => h) (by omega)
  obtain ⟨a0, a1, z, o, c40, c47, fr⟩ := h
  -- invariant of the doubling loop
  set I : Mem → Prop := fun m' => m'.R 0 = f ∧ m'.R 1 = 2 ^ (m'.N 40) ∧ m'.N 40 ≤ J0 ∧
    m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 47 = 0 ∧ ∀ a, a ≠ 0 → a ≠ 1 → m'.R a = m0.R a with hI
  have L := H.loop (c := .rlt 1 0) (body := RAM.block [.radd 1 1 1, .nadd 40 40 1]) (I := I)
    (μ := fun m' => J0 - m'.N 40) (r := 1)
    (fun m' h => by rw [h.2.2.2.1, h.2.2.2.2.1]; exact Nat.one_pos)
    (fun m2 h hc => by
      obtain ⟨b0, b1, bJ, bz, bo, b41, bfr⟩ := h
      have hlt : m2.N 40 < J0 := by
        simp only [Cond.holds, b0, b1] at hc
        have : 2 ^ m2.N 40 < f := by exact_mod_cast hc
        exact (Nat.pow_lt_pow_iff_right one_lt_two).1 (this.trans hJ0)
      apply H.block
      simp only [effs, List.foldl, Op.eff, hI]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, fun a x y => ?_⟩, ?_⟩
      · simp [Function.update_apply, b0]
      · simp [Function.update_apply, b1, bo, pow_succ, mul_two]
      · simp [Function.update_apply, bo]; omega
      · simp [Function.update_apply, bz]
      · simp [Function.update_apply, bo]
      · simp [Function.update_apply, b41]
      · simp [Function.update_apply, y, bfr a x y]
      · simp [Function.update_apply, bo]; (clear * - hlt; omega))
    m1 ⟨a0, by rw [a1, c40], by (clear * - c40; omega), z, o, c47, fr⟩
  refine (H.seq (r2 := 1) L (fun m2 h2 => ?_)).mono (fun _ h => h) (by
    simp only [Cond.cost, c40, Nat.sub_zero]; omega)
  obtain ⟨⟨b0, b1, bJ, bz, bo, b41, bfr⟩, hc⟩ := h2
  have hfle : f ≤ 2 ^ m2.N 40 := by
    simp only [Cond.holds, b0, b1, not_lt] at hc
    exact_mod_cast hc
  apply H.block
  simp only [effs, List.foldl, Op.eff]
  refine ⟨m2.N 40 + 1, by (clear * - bJ; omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a x y => ?_⟩
  · refine lt_of_le_of_lt hfle (Nat.pow_lt_pow_right one_lt_two (by (clear * - ; omega)))
  · simp [Function.update_apply, b0]
  · simp [Function.update_apply, b1, pow_succ, mul_two]
  · simp [Function.update_apply, bz]
  · simp [Function.update_apply, bo]
  · simp [Function.update_apply, bo]
  · simp [Function.update_apply, b41]
  · simp [Function.update_apply, y, bfr a x y]

lemma decodeB_spec (f J : ℕ) (m0 : Mem) (hf : f < 2 ^ J) (h0 : m0.R 0 = f) (h1 : m0.R 1 = 2 ^ J)
    (z : m0.N 0 = 0) (o : m0.N 1 = 1) (c40 : m0.N 40 = J) (c47 : m0.N 47 = 0) :
    H decodeB m0 (fun m' => m'.N 47 = f ∧ m'.N 0 = 0 ∧ m'.N 1 = 1 ∧
      ∀ a, a ≠ 0 → a ≠ 1 → m'.R a = m0.R a) (J * 3) := by
  set I : ℕ → Mem → Prop := fun i m' => (∃ s : ℕ, m'.R 0 = s ∧ s < 2 ^ J ∧
      m'.N 47 * 2 ^ J + s = f * 2 ^ i) ∧ m'.R 1 = 2 ^ J ∧
    ∀ a, a ≠ 0 → a ≠ 1 → m'.R a = m0.R a with hI
  have L := H.for_ (c := 41) (bnd := 40) (K := J) (body := .seq (.op (.radd 0 0 0))
      (.ite (.rlt 0 1) (.op (.nadd 47 47 47))
        (RAM.block [.rsub 0 0 1, .nadd 47 47 47, .nadd 47 47 1]))) (J := I) (r := 3)
    (by decide) (by decide) m0 z o c40
    (fun i m' v h => by
      obtain ⟨⟨s, a, b, c⟩, d, e⟩ := h
      exact ⟨⟨s, a, b, by simpa [Mem.setN, Function.update_apply] using c⟩, d, e⟩)
    ⟨⟨f, h0, hf, by rw [c47]; simp⟩, h1, fun _ _ _ => rfl⟩
    (fun i hi m1 h hc hN => by
      obtain ⟨⟨s, b0, bs, bv⟩, b1, bfr⟩ := h
      have a : H (.op (.radd 0 0 0)) m1 (fun m2 => m2 = ⟨Function.update m1.R 0 (m1.R 0 + m1.R 0),
          m1.N⟩) 1 := ⟨_, _, _, Exec.op _ m1, le_rfl, rfl⟩
      refine (H.seq (r2 := 2) a (fun m2 e => ?_)).mono (fun _ h => h) (by decide)
      subst e
      have o1 : m1.N 1 = 1 := by rw [hN 1 (by decide), o]
      have z1 : m1.N 0 = 0 := by rw [hN 0 (by decide), z]
      have e0 : (Function.update m1.R 0 (m1.R 0 + m1.R 0)) 0 = ((2 * s : ℕ) : ℝ) := by
        simp [b0]; ring
      have e1 : (Function.update m1.R 0 (m1.R 0 + m1.R 0)) 1 = 2 ^ J := by
        simp [Function.update_apply, b1]
      have hrec : f * 2 ^ (i + 1) = (m1.N 47 + m1.N 47) * 2 ^ J + 2 * s := by
        rw [pow_succ, ← mul_assoc, ← bv]; ring
      refine (H.ite (r := 1) ?_ ?_).mono (fun _ h => h) (by simp [Cond.cost])
      · intro hlt
        simp only [Cond.holds, e0, e1] at hlt
        have hlt' : 2 * s < 2 ^ J := by exact_mod_cast hlt
        refine ⟨_, _, _, Exec.op _ _, Nat.zero_le _, ?_⟩
        simp only [Op.eff, hI]
        refine ⟨⟨⟨2 * s, e0, hlt', ?_⟩, e1, fun a x y => ?_⟩, fun x hx => ?_⟩
        · have e41 : (Function.update (Function.update m1.N 47 (m1.N 47 + m1.N 47)) 41 (i + 1)) 47
              = m1.N 47 + m1.N 47 := by simp [Function.update_apply]
          change (Function.update (Function.update m1.N 47 (m1.N 47 + m1.N 47)) 41 (i + 1)) 47
            * 2 ^ J + 2 * s = f * 2 ^ (i + 1)
          rw [e41, hrec]
        · simp [Function.update_apply, x, bfr a x y]
        · simp [Function.update_apply, show x ≠ 47 by (clear * - hx; omega)]
      · intro hnlt
        simp only [Cond.holds, e0, e1, not_lt] at hnlt
        have hge : 2 ^ J ≤ 2 * s := by exact_mod_cast hnlt
        refine (H.block (Q := fun m' => (I (i + 1) (m'.setN 41 (i + 1)) ∧
            ∀ x ≤ 41, m'.N x = m1.N x) ∧ m'.N 0 < m'.N 1) ?_).mono (fun _ h => h)
          (by simp [costs, Op.cost])
        simp only [effs, List.foldl, Op.eff, hI, Mem.setN]
        refine ⟨⟨⟨⟨2 * s - 2 ^ J, ?_, by (clear * - bs bv hge; omega), ?_⟩, ?_, fun a x y => ?_⟩, fun x hx => ?_⟩, ?_⟩
        · rw [Function.update_self, e0, e1, Nat.cast_sub hge]; push_cast; ring
        · have : (Function.update (Function.update m1.N 47 (m1.N 47 + m1.N 47)) 47
              (Function.update m1.N 47 (m1.N 47 + m1.N 47) 47
                + Function.update m1.N 47 (m1.N 47 + m1.N 47) 1)) 47
              = m1.N 47 + m1.N 47 + 1 := by
            simp [Function.update_apply, o1]
          have e2 : (m1.N 47 + m1.N 47 + 1) * 2 ^ J = (m1.N 47 + m1.N 47) * 2 ^ J + 2 ^ J := by ring
          rw [Function.update_of_ne (by decide : (47 : ℕ) ≠ 41), this, hrec, e2]; (clear * - bv hge e2; omega)
        · rw [Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), e1]
        · simp [Function.update_apply, x, bfr a x y]
        · simp [Function.update_apply, show x ≠ 47 by omega]
        · simp [Function.update_apply, z1, o1])
  refine L.mono (fun m' h => ?_) le_rfl
  obtain ⟨⟨⟨s, b0, bs, bv⟩, b1, bfr⟩, hN⟩ := h
  have hs : s = 0 ∧ m'.N 47 = f := by
    rcases lt_trichotomy (m'.N 47) f with h | h | h
    · have : (m'.N 47 + 1) * 2 ^ J ≤ f * 2 ^ J := Nat.mul_le_mul_right _ h
      rw [add_mul, one_mul] at this
      (clear * - bs bv this; omega)
    · rw [h] at bv; (clear * - bv h; omega)
    · have : (f + 1) * 2 ^ J ≤ m'.N 47 * 2 ^ J := Nat.mul_le_mul_right _ h
      rw [add_mul, one_mul] at this
      have : 0 < 2 ^ J := pow_pos two_pos _
      omega
  exact ⟨hs.2, by rw [hN 0 (by decide), z], by rw [hN 1 (by decide), o], bfr⟩

lemma decodeC_spec (m n : ℕ) (hn : 1 ≤ n) (m0 : Mem)
    (z : m0.N 0 = 0) (o : m0.N 1 = 1) (c47 : m0.N 47 = (m + n) * (m + n) + n) :
    H decodeC m0 (fun m' => m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 2 = m ∧ m'.N 3 = n ∧ m'.R = m0.R) 0 := by
  set s := m + n with hs
  set f := s * s + n with hf
  have hfs : f < (s + 1) * (s + 1) := by
    have : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
    lia
  have h1 : H (RAM.block [.nconst 42 0, .nconst 43 1, .nconst 44 1, .nadd 45 47 1]) m0
      (fun m' => m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 47 = f ∧ m'.N 42 = 0 ∧ m'.N 43 = 1 ∧
        m'.N 44 = 1 ∧ m'.N 45 = f + 1 ∧ m'.R = m0.R) 0 := by
    apply H.block
    simp [effs, Op.eff, Function.update_apply, z, o, c47]
  refine (H.seq (r2 := 0) h1 (fun m1 h => ?_)).mono (fun _ h => h) (by decide)
  set I : Mem → Prop := fun m' => m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 47 = f ∧
    m'.N 43 = m'.N 42 + 1 ∧ m'.N 44 = (m'.N 42 + 1) * (m'.N 42 + 1) ∧ m'.N 45 = f + 1 ∧
    m'.N 42 * m'.N 42 ≤ f ∧ m'.R = m0.R with hI
  have hI1 : I m1 := by
    obtain ⟨a, b, c, d, e, g, h', i⟩ := h
    exact ⟨a, b, c, by rw [d, e], by rw [d, g], h', by rw [d]; exact Nat.zero_le _, i⟩
  have L := H.loop (c := .nlt 44 45)
    (body := .seq (RAM.block [.nadd 42 43 0, .nadd 43 43 1]) (mulN 44 43 43 46)) (I := I)
    (μ := fun m' => s - m'.N 42) (r := 0)
    (fun m' h => by rw [h.1, h.2.1]; exact Nat.one_pos)
    (fun m2 h hc => by
      obtain ⟨a, b, c, d, e, g, hle, i⟩ := h
      have hsq : (m2.N 42 + 1) * (m2.N 42 + 1) ≤ f := by
        simp only [Cond.holds, e, g] at hc; lia
      have hlt : m2.N 42 < s := by
        by_contra hcon
        have : (s + 1) * (s + 1) ≤ (m2.N 42 + 1) * (m2.N 42 + 1) :=
          Nat.mul_le_mul (by (clear * - c47 h c g hcon; omega)) (by (clear * - c47 h c g hcon; omega))
        lia
      have k1 : H (RAM.block [.nadd 42 43 0, .nadd 43 43 1]) m2 (fun m3 => m3.N 0 = 0 ∧
          m3.N 1 = 1 ∧ m3.N 47 = f ∧ m3.N 42 = m2.N 42 + 1 ∧ m3.N 43 = m2.N 42 + 2 ∧
          m3.N 45 = f + 1 ∧ m3.R = m0.R) 0 := by
        apply H.block
        simp [effs, Op.eff, Function.update_apply, a, b, c, d, g, i]
      refine (H.seq (r2 := 0) k1 (fun m3 h3 => ?_)).mono (fun _ h => h) (by decide)
      obtain ⟨a3, b3, c3, d3, e3, g3, i3⟩ := h3
      obtain ⟨m4, t, k, he, _, hk, h4⟩ := Hoare.mulN (d := 44) (a := 43) (b := 43) (c := 46) m3
        a3 b3 (by decide) (by decide)
      refine ⟨m4, t, k, he, hk, ?_⟩
      have hN : ∀ x, x ≠ 44 → x ≠ 46 → m4.N x = m3.N x := fun x x1 x2 => by
        rw [h4]; simp [Mem.setN, Function.update_apply, x1, x2]
      have h44 : m4.N 44 = (m2.N 42 + 2) * (m2.N 42 + 2) := by
        rw [h4]; simp [Mem.setN, Function.update_apply, e3]
      have hR4 : m4.R = m3.R := by rw [h4]; rfl
      have e42 : m4.N 42 = m2.N 42 + 1 := by rw [hN 42 (by decide) (by decide), d3]
      refine ⟨⟨by rw [hN 0 (by decide) (by decide), a3], by rw [hN 1 (by decide) (by decide), b3],
        by rw [hN 47 (by decide) (by decide), c3],
        by rw [hN 43 (by decide) (by decide), e3, e42], by rw [h44, e42],
        by rw [hN 45 (by decide) (by decide), g3], by rw [e42]; exact hsq, by rw [hR4, i3]⟩, ?_⟩
      rw [e42]; lia)
    m1 hI1
  refine (H.seq (r2 := 0) L (fun m2 h2 => ?_)).mono (fun _ h => h) (by simp [Cond.cost])
  obtain ⟨⟨a, b, c, d, e, g, hle, i⟩, hc⟩ := h2
  have hgt : f < (m2.N 42 + 1) * (m2.N 42 + 1) := by
    simp only [Cond.holds, e, g, not_lt] at hc; lia
  have hs2 : m2.N 42 = s := by
    have h1 : m2.N 42 < s + 1 := by
      by_contra hcon
      have : (s + 1) * (s + 1) ≤ m2.N 42 * m2.N 42 := Nat.mul_le_mul (by (clear * - c47 h c g hcon; omega)) (by (clear * - c47 h c g hcon; omega))
      lia
    have h2 : s < m2.N 42 + 1 := by
      by_contra hcon
      have : (m2.N 42 + 1) * (m2.N 42 + 1) ≤ s * s := Nat.mul_le_mul (by (clear * - c47 h c g hcon; omega)) (by (clear * - c47 h c g hcon; omega))
      lia
    (clear * - c47 h c g h1 h2; omega)
  obtain ⟨m3, t, k, he, _, hk, h3⟩ := Hoare.mulN (d := 44) (a := 42) (b := 42) (c := 46) m2
    a b (by decide) (by decide)
  have k1 : H (mulN 44 42 42 46) m2 (fun m' => m' = m3) 0 := ⟨m3, t, k, he, hk, rfl⟩
  refine (H.seq (r2 := 0) k1 (fun m' e' => ?_)).mono (fun _ h => h) (by decide)
  subst e'
  apply H.block
  have hN : ∀ x, x ≠ 44 → x ≠ 46 → m'.N x = m2.N x := fun x x1 x2 => by
    rw [h3]; simp [Mem.setN, Function.update_apply, x1, x2]
  have h44 : m'.N 44 = s * s := by
    rw [h3]; simp [Mem.setN, Function.update_apply, hs2]
  have hR : m'.R = m2.R := by rw [h3]; rfl
  have n41 : m'.N 47 = f := by rw [hN 47 (by decide) (by decide), c]
  have n42 : m'.N 42 = s := by rw [hN 42 (by decide) (by decide), hs2]
  have n0 : m'.N 0 = 0 := by rw [hN 0 (by decide) (by decide), a]
  have n1 : m'.N 1 = 1 := by rw [hN 1 (by decide) (by decide), b]
  simp only [effs, List.foldl, Op.eff]
  refine ⟨?_, ?_, ?_, ?_, by rw [hR, i]⟩
  · simp [Function.update_apply, n0]
  · simp [Function.update_apply, n1]
  · simp [Function.update_apply, n41, n42, h44]; lia
  · simp [Function.update_apply, n41, h44]; lia

lemma decode_spec (m n : ℕ) (hn : 1 ≤ n) (m0 : Mem) (hR0 : m0.R 0 = m)
    (hR1 : m0.R 1 = n) :
    H decode m0 (fun m' => m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 2 = m ∧ m'.N 3 = n ∧
      ∀ a, a ≠ 0 → a ≠ 1 → m'.R a = m0.R a) (10 * (m + n) + 30) := by
  set f := (m + n) * (m + n) + n with hf
  set J0 := 2 * (m + n) + 2 with hJ0
  have hfJ : f < 2 ^ J0 := by
    have h1 : m + n + 1 ≤ 2 ^ (m + n + 1) := (Nat.lt_two_pow_self).le
    have h2 : (m + n + 1) * (m + n + 1) ≤ 2 ^ (m + n + 1) * 2 ^ (m + n + 1) := Nat.mul_le_mul h1 h1
    rw [← pow_add] at h2
    have e : m + n + 1 + (m + n + 1) = J0 := by lia
    rw [e] at h2
    have : (m + n + 1) * (m + n + 1) = (m + n) * (m + n) + 2 * (m + n) + 1 := by ring
    omega
  have A := decodeA_spec f m0 m n hR0 hR1 hf J0 hfJ
  refine (H.seq (r2 := (J0 + 1) * 3 + 0) A (fun m1 h => ?_)).mono (fun _ h => h) (by lia)
  obtain ⟨J, hJ, hfl, a0, a1, z, o, c40, c47, fr⟩ := h
  have B := decodeB_spec f J m1 hfl a0 a1 z o c40 c47
  refine H.seq (B.mono (fun _ h => h) (Nat.mul_le_mul_right _ hJ)) (fun m2 h2 => ?_)
  obtain ⟨d47, z2, o2, fr2⟩ := h2
  refine (decodeC_spec m n hn m2 z2 o2 d47).mono (fun m3 h3 => ?_) le_rfl
  obtain ⟨z3, o3, a, b, e⟩ := h3
  exact ⟨z3, o3, a, b, fun x x0 x1 => by rw [e, fr2 x x0 x1, fr x x0 x1]⟩


end VecBalPoly.Dev.L21
end

section
set_option autoImplicit false
set_option linter.all false

namespace VecBalPoly.Dev.Static

open Matrix VecBalPoly

variable {m n : ℕ}

/-! ### Generic facts on quadratic forms restricted to a coordinate set -/

/-- unit vectors supported on `V` -/
def sph (V : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {v | (∀ j, j ∉ V → v j = 0) ∧ ∑ j, v j ^ 2 = 1}

lemma isCompact_sph (V : Finset (Fin n)) : IsCompact (sph V) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have : sph V = (⋂ j, ⋂ _ : j ∉ V, {v : Fin n → ℝ | v j = 0}) ∩
        {v | ∑ j, v j ^ 2 = 1} := by
      ext v; simp [sph]
    rw [this]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply j) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset ?_
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have h1 : v j ^ 2 ≤ 1 := by
      rw [← hv.2]
      exact Finset.single_le_sum (f := fun k => v k ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ j)
    rw [Real.norm_eq_abs]
    exact (sq_le_one_iff_abs_le_one _).1 h1

lemma single_mem_sph {V : Finset (Fin n)} {j : Fin n} (hj : j ∈ V) :
    (Pi.single j 1 : Fin n → ℝ) ∈ sph V := by
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [Pi.single_eq_of_ne]; rintro rfl; exact hk hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · simp

lemma quad_smul (Q : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (z : Fin n → ℝ) :
    (a • z) ⬝ᵥ (Q *ᵥ (a • z)) = a ^ 2 * (z ⬝ᵥ (Q *ᵥ z)) := by
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

/-- If `vᵀQv ≤ c` on the unit sphere of `V`, then `zᵀQz ≤ c‖z‖²` on all vectors supported on `V`. -/
lemma quad_le_of_sph (Q : Matrix (Fin n) (Fin n) ℝ) (V : Finset (Fin n)) (c : ℝ)
    (h : ∀ v ∈ sph V, v ⬝ᵥ (Q *ᵥ v) ≤ c) (z : Fin n → ℝ) (hz : ∀ j, j ∉ V → z j = 0) :
    z ⬝ᵥ (Q *ᵥ z) ≤ c * ∑ j, z j ^ 2 := by
  set S := ∑ j, z j ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hS0.eq_or_lt with h0 | hpos
  · have : z = 0 := by
      funext j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (z k))).1
        (hS ▸ h0.symm) j (Finset.mem_univ j)
      simpa using this
    rw [this, ← h0]; simp
  · set a := (Real.sqrt S)⁻¹ with ha
    have ha2 : a ^ 2 = S⁻¹ := by rw [ha, inv_pow, Real.sq_sqrt hS0]
    have hmem : a • z ∈ sph V := by
      refine ⟨fun j hj => by simp [hz j hj], ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [← Finset.mul_sum, ← hS, ha2, inv_mul_cancel₀ hpos.ne']
    have := h _ hmem
    rw [quad_smul, ha2, inv_mul_le_iff₀ hpos] at this
    linarith [mul_comm S c]

lemma dot_quad (Q : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    x ⬝ᵥ (Q *ᵥ y) = ∑ j, ∑ k, x j * (Q j k * y k) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]

/-- A form with nonnegative entries on `V × V` has a nonnegative maximiser on the unit sphere. -/
lemma exists_max_nonneg (Q : Matrix (Fin n) (Fin n) ℝ) (V : Finset (Fin n)) (hV : V.Nonempty)
    (hQ : ∀ j ∈ V, ∀ k ∈ V, 0 ≤ Q j k) :
    ∃ v ∈ sph V, (∀ j, 0 ≤ v j) ∧
      ∀ z : Fin n → ℝ, (∀ j, j ∉ V → z j = 0) → z ⬝ᵥ (Q *ᵥ z) ≤ (v ⬝ᵥ (Q *ᵥ v)) * ∑ j, z j ^ 2 := by
  obtain ⟨j0, hj0⟩ := hV
  have hcont : Continuous fun v : Fin n → ℝ => v ⬝ᵥ (Q *ᵥ v) := by
    simp only [dot_quad]; fun_prop
  obtain ⟨v, hv, hmax⟩ := (isCompact_sph V).exists_isMaxOn ⟨_, single_mem_sph hj0⟩
    hcont.continuousOn
  set a : Fin n → ℝ := fun j => |v j| with ha
  have hamem : a ∈ sph V := by
    refine ⟨fun j hj => by simp [ha, hv.1 j hj], ?_⟩
    simp only [ha, sq_abs]; exact hv.2
  have hle : v ⬝ᵥ (Q *ᵥ v) ≤ a ⬝ᵥ (Q *ᵥ a) := by
    rw [dot_quad, dot_quad]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    by_cases hj : j ∈ V
    · by_cases hk : k ∈ V
      · have h1 : v j * v k ≤ a j * a k := by
          simp only [ha, ← abs_mul]; exact le_abs_self _
        have := mul_le_mul_of_nonneg_left h1 (hQ j hj k hk)
        nlinarith
      · simp [ha, hv.1 k hk]
    · simp [ha, hv.1 j hj]
  refine ⟨a, hamem, fun j => abs_nonneg _, fun z hz => ?_⟩
  exact quad_le_of_sph Q V _ (fun w hw => le_trans (hmax hw) hle) z hz

/-- A maximiser of the Rayleigh quotient of a symmetric form is an eigenvector on `V`. -/
lemma eigen_of_max (Q : Matrix (Fin n) (Fin n) ℝ) (hsym : ∀ j k, Q j k = Q k j)
    (V : Finset (Fin n)) (v : Fin n → ℝ) (hv : v ∈ sph V) (c : ℝ) (hc : v ⬝ᵥ (Q *ᵥ v) = c)
    (hmax : ∀ z : Fin n → ℝ, (∀ j, j ∉ V → z j = 0) → z ⬝ᵥ (Q *ᵥ z) ≤ c * ∑ j, z j ^ 2) :
    ∀ j ∈ V, (Q *ᵥ v) j = c * v j := by
  intro j hj
  set u : Fin n → ℝ := Pi.single j 1 with hu
  have humem := single_mem_sph hj
  have h1 : u ⬝ᵥ (Q *ᵥ v) = (Q *ᵥ v) j := by simp [hu]
  have h2 : v ⬝ᵥ (Q *ᵥ u) = (Q *ᵥ v) j := by
    rw [dotProduct_mulVec]
    have : v ᵥ* Q = Q *ᵥ v := by
      funext k
      simp only [vecMul, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ => by rw [hsym l k, mul_comm]
    rw [this]; simp [hu]
  have h3 : ∑ k, v k * u k = v j := by
    change v ⬝ᵥ u = v j
    simp [hu]
  set a := (Q *ᵥ v) j - c * v j with ha
  set b := u ⬝ᵥ (Q *ᵥ u) - c with hb
  have key : ∀ t : ℝ, 2 * t * a + t ^ 2 * b ≤ 0 := by
    intro t
    have hz : ∀ k, k ∉ V → (v + t • u) k = 0 := fun k hk => by
      have := humem.1 k hk
      simp [hv.1 k hk, hu, this]
    have := hmax _ hz
    have hL : (v + t • u) ⬝ᵥ (Q *ᵥ (v + t • u)) =
        c + 2 * t * (Q *ᵥ v) j + t ^ 2 * (u ⬝ᵥ (Q *ᵥ u)) := by
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, h1, h2, hc]
      ring
    have hR : ∑ k, (v + t • u) k ^ 2 = 1 + 2 * t * v j + t ^ 2 := by
      have : ∀ k, (v + t • u) k ^ 2 = v k ^ 2 + 2 * t * (v k * u k) + t ^ 2 * u k ^ 2 := by
        intro k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h3, hv.2, hu, humem.2, mul_one]
    rw [hL, hR] at this
    rw [ha, hb]; nlinarith
  have ha0 : a = 0 := by
    set d := |b| + 1 with hd
    have hdpos : 0 < d := by positivity
    have := key (a / d)
    have e : 2 * (a / d) * a + (a / d) ^ 2 * b = a ^ 2 * (2 * d + b) / d ^ 2 := by
      field_simp
    rw [e, div_le_iff₀ (by positivity), zero_mul] at this
    have h4 : 0 < 2 * d + b := by
      have := neg_abs_le b
      have := abs_nonneg b
      rw [hd]; linarith
    have h5 : a ^ 2 ≤ 0 := by
      by_contra h
      push Not at h
      exact absurd this (not_le.2 (mul_pos h h4))
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _))
  linarith

/-! ### The matrix `M` -/

open Classical in
/-- medium rows -/
noncomputable def med (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : Finset (Fin m) :=
  Finset.univ.filter (fun i => IsMedium A st i)

open Classical in
/-- large rows -/
noncomputable def lar (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : Finset (Fin m) :=
  Finset.univ.filter (fun i => IsLarge A st i)

lemma p_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (j : Fin n) :
    0 ≤ p A st i j := sq_nonneg _

lemma w_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (σ : Bool) :
    0 ≤ w A st i σ := by
  unfold w
  have : 0 ≤ st.r i ^ 4 := by positivity
  unfold K
  positivity

lemma eta_nonneg (k : ℕ) : 0 ≤ eta k := by unfold eta K; positivity

lemma eta_pos_of (V : Finset (Fin n)) (hV : V.Nonempty) : 0 < eta n := by
  obtain ⟨j, _⟩ := hV
  have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  unfold eta K; positivity

lemma W_apply (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    W A st j k = ∑ i ∈ med A st, ∑ σ : Bool, w A st i σ * (p A st i j * p A st i k) := by
  unfold W med
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]

lemma B_apply (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    B A st j k = (1 / K) * ∑ i ∈ lar A st, if j = k then p A st i j else 0 := by
  unfold B lar
  simp only [Matrix.smul_apply, Matrix.sum_apply, diagonal_apply, smul_eq_mul]

lemma M_apply (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    M A st j k = (W A st + B A st) j k + eta n * (oneV st j * oneV st k) := by
  unfold M
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]

lemma N_symm (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    (W A st + B A st) j k = (W A st + B A st) k j := by
  simp only [Matrix.add_apply, W_apply, B_apply]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : j = k
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]

lemma M_symm (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    M A st j k = M A st k j := by
  rw [M_apply, M_apply, N_symm, mul_comm (oneV st j)]

lemma N_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    0 ≤ (W A st + B A st) j k := by
  simp only [Matrix.add_apply, W_apply, B_apply]
  refine add_nonneg ?_ (mul_nonneg (by unfold K; norm_num) ?_)
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun σ _ =>
      mul_nonneg (w_nonneg ..) (mul_nonneg (p_nonneg ..) (p_nonneg ..))
  · refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    exacts [p_nonneg .., le_rfl]

lemma eta_le_M (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) {j k : Fin n} (hj : j ∈ st.V)
    (hk : k ∈ st.V) : eta n ≤ M A st j k := by
  rw [M_apply]
  have := N_nonneg A st j k
  simp only [oneV, if_pos hj, if_pos hk, mul_one]
  linarith

lemma dot_vecMulVec (a x : Fin n → ℝ) : x ⬝ᵥ (vecMulVec a a *ᵥ x) = (a ⬝ᵥ x) ^ 2 := by
  have : vecMulVec a a *ᵥ x = (a ⬝ᵥ x) • a := by
    funext j
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this, dotProduct_smul, smul_eq_mul, dotProduct_comm]; ring

lemma quad_W (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    x ⬝ᵥ (W A st *ᵥ x) = ∑ i ∈ med A st, ∑ σ : Bool, w A st i σ * (p A st i ⬝ᵥ x) ^ 2 := by
  unfold W med
  simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul,
    dot_vecMulVec]

lemma quad_B (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    x ⬝ᵥ (B A st *ᵥ x) = (1 / K) * ∑ i ∈ lar A st, ∑ j, p A st i j * x j ^ 2 := by
  unfold B lar
  simp only [smul_mulVec, dotProduct_smul, sum_mulVec, dotProduct_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma quad_M (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    x ⬝ᵥ (M A st *ᵥ x) =
      x ⬝ᵥ ((W A st + B A st) *ᵥ x) + eta n * (oneV st ⬝ᵥ x) ^ 2 := by
  unfold M
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, dot_vecMulVec, smul_eq_mul]

lemma quad_W_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (W A st *ᵥ x) := by
  rw [quad_W]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun σ _ =>
    mul_nonneg (w_nonneg ..) (sq_nonneg _)

lemma quad_B_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (B A st *ᵥ x) := by
  rw [quad_B]
  refine mul_nonneg (by unfold K; norm_num) ?_
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (p_nonneg ..) (sq_nonneg _)

lemma quad_M_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (M A st *ᵥ x) := by
  rw [quad_M, add_mulVec, dotProduct_add]
  have := quad_W_nonneg A st x
  have := quad_B_nonneg A st x
  have := mul_nonneg (eta_nonneg n) (sq_nonneg (oneV st ⬝ᵥ x))
  linarith

/-! ### `L` as the largest Rayleigh value -/

/-- `L` is attained at a nonnegative unit vector and bounds the Rayleigh quotient. -/
theorem exists_L_max (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty) :
    ∃ v ∈ sph st.V, (∀ j, 0 ≤ v j) ∧ v ⬝ᵥ (M A st *ᵥ v) = L A st ∧
      ∀ z : Fin n → ℝ, (∀ j, j ∉ st.V → z j = 0) →
        z ⬝ᵥ (M A st *ᵥ z) ≤ L A st * ∑ j, z j ^ 2 := by
  obtain ⟨v, hv, hv0, hmax⟩ := exists_max_nonneg (M A st) st.V hV
    (fun j hj k hk => le_trans (eta_nonneg n) (eta_le_M A st hj hk))
  have hL : L A st = v ⬝ᵥ (M A st *ᵥ v) := by
    unfold L
    rw [if_neg hV.ne_empty]
    refine IsGreatest.csSup_eq ⟨⟨v, hv.1, hv.2, rfl⟩, ?_⟩
    rintro ρ ⟨z, hz, hz1, rfl⟩
    have := hmax z hz
    rwa [hz1, mul_one] at this
  rw [hL]
  exact ⟨v, hv, hv0, rfl, hmax⟩

/-- Every vector supported on `V` has `zᵀMz ≤ L‖z‖²` (no nonemptiness needed). -/
theorem quad_le_L (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (z : Fin n → ℝ)
    (hz : ∀ j, j ∉ st.V → z j = 0) : z ⬝ᵥ (M A st *ᵥ z) ≤ L A st * ∑ j, z j ^ 2 := by
  rcases st.V.eq_empty_or_nonempty with h | h
  · have : z = 0 := funext fun j => hz j (by simp [h])
    simp [this]
  · obtain ⟨_, _, _, _, hmax⟩ := exists_L_max A st h
    exact hmax z hz

lemma L_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : 0 ≤ L A st := by
  rcases st.V.eq_empty_or_nonempty with h | h
  · simp [L, h]
  · obtain ⟨v, _, _, hv, _⟩ := exists_L_max A st h
    rw [← hv]; exact quad_M_nonneg ..

/-- The top eigenvector of Lemma 4.3: strictly positive on `V`. -/
theorem exists_top (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty) :
    ∃ v : Fin n → ℝ, (∀ j, j ∉ st.V → v j = 0) ∧ ∑ j, v j ^ 2 = 1 ∧
      (∀ j ∈ st.V, 0 < v j) ∧ (∀ j ∈ st.V, (M A st *ᵥ v) j = L A st * v j) := by
  obtain ⟨v, hv, hv0, hval, hmax⟩ := exists_L_max A st hV
  have heig := eigen_of_max (M A st) (M_symm A st) st.V v hv (L A st) hval hmax
  have heta := eta_pos_of st.V hV
  have hex : ∃ k ∈ st.V, 0 < v k := by
    by_contra h
    push Not at h
    have : ∀ k, v k = 0 := fun k => by
      by_cases hk : k ∈ st.V
      · exact le_antisymm (h k hk) (hv0 k)
      · exact hv.1 k hk
    have h1 := hv.2
    simp [this] at h1
  obtain ⟨k0, hk0, hpos⟩ := hex
  refine ⟨v, hv.1, hv.2, fun j hj => ?_, heig⟩
  have h1 : 0 < (M A st *ᵥ v) j := by
    simp only [mulVec, dotProduct]
    refine Finset.sum_pos' (fun k _ => ?_) ⟨k0, Finset.mem_univ _, ?_⟩
    · by_cases hk : k ∈ st.V
      · exact mul_nonneg (le_trans heta.le (eta_le_M A st hj hk)) (hv0 k)
      · simp [hv.1 k hk]
    · exact mul_pos (lt_of_lt_of_le heta (eta_le_M A st hj hk0)) hpos
  rw [heig j hj] at h1
  exact pos_of_mul_pos_right h1 (L_nonneg A st)

lemma dot_eig_supp (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (v z : Fin n → ℝ) (c : ℝ)
    (hz : ∀ j, j ∉ st.V → z j = 0) (hv : ∀ j ∈ st.V, (M A st *ᵥ v) j = c * v j) :
    z ⬝ᵥ (M A st *ᵥ v) = c * (z ⬝ᵥ v) := by
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ st.V
  · rw [hv j hj]; ring
  · simp [hz j hj]

lemma dot_M_comm (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x y : Fin n → ℝ) :
    x ⬝ᵥ (M A st *ᵥ y) = y ⬝ᵥ (M A st *ᵥ x) := by
  rw [dotProduct_mulVec, dotProduct_comm]
  congr 1
  funext k
  simp only [vecMul, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun l _ => by rw [M_symm A st l k, mul_comm]

/-- Any eigenvalue (on `V`) with an eigenvector strictly positive on `V` equals `L`. -/
theorem eq_L_of_pos_eigen (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty)
    (v : Fin n → ℝ) (c : ℝ) (hs : ∀ j, j ∉ st.V → v j = 0) (hpos : ∀ j ∈ st.V, 0 < v j)
    (hv : ∀ j ∈ st.V, (M A st *ᵥ v) j = c * v j) : c = L A st := by
  obtain ⟨t, hts, _, htpos, hteig⟩ := exists_top A st hV
  have h1 := dot_eig_supp A st v t c hts hv
  have h2 := dot_eig_supp A st t v (L A st) hs hteig
  rw [dot_M_comm, h2, dotProduct_comm v t] at h1
  have h3 : 0 < t ⬝ᵥ v := by
    obtain ⟨j0, hj0⟩ := hV
    refine Finset.sum_pos' (fun k _ => ?_) ⟨j0, Finset.mem_univ _, mul_pos (htpos _ hj0) (hpos _ hj0)⟩
    by_cases hk : k ∈ st.V
    · exact (mul_pos (htpos _ hk) (hpos _ hk)).le
    · simp [hts k hk]
  exact (mul_right_cancel₀ h3.ne' h1).symm

/-- The spectral gap of Lemma 4.3, for any top eigenvector which is positive on `V`. -/
theorem gap (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty)
    (v : Fin n → ℝ) (hs : ∀ j, j ∉ st.V → v j = 0) (hv1 : ∑ j, v j ^ 2 = 1)
    (hpos : ∀ j ∈ st.V, 0 < v j) (hv : ∀ j ∈ st.V, (M A st *ᵥ v) j = L A st * v j)
    (z : Fin n → ℝ) (hz : ∀ j, j ∉ st.V → z j = 0) (hzv : z ⬝ᵥ v = 0) :
    z ⬝ᵥ (M A st *ᵥ z) ≤ (L A st - eta n) * ∑ j, z j ^ 2 := by
  obtain ⟨v0, hv0, hv00, hmax⟩ := exists_max_nonneg (W A st + B A st) st.V hV
    (fun j _ k _ => N_nonneg A st j k)
  set lamN := v0 ⬝ᵥ ((W A st + B A st) *ᵥ v0) with hlam
  have hone : ∀ y : Fin n → ℝ, (∀ j, j ∉ st.V → y j = 0) → oneV st ⬝ᵥ y = ∑ j, y j := by
    intro y hy
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ st.V
    · simp [oneV, hj]
    · simp [oneV, hj, hy j hj]
  have hsum1 : 1 ≤ (∑ j, v0 j) ^ 2 := by
    rw [← hv0.2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => hv00 j
  have hLge : lamN + eta n ≤ L A st := by
    have h1 := quad_le_L A st v0 hv0.1
    rw [hv0.2, mul_one, quad_M, hone v0 hv0.1, ← hlam] at h1
    have := mul_le_mul_of_nonneg_left hsum1 (eta_nonneg n)
    linarith
  set a := ∑ j, z j with ha
  set b := -∑ j, v j with hb
  have hbne : b ≠ 0 := by
    obtain ⟨j0, hj0⟩ := hV
    have : 0 < ∑ j, v j := by
      refine Finset.sum_pos' (fun k _ => ?_) ⟨j0, Finset.mem_univ _, hpos _ hj0⟩
      by_cases hk : k ∈ st.V
      · exact (hpos _ hk).le
      · simp [hs k hk]
    rw [hb]; exact neg_ne_zero.2 this.ne'
  set y := a • v + b • z with hy
  have hys : ∀ j, j ∉ st.V → y j = 0 := fun j hj => by simp [hy, hs j hj, hz j hj]
  have hysum : ∑ j, y j = 0 := by
    simp only [hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← ha]
    rw [hb]; ring
  have h1 := hmax y hys
  have hyM : y ⬝ᵥ ((W A st + B A st) *ᵥ y) = y ⬝ᵥ (M A st *ᵥ y) := by
    rw [quad_M, hone y hys, hysum]; ring
  have hvv : v ⬝ᵥ (M A st *ᵥ v) = L A st := by
    rw [dot_eig_supp A st v v _ hs hv]
    have : v ⬝ᵥ v = 1 := by rw [← hv1]; simp only [dotProduct, sq]
    rw [this, mul_one]
  have hzMv : z ⬝ᵥ (M A st *ᵥ v) = 0 := by
    rw [dot_eig_supp A st v z _ hz hv, hzv, mul_zero]
  have hvMz : v ⬝ᵥ (M A st *ᵥ z) = 0 := by rw [dot_M_comm, hzMv]
  have hquad : y ⬝ᵥ (M A st *ᵥ y) = a ^ 2 * L A st + b ^ 2 * (z ⬝ᵥ (M A st *ᵥ z)) := by
    simp only [hy, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hvv, hzMv, hvMz]
    ring
  have hnorm : ∑ j, y j ^ 2 = a ^ 2 + b ^ 2 * ∑ j, z j ^ 2 := by
    have : ∀ k, y k ^ 2 = a ^ 2 * v k ^ 2 + 2 * a * b * (z k * v k) + b ^ 2 * z k ^ 2 := by
      intro k; simp only [hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ k, z k * v k) = 0 from hzv, hv1]; ring
  rw [hyM, hquad, hnorm] at h1
  have hZ : 0 ≤ ∑ j, z j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : b ^ 2 * (z ⬝ᵥ (M A st *ᵥ z)) ≤ b ^ 2 * (lamN * ∑ j, z j ^ 2) := by
    have : a ^ 2 * lamN ≤ a ^ 2 * L A st :=
      mul_le_mul_of_nonneg_left (by linarith [eta_nonneg n]) (sq_nonneg _)
    nlinarith
  have h3 := le_of_mul_le_mul_left h2 (by positivity)
  exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) hZ)

/-! ### Facts at a clean state -/

end VecBalPoly.Dev.Static

/-! ### Targets -/

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Classical

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

end
end

section
set_option autoImplicit false
set_option linter.all false

namespace VecBalPoly.Dev.Smooth

open Matrix VecBalPoly VecBalPoly.Dev.Static Filter Topology
open scoped ContDiff

variable {m n : ℕ}

/-! ### `max(t,0)^3` is `C²` -/

lemma hasDerivAt_max_pow (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0) ^ (k + 2)) ((k + 2 : ℕ) * (max x 0) ^ (k + 1)) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have e : (fun t : ℝ => (max t 0) ^ (k + 2)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with t ht
      rw [max_eq_right (le_of_lt ht), zero_pow (by lia)]
    rw [max_eq_right h.le, zero_pow (by lia : k + 1 ≠ 0), mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq e
  · subst h
    rw [max_self, zero_pow (by lia : k + 1 ≠ 0), mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, zero_pow (by lia : k + 2 ≠ 0), sub_zero, smul_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun t : ℝ => t ^ (k + 2)) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
      rw [one_mul, norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    · exact Asymptotics.isLittleO_pow_id (by lia)
  · have e : (fun t : ℝ => (max t 0) ^ (k + 2)) =ᶠ[𝓝 x] fun t => t ^ (k + 2) := by
      filter_upwards [Ioi_mem_nhds h] with t ht
      rw [max_eq_left (le_of_lt ht)]
    rw [max_eq_left h.le]
    exact (hasDerivAt_pow (k + 2) x).congr_of_eventuallyEq e

lemma deriv_max_pow (k : ℕ) :
    deriv (fun t : ℝ => (max t 0) ^ (k + 2)) = fun x => ((k + 2 : ℕ) : ℝ) * (max x 0) ^ (k + 1) :=
  funext fun x => (hasDerivAt_max_pow k x).deriv

lemma contDiff_one_max_sq : ContDiff ℝ 1 (fun t : ℝ => (max t 0) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_max_pow 0 x).differentiableAt, ?_⟩
  rw [deriv_max_pow 0]
  fun_prop

/-- `t ↦ max(t,0)³` is `C²`. -/
theorem contDiff_max_cube : ContDiff ℝ 2 (fun t : ℝ => (max t 0) ^ 3) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_max_pow 1 x).differentiableAt, by simp, ?_⟩
  rw [deriv_max_pow 1]
  exact contDiff_const.mul contDiff_one_max_sq

/-! ### Smoothness of the entries of `M` -/

lemma contDiff_apply_n (j : Fin n) : ContDiff ℝ ∞ (fun y : Fin n → ℝ => y j) :=
  contDiff_apply ℝ ℝ j

lemma contDiff_u (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (σ : Bool) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ => u A { st with x := y } i σ) := by
  have hd : ContDiff ℝ ∞ (fun y : Fin n → ℝ => st.c i + ∑ j ∈ st.T i, A i j * y j) :=
    contDiff_const.add (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply_n j))
  have hG : ContDiff ℝ ∞ (fun y : Fin n → ℝ => ∑ j ∈ st.T i, A i j ^ 2 * (1 - y j ^ 2)) :=
    ContDiff.sum fun j _ => contDiff_const.mul (contDiff_const.sub ((contDiff_apply_n j).pow 2))
  have := ((((contDiff_const (c := sgn σ)).mul hd).sub (contDiff_const (c := 2 * K ^ 3))).div_const
    (st.r i)).add (hG.div_const (2 * st.r i ^ 2))
  exact this.add (contDiff_const (c := 12 * K))

/-- Every entry of `M` is a smooth function of the coloring. -/
theorem contDiff_M (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ => M A { st with x := y } j k) := by
  have e : (fun y : Fin n → ℝ => M A { st with x := y } j k) = fun y =>
      (∑ i ∈ med A st, ∑ σ : Bool,
        K ^ 2 / (2 * st.r i ^ 4) * Real.exp (u A { st with x := y } i σ / (2 * K))
          * (p A st i j * p A st i k))
      + B A st j k + eta n * (oneV st j * oneV st k) := by
    funext y
    rw [M_apply, Matrix.add_apply, W_apply]
    rfl
  rw [e]
  refine ((ContDiff.sum fun i _ => ContDiff.sum fun σ _ => ?_).add contDiff_const).add
    contDiff_const
  exact (contDiff_const.mul (Real.contDiff_exp.comp
    ((contDiff_u A st i σ).div_const _))).mul contDiff_const

/-! ### The eigen-system and the inverse function theorem -/

/-- unknowns: coloring, vector, eigenvalue -/
abbrev E (n : ℕ) := (Fin n → ℝ) × ((Fin n → ℝ) × ℝ)

/-- the eigen-system `(y, v, l) ↦ (y, (M_V(y) v − l v ; v off V), ‖v‖²)` -/
noncomputable def sys (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (z : E n) : E n :=
  (z.1, fun j => if j ∈ st.V then
      (∑ k, M A { st with x := z.1 } j k * z.2.1 k) - z.2.2 * z.2.1 j else z.2.1 j,
    ∑ k, z.2.1 k ^ 2)

lemma contDiff_sys (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : ContDiff ℝ ∞ (sys A st) := by
  have hv : ∀ k : Fin n, ContDiff ℝ ∞ (fun z : E n => z.2.1 k) := fun k =>
    (contDiff_apply_n k).comp (contDiff_fst.comp contDiff_snd)
  refine contDiff_fst.prodMk (ContDiff.prodMk (contDiff_pi.2 fun j => ?_)
    (ContDiff.sum fun k _ => (hv k).pow 2))
  split_ifs
  · refine (ContDiff.sum fun k _ => ?_).sub ((contDiff_snd.comp contDiff_snd).mul (hv j))
    exact ((contDiff_M A st j k).comp contDiff_fst).mul (hv k)
  · exact hv j

lemma sys_fderiv_injective (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty)
    (v : Fin n → ℝ) (hs : ∀ j, j ∉ st.V → v j = 0) (hv1 : ∑ j, v j ^ 2 = 1)
    (hpos : ∀ j ∈ st.V, 0 < v j) (hv : ∀ j ∈ st.V, (M A st *ᵥ v) j = L A st * v j)
    (δ : E n) (hδ : fderiv ℝ (sys A st) (st.x, v, L A st) δ = 0) : δ = 0 := by
  set z0 : E n := (st.x, v, L A st) with hz0
  have hsys : HasFDerivAt (sys A st) (fderiv ℝ (sys A st) z0) z0 :=
    ((contDiff_sys A st).differentiable (by simp) z0).hasFDerivAt
  -- first component
  have h1 : δ.1 = 0 := by
    have h := hsys.fst
    have h' : HasFDerivAt (fun z : E n => (sys A st z).1)
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)) z0 := hasFDerivAt_fst
    have := congrArg (fun T : E n →L[ℝ] (Fin n → ℝ) => T δ) (h.unique h')
    simp only [ContinuousLinearMap.comp_apply, hδ, map_zero,
      ContinuousLinearMap.coe_fst'] at this
    exact this.symm
  obtain ⟨δy, dv, dl⟩ := δ
  simp only at h1
  subst h1
  -- derivative along the line
  have hline : HasDerivAt (fun t : ℝ => z0 + t • ((0 : Fin n → ℝ), dv, dl))
      ((0 : Fin n → ℝ), dv, dl) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (((0 : Fin n → ℝ), dv, dl) : E n)).const_add z0
  have hcomp : HasDerivAt (fun t : ℝ => sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))) 0 0 := by
    have h0 : z0 + (0 : ℝ) • (((0 : Fin n → ℝ), dv, dl) : E n) = z0 := by simp
    have := (h0.symm ▸ hsys : HasFDerivAt (sys A st) (fderiv ℝ (sys A st) z0)
      (z0 + (0 : ℝ) • (((0 : Fin n → ℝ), dv, dl) : E n))).comp_hasDerivAt (0 : ℝ) hline
    rw [hδ] at this
    exact this
  have hcomp2 := hcomp.hasFDerivAt.snd
  have hA : HasDerivAt (fun t : ℝ => (sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))).2.1) 0 0 := by
    have := hcomp2.fst.hasDerivAt
    simpa using this
  have hN : HasDerivAt (fun t : ℝ => (sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))).2.2) 0 0 := by
    have := hcomp2.snd.hasDerivAt
    simpa using this
  have hlin : ∀ (a b : ℝ), HasDerivAt (fun t : ℝ => a + t * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hx : ∀ t : ℝ, st.x + t • (0 : Fin n → ℝ) = st.x := fun t => by simp
  -- norm equation
  have hnorm : ∑ k, v k * dv k = 0 := by
    have h' : HasDerivAt (fun t : ℝ => ∑ k, (v k + t * dv k) ^ 2)
        (∑ k, 2 * (v k * dv k)) 0 := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have := (hlin (v k) (dv k)).fun_pow 2
      refine this.congr_deriv ?_
      simp; ring
    have := h'.unique hN
    rw [← Finset.mul_sum] at this
    linarith
  -- off `V`
  have hoff : ∀ j, j ∉ st.V → dv j = 0 := by
    intro j hj
    have h := hasDerivAt_pi.1 hA j
    have e : (fun t : ℝ => (sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))).2.1 j)
        = fun t => v j + t * dv j := by
      funext t
      simp [sys, hj, hz0]
    rw [e] at h
    exact (hlin (v j) (dv j)).unique h
  have hon : ∀ j ∈ st.V, (M A st *ᵥ dv) j - L A st * dv j = dl * v j := by
    intro j hj
    have h := hasDerivAt_pi.1 hA j
    have e : (fun t : ℝ => (sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))).2.1 j)
        = fun t => (∑ k, M A st j k * (v k + t * dv k))
            - (L A st + t * dl) * (v j + t * dv j) := by
      funext t
      simp only [sys, hz0, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, hx,
        if_pos hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [e] at h
    have h' : HasDerivAt (fun t : ℝ => (∑ k, M A st j k * (v k + t * dv k))
          - (L A st + t * dl) * (v j + t * dv j))
        ((∑ k, M A st j k * dv k) - (dl * v j + L A st * dv j)) 0 := by
      refine (HasDerivAt.fun_sum fun k _ => (hlin (v k) (dv k)).const_mul _).sub ?_
      exact ((hlin (L A st) dl).mul (hlin (v j) (dv j))).congr_deriv (by ring)
    have := h'.unique h
    rw [Pi.zero_apply] at this
    have e2 : (M A st *ᵥ dv) j = ∑ k, M A st j k * dv k := rfl
    rw [e2]; linarith
  have hdvv : dv ⬝ᵥ v = 0 := by
    rw [dotProduct_comm]; exact hnorm
  have hdl : dl = 0 := by
    have h1 : v ⬝ᵥ (M A st *ᵥ dv) = 0 := by
      rw [dot_M_comm, dot_eig_supp A st v dv _ hoff hv, hdvv, mul_zero]
    have h2 : v ⬝ᵥ (M A st *ᵥ dv) = ∑ j, (L A st * (v j * dv j) + dl * v j ^ 2) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ st.V
      · have := hon j hj
        rw [show (M A st *ᵥ dv) j = L A st * dv j + dl * v j by linarith]; ring
      · simp [hs j hj]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hnorm, hv1] at h2
    linarith
  have heig : ∀ j ∈ st.V, (M A st *ᵥ dv) j = L A st * dv j := fun j hj => by
    have := hon j hj
    rw [hdl, zero_mul] at this
    linarith
  have hg := gap A st hV v hs hv1 hpos hv dv hoff hdvv
  rw [dot_eig_supp A st dv dv _ hoff heig] at hg
  have hsq : dv ⬝ᵥ dv = ∑ j, dv j ^ 2 := by simp only [dotProduct, sq]
  rw [hsq] at hg
  have heta := eta_pos_of st.V hV
  have hZ : 0 ≤ ∑ j, dv j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hZ0 : ∑ j, dv j ^ 2 = 0 := by
    have : eta n * ∑ j, dv j ^ 2 ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right this heta) hZ
  have hdv : dv = 0 := by
    funext j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (dv k))).1 hZ0 j
      (Finset.mem_univ j)
    simpa using this
  rw [hdv, hdl]; rfl

/-- `L` is smooth in the coloring at the state's own coloring (nonempty active set). -/
theorem contDiffAt_L (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty) :
    ContDiffAt ℝ ∞ (fun y : Fin n → ℝ => L A { st with x := y }) st.x := by
  obtain ⟨v, hs, hv1, hpos, hv⟩ := exists_top A st hV
  set z0 : E n := (st.x, v, L A st) with hz0
  have hsys : HasFDerivAt (sys A st) (fderiv ℝ (sys A st) z0) z0 :=
    ((contDiff_sys A st).differentiable (by simp) z0).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ (sys A st) z0).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun δ hδ => ?_
    exact sys_fderiv_injective A st hV v hs hv1 hpos hv δ hδ
  set e : E n ≃L[ℝ] E n :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ (sys A st) z0).toLinearMap hinj).toContinuousLinearEquiv
    with he
  have hf' : HasFDerivAt (sys A st) (e : E n →L[ℝ] E n) z0 := by
    have : (e : E n →L[ℝ] E n) = fderiv ℝ (sys A st) z0 := by
      exact ContinuousLinearMap.coe_injective rfl
    rw [this]; exact hsys
  have hf : ContDiffAt ℝ ∞ (sys A st) z0 := (contDiff_sys A st).contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set g := hf.localInverse hf' hn with hg
  have hgs : ContDiffAt ℝ ∞ g (sys A st z0) := hf.to_localInverse hf' hn
  have hg0 : g (sys A st z0) = z0 := hf.localInverse_apply_image hf' hn
  have hright : ∀ᶠ w in 𝓝 (sys A st z0), sys A st (g w) = w :=
    (hf.hasStrictFDerivAt' hf' hn).eventually_right_inverse
  have hval : sys A st z0 = (st.x, (0 : Fin n → ℝ), (1 : ℝ)) := by
    refine Prod.ext rfl (Prod.ext (funext fun j => ?_) hv1)
    simp only [sys, hz0, Pi.zero_apply]
    split_ifs with hj
    · have e1 : (∑ k, M A st j k * v k) = (M A st *ᵥ v) j := rfl
      change (∑ k, M A st j k * v k) - L A st * v j = 0
      rw [e1, hv j hj, sub_self]
    · exact hs j hj
  set ι : (Fin n → ℝ) → E n := fun y => (y, (0 : Fin n → ℝ), (1 : ℝ)) with hι
  have hιs : ContDiff ℝ ∞ ι := contDiff_id.prodMk contDiff_const
  have hι0 : ι st.x = sys A st z0 := hval.symm
  have hcomp : ContDiffAt ℝ ∞ (fun y => g (ι y)) st.x :=
    ContDiffAt.comp (g := g) (f := ι) st.x (hι0 ▸ hgs) hιs.contDiffAt
  have hlam : ContDiffAt ℝ ∞ (fun y => (g (ι y)).2.2) st.x := hcomp.snd.snd
  refine hlam.congr_of_eventuallyEq ?_
  have hT : Tendsto ι (𝓝 st.x) (𝓝 (sys A st z0)) := by
    rw [← hι0]; exact hιs.continuous.tendsto _
  have h1 : ∀ᶠ y in 𝓝 st.x, sys A st (g (ι y)) = ι y := hT.eventually hright
  have h2 : ∀ᶠ y in 𝓝 st.x, ∀ j ∈ st.V, 0 < (g (ι y)).2.1 j := by
    have hc : ContinuousAt (fun y => g (ι y)) st.x := hcomp.continuousAt
    have hx0 : g (ι st.x) = z0 := by rw [hι0, hg0]
    rw [eventually_all_finset]
    intro j hj
    have hcj : ContinuousAt (fun y => (g (ι y)).2.1 j) st.x :=
      (continuous_apply j).continuousAt.comp hc.snd.fst
    refine hcj.eventually_const_lt ?_
    show 0 < (g (ι st.x)).2.1 j
    rw [hx0]; exact hpos j hj
  filter_upwards [h1, h2] with y hy1 hy2
  set zz := g (ι y) with hzz
  have hy : zz.1 = y := congrArg Prod.fst hy1
  have heq : ∀ j, (sys A st zz).2.1 j = 0 := fun j => by rw [hy1]; rfl
  have hsupp : ∀ j, j ∉ st.V → zz.2.1 j = 0 := fun j hj => by
    have := heq j
    simpa [sys, hj] using this
  have heig : ∀ j ∈ st.V, (M A { st with x := y } *ᵥ zz.2.1) j = zz.2.2 * zz.2.1 j := by
    intro j hj
    have := heq j
    simp only [sys, if_pos hj, hy] at this
    exact sub_eq_zero.1 this
  exact (eq_L_of_pos_eigen A { st with x := y } hV zz.2.1 zz.2.2 hsupp hy2 heig).symm

/-- `L` is a smooth function of the coloring, for every state (`V, Tᵢ, cᵢ, rᵢ` fixed). -/
theorem contDiff_L_all (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ => L A { st with x := y }) := by
  rcases st.V.eq_empty_or_nonempty with h | h
  · have : (fun y : Fin n → ℝ => L A { st with x := y }) = fun _ => 0 := by
      funext y; simp [L, h]
    rw [this]; exact contDiff_const
  · rw [contDiff_iff_contDiffAt]
    intro y
    exact contDiffAt_L A { st with x := y } h

/-- `Φ(y) = max(L(y) − 1, 0)³ − η‖y‖²` is `C²` (every state). -/
theorem contDiff_phiAt (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) :
    ContDiff ℝ 2 (phiAt A st) := by
  have hL : ContDiff ℝ 2 (fun y : Fin n → ℝ => L A { st with x := y }) :=
    (contDiff_L_all A st).of_le (WithTop.coe_le_coe.2 le_top)
  have h1 := contDiff_max_cube.comp (hL.sub (contDiff_const (c := (1 : ℝ))))
  have h2 : ContDiff ℝ 2 (fun y : Fin n → ℝ => eta n * ∑ j, y j ^ 2) :=
    contDiff_const.mul (ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).pow 2)
  exact h1.sub h2

end VecBalPoly.Dev.Smooth
end

section
set_option autoImplicit false
set_option linter.all false

/-! The mathematics of Appendix D.3: an orthogonal basis without square roots, the projector, the
matrix `Q`, and the guarantees of the direction. -/

namespace VecBalPoly.Dev.L21

open Matrix Finset VecBalPoly

/-! ### Gram–Schmidt without square roots, on `ℕ`-indexed vectors -/

noncomputable def dot (n : ℕ) (a b : ℕ → ℝ) : ℝ := ∑ j ∈ range n, a j * b j

noncomputable def gstep (n : ℕ) (w b : ℕ → ℝ) : ℕ → ℝ :=
  fun j => w j - dot n w b / dot n b b * b j

/-- `w` after removing the components along the rows `B 0, …, B (l-1)`, one at a time. -/
noncomputable def gsIn (n : ℕ) (B : ℕ → ℕ → ℝ) (w : ℕ → ℝ) : ℕ → (ℕ → ℝ)
  | 0 => w
  | l + 1 => gstep n (gsIn n B w l) (B l)

/-- The rows after the first `K` of them have been processed in place. -/
noncomputable def gsOut (n : ℕ) (e : ℕ → ℕ → ℝ) : ℕ → (ℕ → ℕ → ℝ)
  | 0 => e
  | K + 1 => Function.update (gsOut n e K) K (gsIn n (gsOut n e K) (gsOut n e K K) K)

noncomputable def basis (n : ℕ) (e : ℕ → ℕ → ℝ) (k : ℕ) : ℕ → ℝ := gsOut n e (k + 1) k

lemma gsOut_ge (n : ℕ) (e : ℕ → ℕ → ℝ) (K k : ℕ) (h : K ≤ k) : gsOut n e K k = e k := by
  induction K with
  | zero => rfl
  | succ K ih =>
      simp only [gsOut]
      rw [Function.update_of_ne (by omega), ih (by omega)]

lemma gsOut_lt (n : ℕ) (e : ℕ → ℕ → ℝ) (K k : ℕ) (h : k < K) : gsOut n e K k = basis n e k := by
  induction K with
  | zero => omega
  | succ K ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h1 | h1
      · simp only [gsOut]
        rw [Function.update_of_ne (by omega), ih h1]
      · subst h1; rfl

lemma gsIn_congr (n : ℕ) (B B' : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (l : ℕ) (h : ∀ i < l, B i = B' i) :
    gsIn n B w l = gsIn n B' w l := by
  induction l with
  | zero => rfl
  | succ l ih =>
      simp only [gsIn]
      rw [ih (fun i hi => h i (by omega)), h l (by omega)]

lemma basis_eq (n : ℕ) (e : ℕ → ℕ → ℝ) (k : ℕ) : basis n e k = gsIn n (basis n e) (e k) k := by
  conv_lhs => unfold basis
  simp only [gsOut, Function.update_self]
  rw [gsOut_ge n e k k le_rfl]
  exact gsIn_congr n _ _ _ _ (fun i hi => gsOut_lt n e k i hi)

lemma dot_comm (n : ℕ) (a b : ℕ → ℝ) : dot n a b = dot n b a :=
  sum_congr rfl fun _ _ => mul_comm _ _

lemma dot_gstep (n : ℕ) (w b v : ℕ → ℝ) :
    dot n (gstep n w b) v = dot n w v - dot n w b / dot n b b * dot n b v := by
  have key : ∀ c : ℝ, ∑ j ∈ range n, (w j - c * b j) * v j
      = (∑ j ∈ range n, w j * v j) - c * ∑ j ∈ range n, b j * v j := by
    intro c
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  exact key _

lemma zero_of_dot_self (n : ℕ) (b : ℕ → ℝ) (h : dot n b b = 0) (v : ℕ → ℝ) : dot n b v = 0 := by
  have := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (b j))).1 h
  refine sum_eq_zero fun j hj => ?_
  rw [mul_self_eq_zero.1 (this j hj), zero_mul]

lemma div_cancel' (n : ℕ) (b : ℕ → ℝ) (v : ℕ → ℝ) :
    dot n b v / dot n b b * dot n b b = dot n b v := by
  by_cases h : dot n b b = 0
  · rw [h, mul_zero, zero_of_dot_self n b h]
  · exact div_mul_cancel₀ _ h

variable (n : ℕ) (e : ℕ → ℕ → ℝ)

lemma orth_aux (B : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (k : ℕ)
    (hB : ∀ i < k, ∀ j < k, i ≠ j → dot n (B i) (B j) = 0) :
    ∀ L ≤ k, ∀ j < L, dot n (gsIn n B w L) (B j) = 0 := by
  intro L
  induction L with
  | zero => intro _ j hj; omega
  | succ L ih =>
      intro hL j hj
      simp only [gsIn]
      rw [dot_gstep]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
      · rw [ih (by omega) j h, hB L (by omega) j (by omega) (by omega)]; ring
      · subst h
        rw [dot_comm n (gsIn n B w j) (B j), div_cancel', sub_self]

lemma orth (k i : ℕ) (hi : i < k) : dot n (basis n e k) (basis n e i) = 0 := by
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    rw [basis_eq n e k]
    refine orth_aux n (basis n e) (e k) k (fun a ha b hb hab => ?_) k le_rfl i hi
    rcases lt_or_gt_of_ne hab with h | h
    · rw [dot_comm]; exact ih b hb a h
    · exact ih a ha b h

lemma orth' (i j : ℕ) (h : i ≠ j) : dot n (basis n e i) (basis n e j) = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [dot_comm]; exact orth n e j i h
  · exact orth n e i j h

lemma span_basis (u : ℕ → ℝ) (N : ℕ) (h : ∀ k < N, dot n (e k) u = 0) :
    ∀ k < N, dot n (basis n e k) u = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rw [basis_eq n e k]
    have : ∀ L ≤ k, dot n (gsIn n (basis n e) (e k) L) u = 0 := by
      intro L
      induction L with
      | zero => intro _; exact h k hk
      | succ L ih2 =>
          intro hL
          simp only [gsIn]
          rw [dot_gstep, ih2 (by omega), ih L (by omega) (by omega)]; ring
    exact this k le_rfl

lemma span_e (v : ℕ → ℝ) (N : ℕ) (h : ∀ k < N, dot n (basis n e k) v = 0) :
    ∀ k < N, dot n (e k) v = 0 := by
  intro k hk
  have : ∀ L ≤ k, dot n (gsIn n (basis n e) (e k) L) v = dot n (e k) v := by
    intro L
    induction L with
    | zero => intro _; rfl
    | succ L ih =>
        intro hL
        simp only [gsIn]
        rw [dot_gstep, ih (by omega), h L (by omega)]; ring
  rw [← this k le_rfl, ← basis_eq]
  exact h k hk

noncomputable def Pm (N : ℕ) (j l : ℕ) : ℝ :=
  (if j = l then 1 else 0)
    - ∑ k ∈ range N, basis n e k j * basis n e k l / dot n (basis n e k) (basis n e k)

noncomputable def Pv (N : ℕ) (v : ℕ → ℝ) : ℕ → ℝ := fun j => ∑ l ∈ range n, Pm n e N j l * v l

lemma Pm_symm (N j l : ℕ) : Pm n e N j l = Pm n e N l j := by
  unfold Pm
  congr 1
  · simp only [eq_comm]
  · exact sum_congr rfl fun k _ => by rw [mul_comm]

lemma Pv_eq (N : ℕ) (v : ℕ → ℝ) (j : ℕ) (hj : j < n) :
    Pv n e N v j = v j - ∑ k ∈ range N,
      basis n e k j * (dot n (basis n e k) v / dot n (basis n e k) (basis n e k)) := by
  unfold Pv Pm
  simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq, if_pos (mem_range.2 hj)]
  congr 1
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  conv_rhs => rw [show dot n (basis n e k) v = ∑ l ∈ range n, basis n e k l * v l from rfl]
  rw [sum_div, mul_sum]
  exact sum_congr rfl fun l _ => by ring

lemma basis_Pv (N : ℕ) (v : ℕ → ℝ) (i : ℕ) (hi : i < N) :
    dot n (basis n e i) (Pv n e N v) = 0 := by
  have h1 : dot n (basis n e i) (Pv n e N v) = dot n (basis n e i) v - ∑ k ∈ range N,
      dot n (basis n e i) (basis n e k)
        * (dot n (basis n e k) v / dot n (basis n e k) (basis n e k)) := by
    unfold dot
    have : ∀ j ∈ range n, basis n e i j * Pv n e N v j = basis n e i j * v j - ∑ k ∈ range N,
        basis n e i j * basis n e k j * (dot n (basis n e k) v
          / dot n (basis n e k) (basis n e k)) := by
      intro j hj
      rw [Pv_eq n e N v j (mem_range.1 hj), mul_sub, mul_sum]
      congr 1
      exact sum_congr rfl fun k _ => by ring
    rw [sum_congr rfl this, sum_sub_distrib]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
    rfl
  rw [h1, sum_eq_single i]
  · rw [mul_comm, div_cancel', sub_self]
  · intro k _ hk
    rw [orth' n e i k hk.symm, zero_mul]
  · intro h
    exact absurd (mem_range.2 hi) h

lemma e_Pv (N : ℕ) (v : ℕ → ℝ) (k : ℕ) (hk : k < N) : dot n (e k) (Pv n e N v) = 0 :=
  span_e n e _ N (fun i hi => basis_Pv n e N v i hi) k hk

lemma Pv_fix (N : ℕ) (u : ℕ → ℝ) (h : ∀ k < N, dot n (e k) u = 0) (j : ℕ) (hj : j < n) :
    Pv n e N u j = u j := by
  rw [Pv_eq n e N u j hj, sum_eq_zero, sub_zero]
  intro k hk
  rw [span_basis n e u N h k (mem_range.1 hk), zero_div, mul_zero]

/-- `zᵀ(I − P)z ≥ 0`. -/
lemma quad_Pv_le (N : ℕ) (z : ℕ → ℝ) : dot n z (Pv n e N z) ≤ dot n z z := by
  have h1 : dot n z (Pv n e N z) = dot n z z - ∑ k ∈ range N,
      dot n (basis n e k) z ^ 2 / dot n (basis n e k) (basis n e k) := by
    unfold dot
    have : ∀ j ∈ range n, z j * Pv n e N z j = z j * z j - ∑ k ∈ range N,
        basis n e k j * z j * (dot n (basis n e k) z / dot n (basis n e k) (basis n e k)) := by
      intro j hj
      rw [Pv_eq n e N z j (mem_range.1 hj), mul_sub, mul_sum]
      congr 1
      exact sum_congr rfl fun k _ => by ring
    rw [sum_congr rfl this, sum_sub_distrib]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_mul, pow_two, mul_div_assoc]
    rfl
  rw [h1]
  have : 0 ≤ ∑ k ∈ range N,
      dot n (basis n e k) z ^ 2 / dot n (basis n e k) (basis n e k) :=
    sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => mul_self_nonneg _)
  linarith

/-! ### The rows of `E` -/

variable {m : ℕ} {n}

noncomputable def ext (f : Fin n → ℝ) (j : ℕ) : ℝ := if h : j < n then f ⟨j, h⟩ else 0

@[simp] lemma ext_fin (f : Fin n → ℝ) (j : Fin n) : ext f j = f j := by
  simp [ext, j.isLt]

lemma dot_ext (a b : Fin n → ℝ) : dot n (ext a) (ext b) = a ⬝ᵥ b := by
  unfold dot dotProduct
  rw [← Fin.sum_univ_eq_sum_range (fun j => ext a j * ext b j) n]
  simp

open Classical in
noncomputable def rowL (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) : Fin n → ℝ :=
  fun j => if IsLarge A st i then VecBalPoly.b A st i j else 0

open Classical in
noncomputable def rowU (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (σ : Bool) :
    Fin n → ℝ :=
  fun j => if IsMedium A st i ∧ -1 ≤ u A st i σ then gradU A st i σ j else 0

noncomputable def rowg (st : St m n) (g : Fin n → ℝ) : Fin n → ℝ :=
  fun j => if j ∈ st.V then g j else 0

noncomputable def rowE (st : St m n) (i : Fin n) : Fin n → ℝ :=
  fun j => if j = i then (if i ∈ st.V then 0 else 1) else 0

noncomputable def erow (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (g : Fin n → ℝ) (k : ℕ) :
    ℕ → ℝ :=
  if h : k < m then ext (rowL A st ⟨k, h⟩)
  else if h2 : k - m < m then ext (rowU A st ⟨k - m, h2⟩ true)
  else if h3 : k - (m + m) < m then ext (rowU A st ⟨k - (m + m), h3⟩ false)
  else if k = 3 * m then ext (rowg st g)
  else if h4 : k - (3 * m + 1) < n then ext (rowE st ⟨k - (3 * m + 1), h4⟩)
  else 0

variable (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (g : Fin n → ℝ)

lemma erow_L (i : Fin m) : erow A st g i.val = ext (rowL A st i) := by
  unfold erow; rw [dif_pos i.isLt]

lemma erow_t (i : Fin m) : erow A st g (m + i.val) = ext (rowU A st i true) := by
  have := i.isLt
  unfold erow
  rw [dif_neg (by omega), dif_pos (show m + i.val - m < m by omega)]
  congr 3
  omega

lemma erow_f (i : Fin m) : erow A st g (m + m + i.val) = ext (rowU A st i false) := by
  have := i.isLt
  unfold erow
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (show m + m + i.val - (m + m) < m by omega)]
  congr 3
  omega

lemma erow_g : erow A st g (3 * m) = ext (rowg st g) := by
  unfold erow
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_pos rfl]

lemma erow_E (i : Fin n) : erow A st g (3 * m + 1 + i.val) = ext (rowE st i) := by
  have := i.isLt
  unfold erow
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_neg (by omega),
    dif_pos (show 3 * m + 1 + i.val - (3 * m + 1) < n by omega)]
  congr 2
  apply Fin.ext
  show 3 * m + 1 + i.val - (3 * m + 1) = i.val
  omega

/-! ### The matrices -/

noncomputable def Pmat : Matrix (Fin n) (Fin n) ℝ :=
  fun j l => Pm n (erow A st g) (3 * m + 1 + n) j l

noncomputable def vind (st : St m n) (j : Fin n) : ℝ := if j ∈ st.V then 1 else 0

variable (H : Matrix (Fin n) (Fin n) ℝ)

noncomputable def Hp : Matrix (Fin n) (Fin n) ℝ :=
  fun j l => H j l * vind st j * vind st l + (if j = l then eta n else 0)

noncomputable def Qm : Matrix (Fin n) (Fin n) ℝ :=
  Pmat A st g * (Hp st H * Pmat A st g) + 1 - Pmat A st g

lemma Pmat_symm : (Pmat A st g).transpose = Pmat A st g := by
  ext j l; exact Pm_symm _ _ _ _ _

lemma Pmat_ext (z : Fin n → ℝ) (j : Fin n) :
    (Pmat A st g *ᵥ z) j = Pv n (erow A st g) (3 * m + 1 + n) (ext z) j := by
  unfold Pv
  rw [← Fin.sum_univ_eq_sum_range
    (fun l => Pm n (erow A st g) (3 * m + 1 + n) j l * ext z l) n]
  simp only [ext_fin]
  rfl

lemma ext_Pmat (z : Fin n → ℝ) (j : ℕ) (hj : j < n) :
    ext (Pmat A st g *ᵥ z) j = Pv n (erow A st g) (3 * m + 1 + n) (ext z) j := by
  have := Pmat_ext A st g z ⟨j, hj⟩
  simpa [ext, hj] using this

lemma row_Pmat (z : Fin n → ℝ) (k : ℕ) (hk : k < 3 * m + 1 + n) (r : Fin n → ℝ)
    (hr : erow A st g k = ext r) : r ⬝ᵥ (Pmat A st g *ᵥ z) = 0 := by
  rw [← dot_ext, ← hr]
  have := e_Pv n (erow A st g) (3 * m + 1 + n) (ext z) k hk
  rw [← this]
  exact sum_congr rfl fun j hj => by rw [ext_Pmat A st g z j (mem_range.1 hj)]

lemma Pmat_fix (z : Fin n → ℝ) (h : ∀ k < 3 * m + 1 + n, dot n (erow A st g k) (ext z) = 0) :
    Pmat A st g *ᵥ z = z := by
  funext j
  rw [Pmat_ext, Pv_fix n _ _ _ h j j.isLt, ext_fin]

lemma Pmat_quad_le (z : Fin n → ℝ) : z ⬝ᵥ (Pmat A st g *ᵥ z) ≤ z ⬝ᵥ z := by
  have := quad_Pv_le n (erow A st g) (3 * m + 1 + n) (ext z)
  rw [← dot_ext z z, ← dot_ext]
  refine le_trans (le_of_eq ?_) this
  exact sum_congr rfl fun j hj => by rw [ext_Pmat A st g z j (mem_range.1 hj)]

lemma Qm_quad (z : Fin n → ℝ) :
    z ⬝ᵥ (Qm A st g H *ᵥ z) = (Pmat A st g *ᵥ z) ⬝ᵥ (Hp st H *ᵥ (Pmat A st g *ᵥ z))
      + (z ⬝ᵥ z - z ⬝ᵥ (Pmat A st g *ᵥ z)) := by
  unfold Qm
  rw [sub_mulVec, add_mulVec, one_mulVec, dotProduct_sub, dotProduct_add, ← mulVec_mulVec,
    ← mulVec_mulVec]
  have : z ⬝ᵥ (Pmat A st g *ᵥ (Hp st H *ᵥ (Pmat A st g *ᵥ z)))
      = (Pmat A st g *ᵥ z) ⬝ᵥ (Hp st H *ᵥ (Pmat A st g *ᵥ z)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, Pmat_symm]
  rw [this]; ring

lemma Qm_symm (hsym : ∀ j ∈ st.V, ∀ k ∈ st.V, H j k = H k j) : (Qm A st g H).IsSymm := by
  have hH : (Hp st H).transpose = Hp st H := by
    ext j l
    simp only [transpose_apply, Hp]
    congr 1
    · unfold vind
      by_cases hj : j ∈ st.V
      · by_cases hl : l ∈ st.V
        · rw [hsym l hl j hj]; ring
        · simp [hl]
      · simp [hj]
    · simp only [eq_comm]
  unfold Matrix.IsSymm Qm
  rw [transpose_sub, transpose_add, transpose_mul, transpose_mul, hH, Pmat_symm,
    transpose_one, Matrix.mul_assoc]

lemma neg_eig (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsSymm) (v : Fin n → ℝ)
    (hv : v ⬝ᵥ (Q *ᵥ v) < 0) :
    ∃ μ : ℝ, μ < 0 ∧ Module.End.HasEigenvalue (Matrix.toLin' Q) μ := by
  have hh : Q.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    exact hQ
  have : ∃ i, hh.eigenvalues i < 0 := by
    by_contra hc
    push Not at hc
    have hp := (hh.posSemidef_iff_eigenvalues_nonneg).2 (fun i => hc i)
    have := hp.dotProduct_mulVec_nonneg v
    rw [star_trivial] at this
    linarith
  obtain ⟨i, hi⟩ := this
  refine ⟨_, hi, ?_⟩
  refine Module.End.hasEigenvalue_of_hasEigenvector
    (x := (hh.eigenvectorBasis i : Fin n → ℝ)) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact hh.mulVec_eigenvectorBasis i
  · intro h0
    have h1 := hh.eigenvectorBasis.orthonormal.ne_zero i
    apply h1
    ext j
    exact congrFun h0 j

/-! ### Derivatives of `Φ` on vectors supported on `V` -/

lemma sum_single (h : Fin n → ℝ) : h = ∑ j, h j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
  conv_lhs => rw [← Finset.univ_sum_single h]
  refine sum_congr rfl fun j _ => ?_
  rw [← Pi.single_smul, smul_eq_mul, mul_one]

lemma clm_sum (f : (Fin n → ℝ) →L[ℝ] ℝ) (h : Fin n → ℝ) :
    f h = ∑ j, h j * f (Pi.single j 1) := by
  conv_lhs => rw [sum_single h]
  rw [map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]

lemma sum_supp (V : Finset (Fin n)) (h f : Fin n → ℝ) (hh : ∀ j, j ∉ V → h j = 0) :
    ∑ j, h j * f j = ∑ j ∈ V, h j * f j :=
  (sum_subset (subset_univ V) (fun j _ hj => by rw [hh j hj, zero_mul])).symm

lemma dPhi_eq (h : Fin n → ℝ) (hh : ∀ j, j ∉ st.V → h j = 0) :
    dPhi A st h = ∑ j ∈ st.V, gradPhi A st j * h j := by
  unfold dPhi
  rw [clm_sum, sum_supp st.V h _ hh]
  refine sum_congr rfl fun j hj => ?_
  unfold gradPhi dPhi
  rw [if_pos hj, mul_comm]

lemma d2Phi_eq (h : Fin n → ℝ) (hh : ∀ j, j ∉ st.V → h j = 0) :
    d2Phi A st h = ∑ j ∈ st.V, h j * (hessPhi A st *ᵥ h) j := by
  have c2 := VecBalPoly.Dev.Smooth.contDiff_phiAt A st
  have hd : ∀ k : Fin n, DifferentiableAt ℝ
      (fun y => fderiv ℝ (phiAt A st) y (Pi.single k 1)) st.x := fun k => by
    have : ContDiff ℝ 1 (fun y => fderiv ℝ (phiAt A st) y (Pi.single k 1)) :=
      (c2.fderiv_right (by norm_num)).clm_apply contDiff_const
    exact this.differentiable (by norm_num) _
  have e : (fun y => fderiv ℝ (phiAt A st) y h)
      = fun y => ∑ k, h k * fderiv ℝ (phiAt A st) y (Pi.single k 1) := by
    funext y; exact clm_sum _ _
  have e2 : fderiv ℝ (fun y => ∑ k, h k * fderiv ℝ (phiAt A st) y (Pi.single k 1)) st.x h
      = ∑ k, h k * fderiv ℝ (fun y => fderiv ℝ (phiAt A st) y (Pi.single k 1)) st.x h := by
    rw [fderiv_fun_sum (fun k _ => (hd k).const_mul (h k)),
      ContinuousLinearMap.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [fderiv_const_mul (hd k)]
    rfl
  unfold d2Phi
  rw [e, e2]
  have e3 : ∀ k, fderiv ℝ (fun y => fderiv ℝ (phiAt A st) y (Pi.single k 1)) st.x h
      = ∑ j, h j * fderiv ℝ (fun y => fderiv ℝ (phiAt A st) y (Pi.single k 1)) st.x
          (Pi.single j 1) := fun k => clm_sum _ _
  simp only [e3, mul_sum]
  rw [sum_comm, ← sum_subset (subset_univ st.V) (fun j _ hj => by
    refine sum_eq_zero fun k _ => ?_
    rw [hh j hj]; ring)]
  refine sum_congr rfl fun j hj => ?_
  unfold mulVec dotProduct
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  show h k * (h j * fderiv ℝ (fun y => fderiv ℝ (phiAt A st) y (Pi.single k 1)) st.x
      (Pi.single j 1)) = h j * (hessPhi A st j k * h k)
  by_cases hk : k ∈ st.V
  · have : hessPhi A st j k
        = fderiv ℝ (fun y => fderiv ℝ (phiAt A st) y (Pi.single k 1)) st.x (Pi.single j 1) :=
      if_pos ⟨hj, hk⟩
    rw [this]; ring
  · rw [hh k hk]; ring

lemma cs (V : Finset (Fin n)) (a h : Fin n → ℝ) (ε ρ : ℝ) (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (ha : Real.sqrt (∑ j ∈ V, a j ^ 2) ≤ ε) (hh : ∑ j, h j ^ 2 ≤ ρ ^ 2) :
    |∑ j ∈ V, a j * h j| ≤ ε * ρ := by
  have h1 := sum_mul_sq_le_sq_mul_sq V a h
  have h2 : ∑ j ∈ V, a j ^ 2 ≤ ε ^ 2 := (Real.sqrt_le_left hε).1 ha
  have h3 : ∑ j ∈ V, h j ^ 2 ≤ ρ ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ V) (fun _ _ _ => sq_nonneg _)).trans hh
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hε hρ)
  rw [mul_pow]
  exact h1.trans (mul_le_mul h2 h3 (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

/-! ### The constants -/

lemma eps_facts (hn : 17 ≤ n) : 0 < epsA n ∧ epsA n < 1 ∧ epsA n ≤ eta n / 4 ∧ 0 < eta n ∧
    epsA n = 1 / (17592186044416 * (n : ℝ) ^ 4) := by
  have hn' : (17 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have e1 : eta n = 1 / (16 * (n : ℝ)) := by unfold eta K; rfl
  have e2 : epsA n = 1 / (17592186044416 * (n : ℝ) ^ 4) := by
    unfold epsA tau eta K Hc
    field_simp
    ring
  have h4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have h5 : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  refine ⟨by rw [e2]; positivity, ?_, ?_, by rw [e1]; positivity, e2⟩
  · rw [e2, div_lt_one (by positivity)]
    linarith
  · rw [e2, e1, div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    linarith

/-! ### The guarantees -/

/-- The approximation guarantees of Lemma D.1 (with `ε = epsA n`). -/
structure Approx : Prop where
  sym : ∀ j ∈ st.V, ∀ k ∈ st.V, H j k = H k j
  grad : Real.sqrt (∑ j ∈ st.V, (g j - gradPhi A st j) ^ 2) ≤ epsA n
  hess : ∀ h : Fin n → ℝ, (∀ j, j ∉ st.V → h j = 0) →
    Real.sqrt (∑ j ∈ st.V, ((H - hessPhi A st) *ᵥ h) j ^ 2)
      ≤ epsA n * Real.sqrt (∑ j, h j ^ 2)

lemma Hp_quad (h : Fin n → ℝ) (hh : ∀ j, j ∉ st.V → h j = 0) :
    h ⬝ᵥ (Hp st H *ᵥ h) = (∑ j ∈ st.V, h j * (H *ᵥ h) j) + eta n * ∑ j, h j ^ 2 := by
  have v : ∀ j, vind st j * h j = h j := fun j => by
    unfold vind
    by_cases hj : j ∈ st.V
    · rw [if_pos hj, one_mul]
    · rw [hh j hj, mul_zero]
  have e : ∀ j, (Hp st H *ᵥ h) j = vind st j * (H *ᵥ h) j + eta n * h j := fun j => by
    unfold mulVec dotProduct Hp
    simp only [add_mul, sum_add_distrib, ite_mul, zero_mul]
    rw [sum_ite_eq, if_pos (mem_univ _), mul_sum]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    conv_rhs => rw [← v l]
    ring
  rw [← sum_supp st.V h _ hh]
  unfold dotProduct
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [e]
  linear_combination ((H *ᵥ h) j) * v j

lemma hess_close (hn : 17 ≤ n) (ha : Approx A st g H) (h : Fin n → ℝ)
    (hh : ∀ j, j ∉ st.V → h j = 0) :
    |d2Phi A st h - ∑ j ∈ st.V, h j * (H *ᵥ h) j| ≤ epsA n * ∑ j, h j ^ 2 := by
  have hε := (eps_facts hn).1.le
  set S := ∑ j, h j ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have h1 := cs st.V (fun j => ((H - hessPhi A st) *ᵥ h) j) h (epsA n * Real.sqrt S)
    (Real.sqrt S) (mul_nonneg hε (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _) (ha.hess h hh)
    (by rw [Real.sq_sqrt hS0])
  rw [mul_assoc, Real.mul_self_sqrt hS0] at h1
  rw [d2Phi_eq A st h hh, abs_sub_comm, ← sum_sub_distrib]
  refine le_trans (le_of_eq (congrArg _ (sum_congr rfl fun j _ => ?_))) h1
  rw [sub_mulVec, Pi.sub_apply]; ring

theorem good_dir (hn : 17 ≤ n) (hcl : IsClean A st) (hcard : K < (st.V.card : ℝ))
    (hL : L A st ≤ 2) (ha : Approx A st g H) :
    (Qm A st g H).IsSymm ∧
    (∃ μ : ℝ, μ < 0 ∧ Module.End.HasEigenvalue (Matrix.toLin' (Qm A st g H)) μ) ∧
    ∀ z : Fin n → ℝ, z ⬝ᵥ (Qm A st g H *ᵥ z) < 0 →
      (Pmat A st g *ᵥ z) ≠ 0 ∧
      ∀ (h : Fin n → ℝ) (c : ℝ), 0 < c → (∀ j, h j = c * (Pmat A st g *ᵥ z) j) →
        1 / 4 ≤ ∑ j, h j ^ 2 → ∑ j, h j ^ 2 ≤ 1 → GoodDir A st h := by
  obtain ⟨hε, hε1, hε4, hη, _⟩ := eps_facts hn
  have hsym := Qm_symm A st g H ha.sym
  refine ⟨hsym, ?_, fun z hz => ?_⟩
  · -- the existence of negative curvature
    obtain ⟨v, vsupp, vunit, vg, vlarge, vbar, vd2⟩ :=
      VecBalPoly.proposition_4_5 m n A st hcl hcard hL (rowg st g)
    have vE : ∀ k < 3 * m + 1 + n, dot n (erow A st g k) (ext v) = 0 := by
      intro k hk
      unfold erow
      split_ifs with h1 h2 h3 h4 h5
      · rw [dot_ext]
        unfold rowL
        by_cases hl : IsLarge A st ⟨k, h1⟩
        · simp only [if_pos hl]
          exact vlarge _ hl
        · simp only [if_neg hl]
          exact zero_dotProduct v
      · rw [dot_ext]
        unfold rowU
        by_cases hl : IsMedium A st ⟨k - m, h2⟩ ∧ -1 ≤ u A st ⟨k - m, h2⟩ true
        · simp only [if_pos hl]
          exact vbar _ _ hl.1 hl.2
        · simp only [if_neg hl]
          exact zero_dotProduct v
      · rw [dot_ext]
        unfold rowU
        by_cases hl : IsMedium A st ⟨k - (m + m), h3⟩ ∧ -1 ≤ u A st ⟨k - (m + m), h3⟩ false
        · simp only [if_pos hl]
          exact vbar _ _ hl.1 hl.2
        · simp only [if_neg hl]
          exact zero_dotProduct v
      · rw [dot_ext]; exact vg
      · rw [dot_ext]
        refine sum_eq_zero fun j _ => ?_
        unfold rowE
        by_cases hj : j = ⟨k - (3 * m + 1), h5⟩
        · rw [if_pos hj]
          by_cases hv : (⟨k - (3 * m + 1), h5⟩ : Fin n) ∈ st.V
          · rw [if_pos hv, zero_mul]
          · rw [hj, vsupp _ hv, mul_zero]
        · rw [if_neg hj, zero_mul]
      · simp [dot]
    refine neg_eig _ hsym v ?_
    rw [Qm_quad, Pmat_fix A st g v vE, sub_self, add_zero, Hp_quad st H v vsupp, vunit, mul_one]
    have := abs_le.1 (hess_close A st g H hn ha v vsupp)
    rw [vunit, mul_one] at this
    linarith [this.1]
  · set h0 := Pmat A st g *ᵥ z with hh0
    have hrow : ∀ k < 3 * m + 1 + n, ∀ r : Fin n → ℝ, erow A st g k = ext r → r ⬝ᵥ h0 = 0 :=
      fun k hk r hr => row_Pmat A st g z k hk r hr
    have supp : ∀ j, j ∉ st.V → h0 j = 0 := by
      intro j hj
      have := hrow (3 * m + 1 + j.val) (by omega) _ (erow_E A st g j)
      unfold dotProduct rowE at this
      simp only [ite_mul, zero_mul] at this
      rw [sum_ite_eq' univ j, if_pos (mem_univ _), if_neg hj, one_mul] at this
      exact this
    have neg : h0 ⬝ᵥ (Hp st H *ᵥ h0) < 0 := by
      have h1 := Qm_quad A st g H z
      have h2 := Pmat_quad_le A st g z
      rw [← hh0] at h1 h2
      linarith
    have ne0 : h0 ≠ 0 := by
      intro e
      rw [e] at neg
      simp at neg
    refine ⟨ne0, fun h c hc hh hlo hhi => ?_⟩
    have hhe : h = c • h0 := funext fun j => by rw [hh j]; rfl
    have hsupp : ∀ j, j ∉ st.V → h j = 0 := fun j hj => by rw [hh j, supp j hj, mul_zero]
    have orthr : ∀ k < 3 * m + 1 + n, ∀ r : Fin n → ℝ, erow A st g k = ext r → r ⬝ᵥ h = 0 :=
      fun k hk r hr => by rw [hhe, dotProduct_smul, hrow k hk r hr, smul_zero]
    have negh : h ⬝ᵥ (Hp st H *ᵥ h) < 0 := by
      rw [hhe, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hc neg)
    set S := ∑ j, h j ^ 2 with hS
    have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨hsupp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hl
      have key : rowL A st i ⬝ᵥ h = 0 := orthr i.val (by omega) _ (erow_L A st g i)
      rw [← key]
      unfold dotProduct rowL
      simp only [if_pos hl]
      rw [← sum_subset (subset_univ (st.T i)) (fun j _ hj => by simp [VecBalPoly.b, hj])]
      exact sum_congr rfl fun j hj => by simp [VecBalPoly.b, hj]
    · intro i σ hmd hu
      have key : rowU A st i σ ⬝ᵥ h = 0 := by
        have := i.isLt
        cases σ
        · exact orthr (m + m + i.val) (by omega) _ (erow_f A st g i)
        · exact orthr (m + i.val) (by omega) _ (erow_t A st g i)
      have e : rowU A st i σ = gradU A st i σ := funext fun j => by
        unfold rowU; rw [if_pos ⟨hmd, hu⟩]
      rwa [e] at key
    · refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq (by norm_num)) hlo)
    · rw [Real.sqrt_le_left zero_le_one, one_pow]; exact hhi
    · have h1 := orthr (3 * m) (by omega) _ (erow_g A st g)
      have h2 : ∑ j ∈ st.V, g j * h j = 0 := by
        rw [← h1]
        unfold dotProduct rowg
        rw [← sum_subset (subset_univ st.V) (fun j _ hj => by rw [if_neg hj, zero_mul])]
        exact sum_congr rfl fun j hj => by rw [if_pos hj]
      have h3 := cs st.V (fun j => g j - gradPhi A st j) h (epsA n) 1 hε.le zero_le_one ha.grad
        (by rw [one_pow]; exact hhi)
      have h4 : ∑ j ∈ st.V, (g j - gradPhi A st j) * h j = - dPhi A st h := by
        rw [dPhi_eq A st h hsupp]
        simp only [sub_mul, sum_sub_distrib, h2, zero_sub]
      rw [h4, abs_neg, mul_one] at h3
      exact h3
    · have h1 := abs_le.1 (hess_close A st g H hn ha h hsupp)
      rw [Hp_quad st H h hsupp, ← hS] at negh
      rw [← hS] at h1
      have h5 : epsA n * S ≤ eta n / 4 * S := mul_le_mul_of_nonneg_right hε4 hS0
      have h6 : eta n * (1 / 4) ≤ eta n * S := mul_le_mul_of_nonneg_left hlo hη.le
      linarith [h1.2]

/-! ### No rows: the derivatives are explicit -/

lemma L_const (A : Matrix (Fin 0) (Fin n) ℝ) (st : St 0 n) (y : Fin n → ℝ) :
    L A { st with x := y } = L A st := by
  have e : M A { st with x := y } = M A st := by
    unfold M W B
    simp only [univ_eq_empty, filter_empty, sum_empty]
    rfl
  unfold L
  rw [e]

lemma L_le_one (A : Matrix (Fin 0) (Fin n) ℝ) (st : St 0 n) (hn : 17 ≤ n) : L A st ≤ 1 := by
  unfold L
  split_ifs
  · exact zero_le_one
  refine Real.sSup_le ?_ zero_le_one
  rintro ρ ⟨v, _, hv, rfl⟩
  have e : M A st = eta n • vecMulVec (oneV st) (oneV st) := by
    unfold M W B
    simp
  have q : v ⬝ᵥ (M A st *ᵥ v) = eta n * (oneV st ⬝ᵥ v) ^ 2 := by
    rw [e, smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    have : vecMulVec (oneV st) (oneV st) *ᵥ v = (oneV st ⬝ᵥ v) • oneV st := by
      funext j
      simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
      exact sum_congr rfl fun k _ => by ring
    rw [this, dotProduct_smul, smul_eq_mul, dotProduct_comm v, pow_two]
  rw [q]
  have h1 := sum_mul_sq_le_sq_mul_sq univ (oneV st) v
  have h2 : ∑ j, oneV st j ^ 2 ≤ n := by
    have : ∀ j ∈ (univ : Finset (Fin n)), oneV st j ^ 2 ≤ 1 := fun j _ => by
      unfold oneV; split_ifs <;> norm_num
    refine (sum_le_sum this).trans (le_of_eq ?_)
    simp
  rw [hv, mul_one] at h1
  have h3 : (oneV st ⬝ᵥ v) ^ 2 ≤ n := h1.trans h2
  have hn0 : (0 : ℝ) < n := by
    have : (17 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have e1 : eta n = 1 / (16 * (n : ℝ)) := by unfold eta K; rfl
  rw [e1, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
  linarith

lemma approx_zero (A : Matrix (Fin 0) (Fin n) ℝ) (st : St 0 n) (hn : 17 ≤ n) :
    Approx A st (fun j => -2 * eta n * st.x j)
      (Matrix.of fun j k : Fin n => if j = k then -2 * eta n else 0) := by
  have hε := (eps_facts hn).1.le
  have hphi : phiAt A st = fun y => -(eta n) * ∑ j, y j ^ 2 := by
    funext y
    unfold phiAt Phi
    rw [L_const, max_eq_right (by linarith [L_le_one A st hn])]
    ring
  have d1 : ∀ y h : Fin n → ℝ, fderiv ℝ (phiAt A st) y h = ∑ j, -2 * eta n * y j * h j := by
    intro y h
    have hd : HasFDerivAt (phiAt A st)
        (-(eta n) • ∑ j : Fin n, (2 * y j) • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin n => ℝ) j) y := by
      rw [hphi]
      refine HasFDerivAt.const_mul ?_ _
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have := (hasFDerivAt_apply (𝕜 := ℝ) j y).pow 2
      refine this.congr_fderiv ?_
      simp
    rw [hd.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have grad : ∀ j ∈ st.V, gradPhi A st j = -2 * eta n * st.x j := by
    intro j hj
    unfold gradPhi dPhi
    rw [if_pos hj, d1]
    simp [Pi.single_apply]
  have hess : ∀ j ∈ st.V, ∀ k ∈ st.V, hessPhi A st j k = if j = k then -2 * eta n else 0 := by
    intro j hj k hk
    unfold hessPhi
    rw [if_pos ⟨hj, hk⟩]
    have e : (fun y => fderiv ℝ (phiAt A st) y (Pi.single k 1))
        = fun y => -2 * eta n * y k := by
      funext y
      rw [d1]
      simp [Pi.single_apply]
    rw [e]
    have hd : HasFDerivAt (fun y : Fin n → ℝ => -2 * eta n * y k)
        ((-2 * eta n) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k) st.x :=
      (hasFDerivAt_apply (𝕜 := ℝ) k st.x).const_mul _
    rw [hd.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Pi.single_apply]
    by_cases h : j = k
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
  refine ⟨fun j _ k _ => by simp only [Matrix.of_apply, eq_comm], ?_, fun h hh => ?_⟩
  · rw [sum_eq_zero (fun j hj => by rw [grad j hj]; ring), Real.sqrt_zero]
    exact hε
  · rw [sum_eq_zero, Real.sqrt_zero]
    · exact mul_nonneg hε (Real.sqrt_nonneg _)
    intro j hj
    have : ((Matrix.of (fun j k : Fin n => if j = k then -2 * eta n else 0)
        - hessPhi A st) *ᵥ h) j = 0 := by
      unfold mulVec dotProduct
      refine sum_eq_zero fun k _ => ?_
      show ((Matrix.of (fun j k : Fin n => if j = k then -2 * eta n else 0)
        - hessPhi A st) j k) * h k = 0
      by_cases hk : k ∈ st.V
      · rw [Matrix.sub_apply, Matrix.of_apply, hess j hj k hk, sub_self, zero_mul]
      · rw [hh k hk, mul_zero]
    rw [this]; ring

end VecBalPoly.Dev.L21
end

section
set_option autoImplicit false
set_option linter.all false

/-! The two programs run in the third virtual memory: `g1` forms `P` and `Q`, `g2` computes the
direction from `z`. -/

namespace VecBalPoly.Dev.L21

open VecBalPoly VecBalPoly.Dev.RAM VecBalPoly.Dev.D1P MatMulTimeLP Finset Matrix

variable {m n : ℕ}

/-! ### Addresses -/

def bx (m n : ℕ) : ℕ := 102 + m * n
def bV (m n : ℕ) : ℕ := bx m n + n
def bT (m n : ℕ) : ℕ := bV m n + n
def bc (m n : ℕ) : ℕ := bT m n + m * n
def br (m n : ℕ) : ℕ := bc m n + m
def bg (m n : ℕ) : ℕ := br m n + m + 1
def bH (m n : ℕ) : ℕ := bg m n + n
def bQ (m n : ℕ) : ℕ := bH m n + n * n
def bz (m n : ℕ) : ℕ := bQ m n + n * n
def bh (m n : ℕ) : ℕ := bz m n + n
def bE (m n : ℕ) : ℕ := bh m n + n
def rows (m n : ℕ) : ℕ := 3 * m + 1 + n
def bN (m n : ℕ) : ℕ := bE m n + rows m n * n
def bP (m n : ℕ) : ℕ := bN m n + rows m n
def bM (m n : ℕ) : ℕ := bP m n + n * n

lemma bases (m n : ℕ) : 102 ≤ bx m n ∧ bx m n ≤ bV m n ∧ bV m n ≤ bT m n ∧ bT m n ≤ bc m n ∧
    bc m n ≤ br m n ∧ br m n < bg m n ∧ bg m n ≤ bH m n ∧ bH m n ≤ bQ m n ∧
    bQ m n ≤ bz m n ∧ bz m n ≤ bh m n ∧ bh m n ≤ bE m n ∧ bE m n ≤ bN m n ∧
    bN m n ≤ bP m n ∧ bP m n ≤ bM m n := by
  unfold bM bP bN bE bh bz bQ bH bg br bc bT bV bx; omega

lemma cell_lt' {a b i j : ℕ} (hi : i < a) (hj : j < b) : i * b + j < a * b := by
  have : (i + 1) * b ≤ a * b := Nat.mul_le_mul_right _ hi
  have e : (i + 1) * b = i * b + b := by ring
  omega

lemma cell_inj' {w i j i' j' : ℕ} (hj : j < w) (hj' : j' < w) (h : i * w + j = i' * w + j') :
    i = i' ∧ j = j' := by
  have hw : 0 < w := by omega
  have d : ∀ a b, b < w → (a * w + b) / w = a := fun a b hb => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hb, Nat.zero_add]
  have e1 : i = i' := by rw [← d i j hj, h, d i' j' hj']
  subst e1
  exact ⟨rfl, by omega⟩

/-! ### The invariants -/

/-- The index registers set up by `g1`. -/
structure Idx (m n : ℕ) (N : ℕ → ℕ) : Prop where
  i0 : N 0 = 0
  i1 : N 1 = 1
  i2 : N 2 = m
  i3 : N 3 = n
  i10 : N 10 = 102
  i11 : N 11 = bx m n
  i12 : N 12 = bV m n
  i13 : N 13 = bT m n
  i14 : N 14 = bc m n
  i15 : N 15 = br m n
  i16 : N 16 = bg m n
  i17 : N 17 = bH m n
  i18 : N 18 = bQ m n
  i19 : N 19 = bz m n
  i20 : N 20 = bh m n
  i21 : N 21 = bE m n
  i22 : N 22 = bN m n
  i23 : N 23 = rows m n
  i24 : N 24 = bP m n
  i25 : N 25 = bM m n
  i26 : N 26 = m + m
  i27 : N 27 = 3 * m
  i28 : N 28 = 3 * m + 1

lemma Idx.congr {N N' : ℕ → ℕ} (h : Idx m n N) (e : ∀ x < 30, N' x = N x) : Idx m n N' := by
  obtain ⟨a, b, c, d, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16,
    f17, f18, f19⟩ := h
  constructor <;> rw [e _ (by decide)] <;> assumption

structure Const (n : ℕ) (R : ℕ → ℝ) : Prop where
  c0 : R 10 = 0
  c1 : R 11 = 1
  cm1 : R 12 = -1
  c256 : R 13 = 256
  c8192 : R 14 = 8192
  c192 : R 15 = 192
  ceta : R 16 = eta n
  c2 : R 17 = 2
  cm2eta : R 18 = -2 * eta n

structure Inp3 (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (R : ℕ → ℝ) : Prop where
  a : ∀ (i : Fin m) (j : Fin n), R (102 + i * n + j) = A i j
  x : ∀ j : Fin n, R (bx m n + j) = st.x j
  V : ∀ j : Fin n, R (bV m n + j) = vind st j
  T : ∀ (i : Fin m) (j : Fin n), R (bT m n + i * n + j) = if j ∈ st.T i then 1 else 0
  c : ∀ i : Fin m, R (bc m n + i) = st.c i
  r : ∀ i : Fin m, R (br m n + i) = st.r i

structure Base (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (R : ℕ → ℝ) : Prop where
  inp : Inp3 A st R
  con : Const n R

variable {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n}

lemma Base.congr {R R' : ℕ → ℝ} (h : Base A st R)
    (e : ∀ a, (10 ≤ a ∧ a < 20) ∨ (102 ≤ a ∧ a < bg m n) → R' a = R a) : Base A st R' := by
  obtain ⟨⟨ha, hx, hV, hT, hc, hr⟩, ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩⟩ := h
  have bs := bases m n
  have inp : ∀ a, 102 ≤ a → a < bg m n → R' a = R a := fun a x y => e a (Or.inr ⟨x, y⟩)
  have glo : ∀ a, 10 ≤ a → a < 20 → R' a = R a := fun a x y => e a (Or.inl ⟨x, y⟩)
  refine ⟨⟨fun i j => ?_, fun j => ?_, fun j => ?_, fun i j => ?_, fun i => ?_, fun i => ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have := cell_lt' i.isLt j.isLt
    rw [inp _ (by omega) (by unfold bg br bc bT bV bx; omega), ha]
  · have := j.isLt
    rw [inp _ (by omega) (by unfold bg br bc bT bV; omega), hx]
  · have := j.isLt
    rw [inp _ (by omega) (by unfold bg br bc bT; omega), hV]
  · have := cell_lt' i.isLt j.isLt
    rw [inp _ (by omega) (by unfold bg br bc; omega), hT]
  · have := i.isLt
    rw [inp _ (by omega) (by unfold bg br; omega), hc]
  · have := i.isLt
    rw [inp _ (by omega) (by unfold bg; omega), hr]
  all_goals rw [glo _ (by decide) (by decide)]; assumption

/-- Registers which the loops may clobber. -/
abbrev Reg (a : ℕ) : Prop := 20 ≤ a ∧ a < 100

/-! ### Loop rules -/

/-- A counting loop whose iteration `i` rewrites the cells `t i j`, `j < L`. -/
theorem H_mapRow {c bnd K L r : ℕ} {body : Stmt} (t : ℕ → ℕ → ℕ) (val : ℕ → ℕ → ℝ)
    (hc : 1 < c) (hb : bnd < c) (m0 : Mem) (h0 : m0.N 0 = 0) (h1 : m0.N 1 = 1)
    (hK : m0.N bnd = K)
    (tinj : ∀ i < K, ∀ j < L, ∀ i' < K, ∀ j' < L, t i j = t i' j' → i = i')
    (tW : ∀ i < K, ∀ j < L, ¬ Reg (t i j))
    (hbody : ∀ i, i < K → ∀ m1 : Mem, m1.N c = i → (∀ x < c, m1.N x = m0.N x) →
      (∀ a, ¬ Reg a → (∀ i' < i, ∀ j < L, a ≠ t i' j) → m1.R a = m0.R a) →
      H body m1 (fun m2 => (∀ j < L, m2.R (t i j) = val i j) ∧
        (∀ a, ¬ Reg a → (∀ j < L, a ≠ t i j) → m2.R a = m1.R a) ∧ ∀ x ≤ c, m2.N x = m1.N x) r) :
    H (forN c bnd body) m0 (fun m' => (∀ i < K, ∀ j < L, m'.R (t i j) = val i j) ∧
      (∀ a, ¬ Reg a → (∀ i < K, ∀ j < L, a ≠ t i j) → m'.R a = m0.R a) ∧
      ∀ x < c, m'.N x = m0.N x) (K * r) := by
  refine (H_forR (fun k R => (∀ i < k, ∀ j < L, R (t i j) = val i j) ∧
    (∀ a, ¬ Reg a → (∀ i < k, ∀ j < L, a ≠ t i j) → R a = m0.R a)) hc hb m0 h0 h1 hK
    ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl⟩ (fun i hi m1 hJ hck hN => ?_)).mono
    (fun m' h => ⟨h.1.1, h.1.2, h.2⟩) le_rfl
  obtain ⟨J1, J2⟩ := hJ
  refine (hbody i hi m1 hck hN J2).mono (fun m2 h => ?_) le_rfl
  obtain ⟨e1, e2, e3⟩ := h
  refine ⟨⟨fun i' hi' j hj => ?_, fun a ha hne => ?_⟩, e3⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
    · rw [e2 _ (tW i' (h.trans hi) j hj) (fun j' hj' e => ?_), J1 i' h j hj]
      have := tinj i' (h.trans hi) j hj i hi j' hj' e
      omega
    · subst h; exact e1 j hj
  · rw [e2 a ha (fun j hj => hne i (Nat.lt_succ_self _) j hj)]
    exact J2 a ha (fun i' hi' j hj => hne i' (Nat.lt_succ_of_lt hi') j hj)

/-- An accumulation loop. -/
theorem H_sum {c bnd K r : ℕ} {body : Stmt} (acc : ℕ) (hacc : Reg acc) (f : ℕ → ℝ)
    (hc : 1 < c) (hb : bnd < c) (m0 : Mem) (h0 : m0.N 0 = 0) (h1 : m0.N 1 = 1)
    (hK : m0.N bnd = K) (hz : m0.R acc = 0)
    (hbody : ∀ i, i < K → ∀ m1 : Mem, m1.N c = i → (∀ x < c, m1.N x = m0.N x) →
      (∀ a, ¬ Reg a → m1.R a = m0.R a) →
      H body m1 (fun m2 => m2.R acc = m1.R acc + f i ∧
        (∀ a, ¬ Reg a → m2.R a = m1.R a) ∧ ∀ x ≤ c, m2.N x = m1.N x) r) :
    H (forN c bnd body) m0 (fun m' => m'.R acc = ∑ i ∈ range K, f i ∧
      (∀ a, ¬ Reg a → m'.R a = m0.R a) ∧ ∀ x < c, m'.N x = m0.N x) (K * r) := by
  refine (H_forR (fun k R => R acc = ∑ i ∈ range k, f i ∧ (∀ a, ¬ Reg a → R a = m0.R a))
    hc hb m0 h0 h1 hK ⟨by simpa using hz, fun _ _ => rfl⟩ (fun i hi m1 hJ hck hN => ?_)).mono
    (fun m' h => ⟨h.1.1, h.1.2, h.2⟩) le_rfl
  obtain ⟨J1, J2⟩ := hJ
  refine (hbody i hi m1 hck hN J2).mono (fun m2 h => ?_) le_rfl
  obtain ⟨e1, e2, e3⟩ := h
  exact ⟨⟨by rw [e1, J1, sum_range_succ], fun a ha => by rw [e2 a ha, J2 a ha]⟩, e3⟩

/-! ### Setup -/

def idxS : Stmt :=
  .seq (mulN 4 2 3 40) (.seq (mulN 5 3 3 40)
  (.seq (RAM.block [.nconst 10 102, .nadd 11 10 4, .nadd 12 11 3, .nadd 13 12 3, .nadd 14 13 4,
    .nadd 15 14 2, .nadd 6 15 2, .nadd 16 6 1, .nadd 17 16 3, .nadd 18 17 5, .nadd 19 18 5,
    .nadd 20 19 3, .nadd 21 20 3, .nadd 26 2 2, .nadd 27 26 2, .nadd 28 27 1, .nadd 23 28 3])
  (.seq (mulN 7 23 3 40) (RAM.block [.nadd 22 21 7, .nadd 24 22 23, .nadd 25 24 5]))))

def conS : Stmt :=
  RAM.block [.rconst 10 0, .rconst 11 1, .rconst 12 (-1), .rconst 13 256, .rconst 14 8192,
    .rconst 15 192, .rconst 17 2, .nconst 31 101, .rload 20 31, .rconst 19 16, .rmul 19 19 20,
    .rdiv 16 11 19, .rmul 18 17 16, .rsub 18 10 18]

lemma H_mulN {d a b c : ℕ} (m0 : Mem) (hz : m0.N 0 = 0) (ho : m0.N 1 = 1)
    (hd : d ≠ 0 ∧ d ≠ 1 ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c)
    (hc : c ≠ 0 ∧ c ≠ 1 ∧ c ≠ a ∧ c ≠ b) :
    H (mulN d a b c) m0 (fun m' => m'.R = m0.R ∧ m'.N d = m0.N a * m0.N b ∧
      ∀ x, x ≠ d → x ≠ c → m'.N x = m0.N x) 0 := by
  obtain ⟨m1, t, k, he, _, hk, h⟩ := Hoare.mulN (d := d) (a := a) (b := b) (c := c) m0 hz ho hd hc
  refine ⟨m1, t, k, he, hk, ?_, ?_, fun x x1 x2 => ?_⟩
  · rw [h]; rfl
  · rw [h]; simp [Mem.setN, Function.update_apply, hd.2.2.2.2]
  · rw [h]; simp [Mem.setN, Function.update_apply, x1, x2]

lemma idxS_spec (m n : ℕ) (m0 : Mem) (z : m0.N 0 = 0) (o : m0.N 1 = 1) (hm : m0.N 2 = m)
    (hn : m0.N 3 = n) : H idxS m0 (fun m' => Idx m n m'.N ∧ m'.R = m0.R) 0 := by
  have h1 := H_mulN (d := 4) (a := 2) (b := 3) (c := 40) m0 z o (by decide) (by decide)
  refine (H.seq (r2 := 0) h1 (fun m1 ⟨R1, v1, f1⟩ => ?_)).mono (fun _ h => h) (by decide)
  have z1 : m1.N 0 = 0 := by rw [f1 0 (by decide) (by decide), z]
  have o1 : m1.N 1 = 1 := by rw [f1 1 (by decide) (by decide), o]
  have h2 := H_mulN (d := 5) (a := 3) (b := 3) (c := 40) m1 z1 o1 (by decide) (by decide)
  refine (H.seq (r2 := 0) h2 (fun m2 ⟨R2, v2, f2⟩ => ?_)).mono (fun _ h => h) (by decide)
  have a0 : m2.N 0 = 0 := by rw [f2 0 (by decide) (by decide), z1]
  have a1 : m2.N 1 = 1 := by rw [f2 1 (by decide) (by decide), o1]
  have a2 : m2.N 2 = m := by
    rw [f2 2 (by decide) (by decide), f1 2 (by decide) (by decide), hm]
  have a3 : m2.N 3 = n := by
    rw [f2 3 (by decide) (by decide), f1 3 (by decide) (by decide), hn]
  have a4 : m2.N 4 = m * n := by rw [f2 4 (by decide) (by decide), v1, hm, hn]
  have a5 : m2.N 5 = n * n := by rw [v2, f1 3 (by decide) (by decide), hn]
  have R12 : m2.R = m0.R := by rw [R2, R1]
  have h3 : H (RAM.block [.nconst 10 102, .nadd 11 10 4, .nadd 12 11 3, .nadd 13 12 3,
      .nadd 14 13 4, .nadd 15 14 2, .nadd 6 15 2, .nadd 16 6 1, .nadd 17 16 3, .nadd 18 17 5,
      .nadd 19 18 5, .nadd 20 19 3, .nadd 21 20 3, .nadd 26 2 2, .nadd 27 26 2, .nadd 28 27 1,
      .nadd 23 28 3]) m2 (fun m3 => m3.R = m0.R ∧ m3.N 0 = 0 ∧ m3.N 1 = 1 ∧ m3.N 2 = m ∧
        m3.N 3 = n ∧ m3.N 5 = n * n ∧ m3.N 10 = 102 ∧ m3.N 11 = bx m n ∧ m3.N 12 = bV m n ∧
        m3.N 13 = bT m n ∧ m3.N 14 = bc m n ∧ m3.N 15 = br m n ∧ m3.N 16 = bg m n ∧
        m3.N 17 = bH m n ∧ m3.N 18 = bQ m n ∧ m3.N 19 = bz m n ∧ m3.N 20 = bh m n ∧
        m3.N 21 = bE m n ∧ m3.N 23 = rows m n ∧ m3.N 26 = m + m ∧ m3.N 27 = 3 * m ∧
        m3.N 28 = 3 * m + 1) 0 := by
    apply H.block
    simp only [effs, List.foldl, Op.eff]
    refine ⟨R12, ?_⟩
    simp only [Function.update_apply, Nat.reduceEqDiff, ite_true, ite_false, if_true, if_false,
      a0, a1, a2, a3, a4, a5, bE, bh, bz, bQ, bH, bg, br, bc, bT, bV, bx, rows, true_and]
    omega
  refine (H.seq (r2 := 0) h3 (fun m3 h => ?_)).mono (fun _ h => h) (by decide)
  obtain ⟨R3, c0, c1, c2, c3, c5, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21,
    c23, c26, c27, c28⟩ := h
  have h4 := H_mulN (d := 7) (a := 23) (b := 3) (c := 40) m3 c0 c1 (by decide) (by decide)
  refine (H.seq (r2 := 0) h4 (fun m4 ⟨R4, v4, f4⟩ => ?_)).mono (fun _ h => h) (by decide)
  rw [c23, c3] at v4
  apply H.block
  simp only [effs, List.foldl, Op.eff]
  have k : ∀ x, x ≠ 7 → x ≠ 40 → x ≠ 22 → x ≠ 24 → x ≠ 25 →
      Function.update (Function.update (Function.update m4.N 22 (m4.N 21 + m4.N 7)) 24
        (Function.update m4.N 22 (m4.N 21 + m4.N 7) 22
          + Function.update m4.N 22 (m4.N 21 + m4.N 7) 23)) 25
        (Function.update (Function.update m4.N 22 (m4.N 21 + m4.N 7)) 24
          (Function.update m4.N 22 (m4.N 21 + m4.N 7) 22
            + Function.update m4.N 22 (m4.N 21 + m4.N 7) 23) 24
          + Function.update (Function.update m4.N 22 (m4.N 21 + m4.N 7)) 24
            (Function.update m4.N 22 (m4.N 21 + m4.N 7) 22
              + Function.update m4.N 22 (m4.N 21 + m4.N 7) 23) 5) x = m3.N x := by
    intro x x1 x2 x3 x4 x5
    rw [Function.update_of_ne x5, Function.update_of_ne x4, Function.update_of_ne x3, f4 x x1 x2]
  have e21 : m4.N 21 = bE m n := by rw [f4 21 (by decide) (by decide), c21]
  have e23 : m4.N 23 = rows m n := by rw [f4 23 (by decide) (by decide), c23]
  have e5 : m4.N 5 = n * n := by rw [f4 5 (by decide) (by decide), c5]
  refine ⟨?_, by rw [R4, R3]⟩
  constructor
  all_goals first
    | (rw [k _ (by decide) (by decide) (by decide) (by decide) (by decide)]; assumption)
    | (simp [Function.update_apply, v4, e21, e23, e5, bM, bP, bN])

lemma conS_spec (n : ℕ) (m0 : Mem) (hR : m0.R 101 = n) :
    H conS m0 (fun m' => Const n m'.R ∧ (∀ a, ¬ (10 ≤ a ∧ a < 21) → m'.R a = m0.R a) ∧
      ∀ x < 30, m'.N x = m0.N x) 4 := by
  refine (H.block (Q := fun m' => Const n m'.R ∧
      (∀ a, ¬ (10 ≤ a ∧ a < 21) → m'.R a = m0.R a) ∧ ∀ x < 30, m'.N x = m0.N x) ?_).mono
    (fun _ h => h) (by simp [costs, Op.cost])
  simp only [effs, List.foldl, Op.eff]
  refine ⟨?_, fun a ha => ?_, fun x hx => ?_⟩
  · have e : eta n = 1 / (16 * (n : ℝ)) := by unfold eta K; rfl
    constructor <;> simp [Function.update_apply, hR, e]
  · simp (disch := omega) only [Function.update_of_ne]
  · simp (disch := omega) only [Function.update_of_ne]

/-! ### The case without rows -/

def zeroS : Stmt :=
  .seq (forN 50 3 (code [.load 30 ⟨11, 0, 0, 50⟩, .mul 31 18 30, .store ⟨16, 0, 0, 50⟩ 31]))
  (.seq (forN 50 3 (forN 51 3 (code [.store ⟨17, 50, 3, 51⟩ 10])))
    (forN 50 3 (code [.store ⟨17, 50, 3, 50⟩ 18])))

lemma zeroS_spec (m n : ℕ) (m0 : Mem) (hI : Idx m n m0.N) (hC : Const n m0.R) :
    H zeroS m0 (fun m' => (∀ j < n, m'.R (bg m n + j) = -2 * eta n * m0.R (bx m n + j)) ∧
      (∀ j < n, ∀ k < n, m'.R (bH m n + j * n + k) = if j = k then -2 * eta n else 0) ∧
      (∀ a, ¬ Reg a → ¬ (bg m n ≤ a ∧ a < bQ m n) → m'.R a = m0.R a) ∧
      ∀ x < 30, m'.N x = m0.N x) (n * 1 + (n * (n * 0) + n * 0)) := by
  have bs := bases m n
  have Hg : bH m n = bg m n + n := rfl
  have HQ : bQ m n = bH m n + n * n := rfl
  have A1 := H_map1 (c := 50) (bnd := 3) (K := n) (r := 1)
    (body := code [.load 30 ⟨11, 0, 0, 50⟩, .mul 31 18 30, .store ⟨16, 0, 0, 50⟩ 31])
    (fun j => bg m n + j) (fun j => -2 * eta n * m0.R (bx m n + j)) Reg (by decide) (by decide)
    m0 hI.i0 hI.i1 hI.i3 (fun i _ j _ h => by omega) (fun i hi => by unfold Reg; omega)
    (fun j hj m1 hc hN hF => by
      refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI.i0])
        (by rw [hN 1 (by decide), hI.i1]) (by simp [cost, RI.cost]) (by decide) (fun m2 R2 N2 => ?_)
      have e1 : Ad.val ⟨11, 0, 0, 50⟩ m1.N = bx m n + j := by
        simp [Ad.val, hN 11 (by decide), hN 0 (by decide), hI.i0, hI.i11, hc]
      have e2 : Ad.val ⟨16, 0, 0, 50⟩ m1.N = bg m n + j := by
        simp [Ad.val, hN 16 (by decide), hN 0 (by decide), hI.i0, hI.i16, hc]
      have x1 : m1.R (bx m n + j) = m0.R (bx m n + j) :=
        hF _ (by unfold Reg; omega) (fun i hi => by unfold bg br bc bT bV; omega)
      have c18 : m1.R 18 = -2 * eta n := by
        rw [hF 18 (by unfold Reg; omega) (fun i hi => by omega), hC.cm2eta]
      refine ⟨?_, fun a ha hne => ?_, fun x hx => N2 x (by omega)⟩
      · rw [R2]
        simp only [run, List.foldl, RI.sem, e1, e2]
        simp (disch := omega) [Function.update_apply, x1, c18]
      · rw [R2]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        unfold Reg at ha
        rcases hy with rfl | rfl | rfl <;> simp only [RI.dst, e2] <;> omega)
  refine H.seq A1 (fun m1 ⟨V1, F1, N1⟩ => ?_)
  have hI1 : Idx m n m1.N := hI.congr (fun x hx => N1 x (by omega))
  have c10 : m1.R 10 = 0 := by
    rw [F1 10 (by unfold Reg; omega) (fun i hi => by omega), hC.c0]
  have c18 : m1.R 18 = -2 * eta n := by
    rw [F1 18 (by unfold Reg; omega) (fun i hi => by omega), hC.cm2eta]
  have A2 := H_map2 (ci := 50) (cj := 51) (bi := 3) (bj := 3) (K := n) (L := n) (r := 0)
    (body := code [.store ⟨17, 50, 3, 51⟩ 10])
    (fun j k => bH m n + j * n + k) (fun _ _ => (0 : ℝ)) Reg (by decide) (by decide) (by decide)
    (by decide) m1 hI1.i0 hI1.i1 hI1.i3 hI1.i3
    (fun i _ j hj i' _ j' hj' h => cell_inj' hj hj' (by omega))
    (fun i _ j _ => by unfold Reg; omega)
    (fun j hj k hk m2 hc1 hc2 hN hF => by
      refine H_codeK (c := 51) (by simp [RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI1.i0])
        (by rw [hN 1 (by decide), hI1.i1]) (by simp [cost, RI.cost]) (by decide)
        (fun m3 R3 N3 => ?_)
      have e : Ad.val ⟨17, 50, 3, 51⟩ m2.N = bH m n + j * n + k := by
        simp [Ad.val, hN 17 (by decide), hN 3 (by decide), hI1.i3, hI1.i17, hc1, hc2]
      have z : m2.R 10 = 0 := by
        rw [hF 10 (by unfold Reg; omega) (fun a _ b _ _ => by omega), c10]
      refine ⟨?_, fun a ha hne => ?_, fun x hx => N3 x (by omega)⟩
      · rw [R3]
        simp only [run, List.foldl, RI.sem, e, z, Function.update_self]
      · rw [R3]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        rw [List.mem_singleton] at hy
        subst hy; simp only [RI.dst, e]; exact hne)
  refine H.seq A2 (fun m2 ⟨V2, F2, N2⟩ => ?_)
  have hI2 : Idx m n m2.N := hI1.congr (fun x hx => N2 x (by omega))
  have c18' : m2.R 18 = -2 * eta n := by
    rw [F2 18 (by unfold Reg; omega) (fun a _ b _ => by omega), c18]
  have A3 := H_map1 (c := 50) (bnd := 3) (K := n) (r := 0)
    (body := code [.store ⟨17, 50, 3, 50⟩ 18])
    (fun j => bH m n + j * n + j) (fun _ => -2 * eta n) Reg (by decide) (by decide)
    m2 hI2.i0 hI2.i1 hI2.i3
    (fun i hi j hj h => (cell_inj' hi hj (by omega)).1)
    (fun i hi => by unfold Reg; omega)
    (fun j hj m3 hc hN hF => by
      refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI2.i0])
        (by rw [hN 1 (by decide), hI2.i1]) (by simp [cost, RI.cost]) (by decide)
        (fun m4 R4 N4 => ?_)
      have e : Ad.val ⟨17, 50, 3, 50⟩ m3.N = bH m n + j * n + j := by
        simp [Ad.val, hN 17 (by decide), hN 3 (by decide), hI2.i3, hI2.i17, hc]
      have z : m3.R 18 = -2 * eta n := by
        rw [hF 18 (by unfold Reg; omega) (fun a _ => by omega), c18']
      refine ⟨?_, fun a ha hne => ?_, fun x hx => N4 x (by omega)⟩
      · rw [R4]
        simp only [run, List.foldl, RI.sem, e, z, Function.update_self]
      · rw [R4]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        rw [List.mem_singleton] at hy
        subst hy; simp only [RI.dst, e]; exact hne)
  refine A3.mono (fun m3 ⟨V3, F3, N3⟩ => ⟨?_, ?_, ?_, ?_⟩) le_rfl
  · intro j hj
    rw [F3 _ (by unfold Reg; omega) (fun a _ => by omega),
      F2 _ (by unfold Reg; omega) (fun a _ b _ => by omega), V1 j hj]
  · intro j hj k hk
    by_cases h : j = k
    · subst h; rw [if_pos rfl, V3 j hj]
    · rw [if_neg h, F3 _ (by unfold Reg; omega) (fun a ha e => ?_), V2 j hj k hk]
      have := cell_inj' hk ha (show j * n + k = a * n + a by omega)
      omega
  · intro a ha hne
    have c1 : ∀ i < n, ∀ k < n, a ≠ bH m n + i * n + k := fun i hi k hk e => by
      have := cell_lt' hi hk
      omega
    rw [F3 a ha (fun i hi => c1 i hi i hi), F2 a ha c1, F1 a ha (fun i hi e => by omega)]
  · intro x hx
    rw [N3 x (by omega), N2 x (by omega), N1 x (by omega)]

end VecBalPoly.Dev.L21
end

section
set_option autoImplicit false
set_option linter.all false

/-! The rows of the constraint matrix `E`. -/

namespace VecBalPoly.Dev.L21

open VecBalPoly VecBalPoly.Dev.RAM VecBalPoly.Dev.D1P MatMulTimeLP Finset Matrix

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n}

open Classical
attribute [local irreducible] Ad.val

/-- `b i j`, `ℕ`-indexed. -/
noncomputable def bn (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (j : ℕ) : ℝ :=
  ext (VecBalPoly.b A st i) j

noncomputable def xn (st : St m n) (j : ℕ) : ℝ := ext st.x j

noncomputable def vn (st : St m n) (j : ℕ) : ℝ := ext (vind st) j

lemma Base.abT {R : ℕ → ℝ} (h : Base A st R) (i : Fin m) (j : ℕ) (hj : j < n) :
    R (102 + i * n + j) * R (bT m n + i * n + j) = bn A st i j := by
  have h1 := h.inp.a i ⟨j, hj⟩
  have h2 := h.inp.T i ⟨j, hj⟩
  simp only at h1 h2
  rw [h1, h2]
  unfold bn ext VecBalPoly.b
  rw [dif_pos hj]
  split_ifs <;> simp

lemma Base.xx {R : ℕ → ℝ} (h : Base A st R) (j : ℕ) (hj : j < n) :
    R (bx m n + j) = xn st j := by
  rw [h.inp.x ⟨j, hj⟩]; simp [xn, ext, hj]

lemma Base.vv {R : ℕ → ℝ} (h : Base A st R) (j : ℕ) (hj : j < n) :
    R (bV m n + j) = vn st j := by
  rw [h.inp.V ⟨j, hj⟩]; simp [vn, ext, hj]

lemma sum_ext (T : Finset (Fin n)) (f : Fin n → ℝ) (g : ℕ → ℝ)
    (h : ∀ j : Fin n, g j = if j ∈ T then f j else 0) :
    ∑ j ∈ range n, g j = ∑ j ∈ T, f j := by
  rw [← Fin.sum_univ_eq_sum_range g n]
  simp only [h]
  rw [sum_ite_mem, univ_inter]

lemma bn_fin (i : Fin m) (j : Fin n) :
    bn A st i j = if j ∈ st.T i then A i j else 0 := by
  simp [bn, VecBalPoly.b]

lemma sum_q (i : Fin m) : ∑ j ∈ range n, bn A st i j * bn A st i j = q A st i := by
  unfold VecBalPoly.q
  refine sum_ext _ _ _ (fun j => ?_)
  rw [bn_fin]; split_ifs <;> ring

lemma sum_d (i : Fin m) : st.c i + ∑ j ∈ range n, bn A st i j * xn st j = VecBalPoly.d A st i := by
  unfold VecBalPoly.d
  congr 1
  refine sum_ext _ _ _ (fun j => ?_)
  rw [bn_fin]; simp only [xn, ext_fin]; split_ifs <;> ring

lemma sum_G (i : Fin m) : ∑ j ∈ range n, bn A st i j * bn A st i j * (1 - xn st j * xn st j)
    = VecBalPoly.G A st i := by
  unfold VecBalPoly.G
  refine sum_ext _ _ _ (fun j => ?_)
  rw [bn_fin]; simp only [xn, ext_fin]; split_ifs <;> ring

/-! ### Large rows -/

def qstep : List RI :=
  [.load 31 ⟨10, 50, 3, 51⟩, .load 32 ⟨13, 50, 3, 51⟩, .mul 33 31 32, .mul 34 33 33, .add 30 30 34]

def lstep : List RI :=
  [.load 31 ⟨10, 50, 3, 51⟩, .load 32 ⟨13, 50, 3, 51⟩, .mul 33 31 32, .mul 36 35 33,
    .store ⟨21, 50, 3, 51⟩ 36]

def largeBody : Stmt :=
  .seq (code [.const 30 0]) (.seq (forN 51 3 (code qstep))
    (.seq (.ite (.rlt 13 30) (code [.const 35 1]) (code [.const 35 0])) (forN 51 3 (code lstep))))

def largeS : Stmt := forN 50 2 largeBody

lemma largeBody_spec (i : Fin m) (m1 : Mem) (hI : Idx m n m1.N) (hB : Base A st m1.R)
    (hc : m1.N 50 = i) :
    H largeBody m1 (fun m2 => (∀ j < n, m2.R (bE m n + i * n + j) = ext (rowL A st i) j) ∧
      (∀ a, ¬ Reg a → (∀ j < n, a ≠ bE m n + i * n + j) → m2.R a = m1.R a) ∧
      ∀ x ≤ 50, m2.N x = m1.N x) (n * 3 + (1 + n * 2)) := by
  have bs := bases m n
  have s0 : H (code [.const 30 0]) m1 (fun m2 => m2.R 30 = 0 ∧
      (∀ a, a ≠ 30 → m2.R a = m1.R a) ∧ ∀ x < 100, m2.N x = m1.N x) 0 := by
    refine H_codeK (c := 50) (by simp [RI.ok]) hI.i0 hI.i1 (by simp [cost, RI.cost]) (by decide)
      (fun m2 R2 N2 => ⟨?_, fun a ha => ?_, N2⟩)
    · rw [R2]; simp [run, RI.sem]
    · rw [R2]; simp [run, RI.sem, Function.update_of_ne ha]
  refine (H.seq (r2 := n * 3 + (1 + n * 2)) s0 (fun m2 ⟨z2, F2, N2⟩ => ?_)).mono (fun _ h => h)
    (by omega)
  have hI2 : Idx m n m2.N := hI.congr (fun x hx => N2 x (by omega))
  have hB2 : Base A st m2.R := hB.congr (fun a ha => F2 a (by omega))
  have c50 : m2.N 50 = i := by rw [N2 50 (by decide), hc]
  have s1 := H_sum (c := 51) (bnd := 3) (K := n) (r := 3) (body := code qstep) 30 (by decide)
    (fun j => bn A st i j * bn A st i j) (by decide) (by decide) m2 hI2.i0 hI2.i1 hI2.i3 z2
    (fun j hj m3 hcj hN hF => by
      have hB3 : Base A st m3.R := hB2.congr (fun a ha => hF a (by unfold Reg; omega))
      have e1 : Ad.val ⟨10, 50, 3, 51⟩ m3.N = 102 + i * n + j := by
        unfold Ad.val
        simp [hN 10 (by decide), hN 50 (by decide), hN 3 (by decide), hI2.i10, hI2.i3, c50, hcj]
      have e2 : Ad.val ⟨13, 50, 3, 51⟩ m3.N = bT m n + i * n + j := by
        unfold Ad.val
        simp [hN 13 (by decide), hN 50 (by decide), hN 3 (by decide), hI2.i13, hI2.i3, c50, hcj]
      have cl := cell_lt' i.isLt hj
      refine H_codeK (c := 51) (by simp [qstep, RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI2.i0])
        (by rw [hN 1 (by decide), hI2.i1]) (by simp [qstep, cost, RI.cost]) (by decide)
        (fun m4 R4 N4 => ?_)
      refine ⟨?_, fun a ha => ?_, fun x hx => N4 x (by omega)⟩
      · rw [R4, ← hB3.abT i j hj]
        simp (disch := omega) [qstep, run, List.foldl, RI.sem, e1, e2, Function.update_self,
          Function.update_of_ne]
      · rw [R4]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp only [qstep, List.mem_cons, List.mem_nil_iff, or_false] at hy
        unfold Reg at ha
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp only [RI.dst] <;> omega)
  refine H.seq s1 (fun m3 ⟨v3, F3, N3⟩ => ?_)
  have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
  have hB3 : Base A st m3.R := hB2.congr (fun a ha => F3 a (by unfold Reg; omega))
  have c503 : m3.N 50 = i := by rw [N3 50 (by decide), c50]
  rw [sum_q] at v3
  -- the flag
  have s2 : H (.ite (.rlt 13 30) (code [.const 35 1]) (code [.const 35 0])) m3
      (fun m4 => m4.R 35 = (if IsLarge A st i then 1 else 0) ∧
        (∀ a, a ≠ 35 → m4.R a = m3.R a) ∧ ∀ x < 100, m4.N x = m3.N x) 1 := by
    have cc : (Cond.rlt 13 30).holds m3 ↔ IsLarge A st i := by
      simp only [Cond.holds, hB3.con.c256, v3, IsLarge, VecBalPoly.K]
      norm_num
    have f : ∀ q : ℚ, H (code [.const 35 q]) m3 (fun m4 => m4.R 35 = (q : ℝ) ∧
        (∀ a, a ≠ 35 → m4.R a = m3.R a) ∧ ∀ x < 100, m4.N x = m3.N x) 0 := by
      intro q
      refine H_codeK (c := 50) (by simp [RI.ok]) hI3.i0 hI3.i1 (by simp [cost, RI.cost])
        (by decide) (fun m4 R4 N4 => ⟨?_, fun a ha => ?_, N4⟩)
      · rw [R4]; simp [run, RI.sem]
      · rw [R4]; simp [run, RI.sem, Function.update_of_ne ha]
    refine (H.ite (r := 0) (fun h => ?_) (fun h => ?_)).mono (fun _ h => h) (by simp [Cond.cost])
    · refine (f 1).mono (fun m4 q => ⟨by rw [q.1, if_pos (cc.1 h)]; simp, q.2⟩) le_rfl
    · refine (f 0).mono (fun m4 q => ⟨⟨by rw [q.1, if_neg (fun x => h (cc.2 x))]; simp, q.2⟩,
        by rw [q.2.2 0 (by decide), q.2.2 1 (by decide), hI3.i0, hI3.i1]; exact Nat.one_pos⟩) le_rfl
  refine H.seq s2 (fun m4 ⟨v4, F4, N4⟩ => ?_)
  have hI4 : Idx m n m4.N := hI3.congr (fun x hx => N4 x (by omega))
  have hB4 : Base A st m4.R := hB3.congr (fun a ha => F4 a (by omega))
  have c504 : m4.N 50 = i := by rw [N4 50 (by decide), c503]
  have s3 := H_map1 (c := 51) (bnd := 3) (K := n) (r := 2) (body := code lstep)
    (fun j => bE m n + i * n + j) (fun j => ext (rowL A st i) j) (fun a => Reg a ∧ a ≠ 35)
    (by decide) (by decide)
    m4 hI4.i0 hI4.i1 hI4.i3 (fun a _ b _ h => by omega) (fun a _ => by unfold Reg; omega)
    (fun j hj m5 hcj hN hF => by
      have hF' : ∀ a, (10 ≤ a ∧ a < 20) ∨ (102 ≤ a ∧ a < bg m n) → m5.R a = m4.R a :=
        fun a ha => hF a (by unfold Reg; omega) (fun _ _ => by omega)
      have hF35 : m5.R 35 = m4.R 35 := hF 35 (by simp) (fun _ _ => by omega)
      have hB5 : Base A st m5.R := hB4.congr hF'
      have e1 : Ad.val ⟨10, 50, 3, 51⟩ m5.N = 102 + i * n + j := by
        unfold Ad.val
        simp [hN 10 (by decide), hN 50 (by decide), hN 3 (by decide), hI4.i10, hI4.i3, c504, hcj]
      have e2 : Ad.val ⟨13, 50, 3, 51⟩ m5.N = bT m n + i * n + j := by
        unfold Ad.val
        simp [hN 13 (by decide), hN 50 (by decide), hN 3 (by decide), hI4.i13, hI4.i3, c504, hcj]
      have e3 : Ad.val ⟨21, 50, 3, 51⟩ m5.N = bE m n + i * n + j := by
        unfold Ad.val
        simp [hN 21 (by decide), hN 50 (by decide), hN 3 (by decide), hI4.i21, hI4.i3, c504, hcj]
      have cl := cell_lt' i.isLt hj
      have f35 : m5.R 35 = if IsLarge A st i then 1 else 0 := by
        rw [hF35, v4]
      refine H_codeK (c := 51) (by simp [lstep, RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI4.i0])
        (by rw [hN 1 (by decide), hI4.i1]) (by simp [lstep, cost, RI.cost]) (by decide)
        (fun m6 R6 N6 => ?_)
      refine ⟨?_, fun a ha hne => ?_, fun x hx => N6 x (by omega)⟩
      · have : ext (rowL A st i) j = (if IsLarge A st i then 1 else 0) * bn A st i j := by
          unfold bn ext rowL
          rw [dif_pos hj, dif_pos hj]
          split_ifs <;> simp
        rw [R6, this, ← f35, ← hB5.abT i j hj]
        simp (disch := omega) [lstep, run, List.foldl, RI.sem, e1, e2, e3, Function.update_self,
          Function.update_of_ne]
      · rw [R6]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp only [lstep, List.mem_cons, List.mem_nil_iff, or_false] at hy
        unfold Reg at ha
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp only [RI.dst, e3] <;> omega)
  refine s3.mono (fun m5 ⟨v5, F5, N5⟩ => ⟨v5, fun a ha hne => ?_, fun x hx => ?_⟩) le_rfl
  · rw [F5 a (fun h => ha h.1) hne, F4 a (by unfold Reg at ha; omega), F3 a ha,
      F2 a (by unfold Reg at ha; omega)]
  · rw [N5 x (by omega), N4 x (by omega), N3 x (by omega), N2 x (by omega)]

/-! ### Medium rows -/

/-- The row register: `m + i` for `σ = true`, `2m + i` for `σ = false`. -/
def rb : Bool → ℕ
  | true => 2
  | false => 26

def rowOff (m : ℕ) : Bool → ℕ
  | true => m
  | false => m + m

def sgnS : Bool → ℕ → ℕ → ℕ → RI
  | true, d, a, z => .sub d a z
  | false, d, a, z => .sub d z a

lemma sgnS_sem (σ : Bool) (d a : ℕ) (N : ℕ → ℕ) (R : ℕ → ℝ) (hz : R 10 = 0) :
    (sgnS σ d a 10).sem N R = Function.update R d (sgn σ * R a) := by
  cases σ <;> simp [sgnS, RI.sem, sgn, hz]

def mstep : List RI :=
  [.load 31 ⟨10, 50, 3, 52⟩, .load 32 ⟨13, 50, 3, 52⟩, .mul 33 31 32, .mul 34 33 33, .add 23 23 34,
    .load 37 ⟨11, 0, 0, 52⟩, .mul 38 33 37, .add 21 21 38, .mul 39 37 37, .sub 40 11 39,
    .mul 41 34 40, .add 22 22 41]

lemma run_mstep (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 a3 : ℕ) (e1 : Ad.val ⟨10, 50, 3, 52⟩ N = a1)
    (e2 : Ad.val ⟨13, 50, 3, 52⟩ N = a2) (e3 : Ad.val ⟨11, 0, 0, 52⟩ N = a3)
    (h1 : 100 ≤ a1) (h2 : 100 ≤ a2) (h3 : 100 ≤ a3) (b xv : ℝ) (hb : R a1 * R a2 = b)
    (hx : R a3 = xv) (h11 : R 11 = 1) :
    run N mstep R 23 = R 23 + b * b ∧ run N mstep R 21 = R 21 + b * xv ∧
      run N mstep R 22 = R 22 + b * b * (1 - xv * xv) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    unfold mstep
    repeat
      rw [run_cons]
      try simp (disch := omega) only [RI.sem, e1, e2, e3, Function.update_self,
        Function.update_of_ne, hb, hx, h11]
    rw [run_nil]
    try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

def flagS : Stmt :=
  .seq (code [.const 35 0])
    (.ite (.rlt 10 23) (.ite (.rlt 13 23) .skip (.ite (.rlt 43 12) .skip (code [.const 35 1]))) .skip)

def usteps (σ : Bool) : List RI :=
  [sgnS σ 45 21 10, .sub 46 45 14, .load 42 ⟨15, 0, 0, 50⟩, .div 46 46 42, .mul 44 42 42,
    .mul 47 17 44, .div 48 22 47, .add 43 46 48, .add 43 43 15]

def wstep (σ : Bool) : List RI :=
  [.load 31 ⟨10, 50, 3, 52⟩, .load 32 ⟨13, 50, 3, 52⟩, .mul 33 31 32, sgnS σ 45 33 10,
    .div 46 45 42, .mul 34 33 33, .load 37 ⟨11, 0, 0, 52⟩, .mul 47 34 37, .div 48 47 44,
    .sub 46 46 48, .load 49 ⟨12, 0, 0, 52⟩, .mul 46 46 49, .mul 46 46 35,
    .store ⟨21, 51, 3, 52⟩ 46]

lemma run_usteps (σ : Bool) (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 : ℕ)
    (e1 : Ad.val ⟨15, 0, 0, 50⟩ N = a1) (h1 : 100 ≤ a1) (rv : ℝ) (hr : R a1 = rv)
    (h10 : R 10 = 0) :
    run N (usteps σ) R 23 = R 23 ∧
      run N (usteps σ) R 43
        = (sgn σ * R 21 - R 14) / rv + R 22 / (R 17 * (rv * rv)) + R 15 ∧
      run N (usteps σ) R 42 = rv ∧ run N (usteps σ) R 44 = rv * rv := by
  have e0 : usteps σ = sgnS σ 45 21 10 :: (usteps true).tail := by cases σ <;> rfl
  have s : (sgnS σ 45 21 10).sem N R = Function.update R 45 (sgn σ * R 21) :=
    sgnS_sem σ 45 21 N R h10
  rw [e0]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [run_cons, s]
    unfold usteps
    simp only [List.tail_cons]
    repeat
      rw [run_cons]
      try simp (disch := omega) only [RI.sem, e1, Function.update_self, Function.update_of_ne,
        hr]
    rw [run_nil]
    try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma run_wstep (σ : Bool) (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 a3 a4 a5 : ℕ)
    (e1 : Ad.val ⟨10, 50, 3, 52⟩ N = a1) (e2 : Ad.val ⟨13, 50, 3, 52⟩ N = a2)
    (e3 : Ad.val ⟨11, 0, 0, 52⟩ N = a3) (e4 : Ad.val ⟨12, 0, 0, 52⟩ N = a4)
    (e5 : Ad.val ⟨21, 51, 3, 52⟩ N = a5)
    (h1 : 100 ≤ a1) (h2 : 100 ≤ a2) (h3 : 100 ≤ a3) (h4 : 100 ≤ a4) (h5 : 100 ≤ a5)
    (b xv vv : ℝ) (hb : R a1 * R a2 = b) (hx : R a3 = xv) (hv : R a4 = vv) (h10 : R 10 = 0) :
    run N (wstep σ) R a5 = (sgn σ * b / R 42 - b * b * xv / R 44) * vv * R 35 := by
  have e0 : wstep σ = [.load 31 ⟨10, 50, 3, 52⟩, .load 32 ⟨13, 50, 3, 52⟩, .mul 33 31 32]
      ++ (sgnS σ 45 33 10 :: (wstep true).drop 4) := by cases σ <;> rfl
  have app : ∀ (l l' : List RI) (R : ℕ → ℝ), run N (l ++ l') R = run N l' (run N l R) := by
    intro l l' R; simp [run, List.foldl_append]
  set R1 := run N [.load 31 ⟨10, 50, 3, 52⟩, .load 32 ⟨13, 50, 3, 52⟩, .mul 33 31 32] R with hR1
  have f1 : R1 = Function.update (Function.update (Function.update R 31 (R a1)) 32 (R a2)) 33 b := by
    rw [hR1]
    repeat
      rw [run_cons]
      try simp (disch := omega) only [RI.sem, e1, e2, Function.update_self,
        Function.update_of_ne, hb]
    rw [run_nil]
  have s : (sgnS σ 45 33 10).sem N R1 = Function.update R1 45 (sgn σ * b) := by
    have z : R1 10 = 0 := by rw [f1]; simp [Function.update_of_ne, h10]
    have w : R1 33 = b := by rw [f1]; simp
    rw [sgnS_sem σ 45 33 N R1 z, w]
  rw [e0, app, ← hR1, run_cons, s, f1]
  unfold wstep
  simp only [List.drop_succ_cons, List.drop_zero]
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e2, e3, e4, e5, Function.update_self,
      Function.update_of_ne, hb, hx, hv]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

def medBody (σ : Bool) : Stmt :=
  .seq (RAM.block [.nadd 51 (rb σ) 50])
  (.seq (code [.const 23 0, .load 21 ⟨14, 0, 0, 50⟩, .const 22 0])
  (.seq (forN 52 3 (code mstep))
  (.seq (code (usteps σ))
  (.seq flagS (forN 52 3 (code (wstep σ)))))))

def medS (σ : Bool) : Stmt := forN 50 2 (medBody σ)

lemma flagS_spec (m1 : Mem) (h0 : m1.N 0 = 0) (h1 : m1.N 1 = 1) (c0 : m1.R 10 = 0)
    (cm : m1.R 12 = -1) (c2 : m1.R 13 = 256) (qv uv : ℝ) (hq : m1.R 23 = qv) (hu : m1.R 43 = uv) :
    H flagS m1 (fun m2 => m2.R 35 = (if (0 < qv ∧ qv ≤ 256) ∧ -1 ≤ uv then 1 else 0) ∧
      (∀ a, a ≠ 35 → m2.R a = m1.R a) ∧ ∀ x < 100, m2.N x = m1.N x) 3 := by
  have f : ∀ (q : ℚ) (m3 : Mem), m3.N 0 = 0 → m3.N 1 = 1 →
      H (code [.const 35 q]) m3 (fun m4 => m4.R 35 = (q : ℝ) ∧
        (∀ a, a ≠ 35 → m4.R a = m3.R a) ∧ ∀ x < 100, m4.N x = m3.N x) 0 := by
    intro q m3 a b
    refine H_codeK (c := 50) (by simp [RI.ok]) a b (by simp [cost, RI.cost])
      (by decide) (fun m4 R4 N4 => ⟨?_, fun a ha => ?_, N4⟩)
    · rw [R4]; simp [run, RI.sem]
    · rw [R4]; simp [run, RI.sem, Function.update_of_ne ha]
  unfold flagS
  refine (H.seq (r2 := 3) (f 0 m1 h0 h1) (fun m2 ⟨v, F, N⟩ => ?_)).mono (fun _ h => h) (by omega)
  have a0 : m2.N 0 = 0 := by rw [N 0 (by decide), h0]
  have a1 : m2.N 1 = 1 := by rw [N 1 (by decide), h1]
  have jmp : m2.N 0 < m2.N 1 := by rw [a0, a1]; exact Nat.one_pos
  have r10 : m2.R 10 = 0 := by rw [F 10 (by decide), c0]
  have r12 : m2.R 12 = -1 := by rw [F 12 (by decide), cm]
  have r13 : m2.R 13 = 256 := by rw [F 13 (by decide), c2]
  have r23 : m2.R 23 = qv := by rw [F 23 (by decide), hq]
  have r43 : m2.R 43 = uv := by rw [F 43 (by decide), hu]
  have keep : ∀ (P : Prop) [Decidable P], ¬ P →
      (m2.R 35 = (if P then 1 else 0) ∧ (∀ a, a ≠ 35 → m2.R a = m1.R a) ∧
        ∀ x < 100, m2.N x = m1.N x) := by
    intro P _ hP
    exact ⟨by rw [v, if_neg hP]; simp, F, N⟩
  have c1 : (Cond.rlt 10 23).holds m2 ↔ 0 < qv := by simp only [Cond.holds, r10, r23]
  have c3 : (Cond.rlt 13 23).holds m2 ↔ 256 < qv := by simp only [Cond.holds, r13, r23]
  have c4 : (Cond.rlt 43 12).holds m2 ↔ uv < -1 := by simp only [Cond.holds, r43, r12]
  refine (H.ite (r := 2) (fun h => ?_) (fun h => ?_)).mono (fun _ h => h) (by simp [Cond.cost])
  · rw [c1] at h
    refine (H.ite (r := 1) (fun h' => ?_) (fun h' => ?_)).mono (fun _ h => h) (by simp [Cond.cost])
    · rw [c3] at h'
      exact H.skip (keep _ (fun p => absurd p.1.2 (not_le.2 h')))
    · rw [c3, not_lt] at h'
      refine (H.ite (r := 0) (fun h'' => ?_) (fun h'' => ?_)).mono
        (fun m3 q => ⟨q, ?_⟩) (by simp [Cond.cost])
      · rw [c4] at h''
        exact H.skip (keep _ (fun p => absurd p.2 (not_le.2 h'')))
      · rw [c4, not_lt] at h''
        refine (f 1 m2 a0 a1).mono (fun m3 q => ?_) le_rfl
        refine ⟨⟨by rw [q.1, if_pos ⟨⟨h, h'⟩, h''⟩]; simp, fun a ha => by rw [q.2.1 a ha, F a ha],
          fun x hx => by rw [q.2.2 x hx, N x hx]⟩, ?_⟩
        rw [q.2.2 0 (by decide), q.2.2 1 (by decide)]; exact jmp
      · rw [q.2.2 0 (by decide), q.2.2 1 (by decide), h0, h1]; exact Nat.one_pos
  · rw [c1] at h
    exact H.skip ⟨keep _ (fun p => h p.1.1), jmp⟩

lemma medBody_spec (σ : Bool) (i : Fin m) (m1 : Mem) (hI : Idx m n m1.N) (hB : Base A st m1.R)
    (hc : m1.N 50 = i) :
    H (medBody σ) m1 (fun m2 =>
      (∀ j < n, m2.R (bE m n + (rowOff m σ + i) * n + j) = ext (rowU A st i σ) j) ∧
      (∀ a, ¬ Reg a → (∀ j < n, a ≠ bE m n + (rowOff m σ + i) * n + j) → m2.R a = m1.R a) ∧
      ∀ x ≤ 50, m2.N x = m1.N x) (n * 9 + (8 + (3 + n * 9))) := by
  have bs := bases m n
  unfold medBody
  have s00 : H (RAM.block [.nadd 51 (rb σ) 50]) m1 (fun m2 => m2.R = m1.R ∧
      m2.N 51 = rowOff m σ + i ∧ ∀ x, x ≠ 51 → m2.N x = m1.N x) 0 := by
    refine (H.block (Q := fun m2 => m2.R = m1.R ∧ m2.N 51 = rowOff m σ + i ∧
      ∀ x, x ≠ 51 → m2.N x = m1.N x) ⟨rfl, ?_, fun x hx => ?_⟩).mono (fun _ h => h)
      (by simp [costs, Op.cost])
    · simp only [effs, List.foldl, Op.eff, Function.update_self]
      cases σ
      · simp only [rb, rowOff, hI.i26, hc]
      · simp only [rb, rowOff, hI.i2, hc]
    · simp [effs, Op.eff, Function.update_of_ne hx]
  refine (H.seq (r2 := n * 9 + (8 + (3 + n * 9))) s00 (fun m2 ⟨R2, v30, N2⟩ => ?_)).mono
    (fun _ h => h) (by omega)
  have hB2 : Base A st m2.R := R2 ▸ hB
  have c50 : m2.N 50 = i := by rw [N2 50 (by decide), hc]
  have hI2 : Idx m n m2.N := hI.congr (fun x hx => N2 x (by omega))
  have s0 : H (code [.const 23 0, .load 21 ⟨14, 0, 0, 50⟩, .const 22 0]) m2 (fun m3 =>
      m3.R 23 = 0 ∧ m3.R 21 = st.c i ∧ m3.R 22 = 0 ∧
      (∀ a, ¬ Reg a → m3.R a = m2.R a) ∧ ∀ x < 100, m3.N x = m2.N x) 0 := by
    have e : Ad.val ⟨14, 0, 0, 50⟩ m2.N = bc m n + i := by
      unfold Ad.val; simp [hI2.i14, hI2.i0, c50]
    have hl := i.isLt
    refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) hI2.i0 hI2.i1 (by simp [cost, RI.cost])
      (by decide) (fun m3 R3 N3 => ⟨?_, ?_, ?_, fun a ha => ?_, N3⟩)
    · rw [R3]; simp [run, RI.sem, e]
    · rw [R3, ← hB2.inp.c i]
      simp (disch := omega) [run, RI.sem, e, Function.update_of_ne]
    · rw [R3]; simp [run, RI.sem, e]
    · rw [R3]
      refine run_frame _ _ _ _ (fun y hy => ?_)
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
      unfold Reg at ha
      rcases hy with rfl | rfl | rfl <;> simp only [RI.dst] <;> omega
  refine (H.seq (r2 := n * 9 + (8 + (3 + n * 9))) s0 (fun m3 ⟨q0, d0, G0, F3, N3⟩ => ?_)).mono
    (fun _ h => h) (by omega)
  have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
  have hB3 : Base A st m3.R := hB2.congr (fun a ha => F3 a (by unfold Reg; omega))
  have c503 : m3.N 50 = i := by rw [N3 50 (by decide), c50]
  -- the three sums
  have s1 := H_forR (c := 52) (bnd := 3) (K := n) (r := 9) (body := code mstep)
    (fun k R => R 23 = ∑ j ∈ range k, bn A st i j * bn A st i j ∧
      R 21 = st.c i + ∑ j ∈ range k, bn A st i j * xn st j ∧
      R 22 = ∑ j ∈ range k, bn A st i j * bn A st i j * (1 - xn st j * xn st j) ∧
      ∀ a, ¬ Reg a → R a = m3.R a) (by decide) (by decide) m3 hI3.i0 hI3.i1 hI3.i3
    ⟨by simpa using q0, by simpa using d0, by simpa using G0, fun _ _ => rfl⟩
    (fun j hj m4 hJ hcj hN => by
      obtain ⟨jq, jd, jG, jF⟩ := hJ
      have hB4 : Base A st m4.R := hB3.congr (fun a ha => jF a (by unfold Reg; omega))
      have e1 : Ad.val ⟨10, 50, 3, 52⟩ m4.N = 102 + i * n + j := by
        unfold Ad.val
        simp [hN 10 (by decide), hN 50 (by decide), hN 3 (by decide), hI3.i10, hI3.i3, c503, hcj]
      have e2 : Ad.val ⟨13, 50, 3, 52⟩ m4.N = bT m n + i * n + j := by
        unfold Ad.val
        simp [hN 13 (by decide), hN 50 (by decide), hN 3 (by decide), hI3.i13, hI3.i3, c503, hcj]
      have e3 : Ad.val ⟨11, 0, 0, 52⟩ m4.N = bx m n + j := by
        unfold Ad.val
        simp [hN 11 (by decide), hN 0 (by decide), hI3.i11, hI3.i0, hcj]
      have cl := cell_lt' i.isLt hj
      refine H_codeK (c := 52) (by simp [mstep, RI.ok, Ad.ok])
        (by rw [hN 0 (by decide), hI3.i0]) (by rw [hN 1 (by decide), hI3.i1])
        (by simp [mstep, cost, RI.cost]) (by decide) (fun m5 R5 N5 => ?_)
      have xv : m4.R (bx m n + j) = xn st j := hB4.xx j hj
      obtain ⟨k1, k2, k3⟩ := run_mstep m4.N m4.R _ _ _ e1 e2 e3 (by omega) (by omega) (by omega)
        _ _ (hB4.abT i j hj) xv hB4.con.c1
      refine ⟨⟨?_, ?_, ?_, fun a ha => ?_⟩, fun x hx => N5 x (by omega)⟩
      · rw [R5, k1, jq, sum_range_succ]
      · rw [R5, k2, jd, sum_range_succ, add_assoc]
      · rw [R5, k3, jG, sum_range_succ]
      · rw [R5, ← jF a ha]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp only [mstep, List.mem_cons, List.mem_nil_iff, or_false] at hy
        unfold Reg at ha
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [RI.dst] <;> omega)
  refine H.seq s1 (fun m4 ⟨⟨q4, d4, G4, F4⟩, N4⟩ => ?_)
  rw [sum_q] at q4
  rw [sum_d] at d4
  rw [sum_G] at G4
  have hI4 : Idx m n m4.N := hI3.congr (fun x hx => N4 x (by omega))
  have hB4 : Base A st m4.R := hB3.congr (fun a ha => F4 a (by unfold Reg; omega))
  have c504 : m4.N 50 = i := by rw [N4 50 (by decide), c503]
  have hl := i.isLt
  have s2 : H (code (usteps σ)) m4 (fun m5 => m5.R 23 = q A st i ∧ m5.R 43 = u A st i σ ∧
      m5.R 42 = st.r i ∧ m5.R 44 = st.r i * st.r i ∧
      (∀ a, ¬ Reg a → m5.R a = m4.R a) ∧ ∀ x < 100, m5.N x = m4.N x) 8 := by
    have e : Ad.val ⟨15, 0, 0, 50⟩ m4.N = br m n + i := by
      unfold Ad.val; simp [hI4.i15, hI4.i0, c504]
    have hr : m4.R (br m n + i) = st.r i := hB4.inp.r i
    have h10 := hB4.con.c0
    obtain ⟨k1, k2, k3, k4⟩ := run_usteps σ m4.N m4.R _ e (by omega) _ hr h10
    refine H_codeK (c := 50)
      (by cases σ <;> simp [usteps, sgnS, RI.ok, Ad.ok]) hI4.i0 hI4.i1
      (by cases σ <;> simp [usteps, sgnS, cost, RI.cost]) (by decide)
      (fun m5 R5 N5 => ⟨?_, ?_, ?_, ?_, fun a ha => ?_, N5⟩)
    all_goals rw [R5]
    · rw [k1, q4]
    · rw [k2, d4, G4, hB4.con.c8192, hB4.con.c192, hB4.con.c2]
      unfold u VecBalPoly.K
      ring
    · exact k3
    · exact k4
    · refine run_frame _ _ _ _ (fun y hy => ?_)
      simp only [usteps, List.mem_cons, List.mem_nil_iff, or_false] at hy
      unfold Reg at ha
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases σ <;> simp only [sgnS, RI.dst] <;> omega
  refine H.seq s2 (fun m5 ⟨q5, u5, r5, rr5, F5, N5⟩ => ?_)
  have hI5 : Idx m n m5.N := hI4.congr (fun x hx => N5 x (by omega))
  have hB5 : Base A st m5.R := hB4.congr (fun a ha => F5 a (by unfold Reg; omega))
  have s3 : H flagS m5 (fun m6 =>
      m6.R 35 = (if IsMedium A st i ∧ -1 ≤ u A st i σ then 1 else 0) ∧
      m6.R 42 = st.r i ∧ m6.R 44 = st.r i * st.r i ∧
      (∀ a, ¬ Reg a → m6.R a = m5.R a) ∧ ∀ x < 100, m6.N x = m5.N x) 3 := by
    refine (flagS_spec m5 hI5.i0 hI5.i1 hB5.con.c0 hB5.con.cm1 hB5.con.c256 _ _ q5 u5).mono
      (fun m6 ⟨v, F, N⟩ => ⟨?_, by rw [F 42 (by decide), r5], by rw [F 44 (by decide), rr5],
        fun a ha => F a (by unfold Reg at ha; omega), N⟩) le_rfl
    rw [v]
    have : (IsMedium A st i ∧ -1 ≤ u A st i σ)
        ↔ ((0 < q A st i ∧ q A st i ≤ 256) ∧ -1 ≤ u A st i σ) := by
      unfold IsMedium VecBalPoly.K; norm_num
    simp only [this]
  refine H.seq s3 (fun m6 ⟨f6, r6, rr6, F6, N6⟩ => ?_)
  have hI6 : Idx m n m6.N := hI5.congr (fun x hx => N6 x (by omega))
  have hB6 : Base A st m6.R := hB5.congr (fun a ha => F6 a (by unfold Reg; omega))
  have c506 : m6.N 50 = i := by rw [N6 50 (by decide), N5 50 (by decide), c504]
  have c306 : m6.N 51 = rowOff m σ + i := by
    rw [N6 51 (by decide), N5 51 (by decide), N4 51 (by decide), N3 51 (by decide), v30]
  have s4 := H_map1 (c := 52) (bnd := 3) (K := n) (r := 9) (body := code (wstep σ))
    (fun j => bE m n + (rowOff m σ + i) * n + j) (fun j => ext (rowU A st i σ) j)
    (fun a => Reg a ∧ a ≠ 35 ∧ a ≠ 42 ∧ a ≠ 44) (by decide) (by decide)
    m6 hI6.i0 hI6.i1 hI6.i3 (fun a _ b _ h => by omega) (fun a _ => by unfold Reg; omega)
    (fun j hj m7 hcj hN hF => by
      have hB7 : Base A st m7.R := hB6.congr
        (fun a ha => hF a (by unfold Reg; omega) (fun _ _ => by omega))
      have f35 : m7.R 35 = m6.R 35 := hF 35 (by simp) (fun _ _ => by omega)
      have f42 : m7.R 42 = st.r i := by
        rw [← r6]; exact hF 42 (by simp) (fun _ _ => by omega)
      have f44 : m7.R 44 = st.r i * st.r i := by
        rw [← rr6]; exact hF 44 (by simp) (fun _ _ => by omega)
      have e1 : Ad.val ⟨10, 50, 3, 52⟩ m7.N = 102 + i * n + j := by
        unfold Ad.val
        simp [hN 10 (by decide), hN 50 (by decide), hN 3 (by decide), hI6.i10, hI6.i3, c506, hcj]
      have e2 : Ad.val ⟨13, 50, 3, 52⟩ m7.N = bT m n + i * n + j := by
        unfold Ad.val
        simp [hN 13 (by decide), hN 50 (by decide), hN 3 (by decide), hI6.i13, hI6.i3, c506, hcj]
      have e3 : Ad.val ⟨11, 0, 0, 52⟩ m7.N = bx m n + j := by
        unfold Ad.val
        simp [hN 11 (by decide), hN 0 (by decide), hI6.i11, hI6.i0, hcj]
      have e4 : Ad.val ⟨12, 0, 0, 52⟩ m7.N = bV m n + j := by
        unfold Ad.val
        simp [hN 12 (by decide), hN 0 (by decide), hI6.i12, hI6.i0, hcj]
      have e5 : Ad.val ⟨21, 51, 3, 52⟩ m7.N = bE m n + (rowOff m σ + i) * n + j := by
        unfold Ad.val
        simp [hN 21 (by decide), hN 51 (by decide), hN 3 (by decide), hI6.i21, hI6.i3, c306, hcj]
      have cl := cell_lt' i.isLt hj
      have h10 := hB7.con.c0
      refine H_codeK (c := 52) (by cases σ <;> simp [wstep, sgnS, RI.ok, Ad.ok])
        (by rw [hN 0 (by decide), hI6.i0]) (by rw [hN 1 (by decide), hI6.i1])
        (by cases σ <;> simp [wstep, sgnS, cost, RI.cost]) (by decide) (fun m8 R8 N8 => ?_)
      refine ⟨?_, fun a ha hne => ?_, fun x hx => N8 x (by omega)⟩
      · have key : ext (rowU A st i σ) j
            = ((sgn σ * (m7.R (102 + i * n + j) * m7.R (bT m n + i * n + j))) / m7.R 42
                - (m7.R (102 + i * n + j) * m7.R (bT m n + i * n + j))
                    * (m7.R (102 + i * n + j) * m7.R (bT m n + i * n + j))
                    * m7.R (bx m n + j) / m7.R 44)
              * m7.R (bV m n + j) * m7.R 35 := by
          rw [hB7.abT i j hj, hB7.xx j hj, hB7.vv j hj, f35, f6, f42, f44]
          unfold bn xn vn ext rowU gradU p vind
          simp only [dif_pos hj]
          by_cases h1 : IsMedium A st i ∧ -1 ≤ u A st i σ
          · rw [if_pos h1, if_pos h1]
            by_cases h2 : (⟨j, hj⟩ : Fin n) ∈ st.V
            · rw [if_pos h2, if_pos h2]; ring
            · rw [if_neg h2, if_neg h2]; ring
          · rw [if_neg h1, if_neg h1]; ring
        rw [R8, key]
        exact run_wstep σ m7.N m7.R _ _ _ _ _ e1 e2 e3 e4 e5 (by omega) (by omega) (by omega)
          (by omega) (by omega) _ _ _ rfl rfl rfl h10 |>.trans (by ring)
      · rw [R8]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp only [wstep, List.mem_cons, List.mem_nil_iff, or_false] at hy
        unfold Reg at ha
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl <;> cases σ <;> simp only [sgnS, RI.dst, e5] <;> omega)
  refine s4.mono (fun m7 ⟨v7, F7, N7⟩ => ⟨v7, fun a ha hne => ?_, fun x hx => ?_⟩) le_rfl
  · rw [F7 a (fun h => ha h.1) hne, F6 a ha, F5 a ha, F4 a ha, F3 a ha, R2]
  · rw [N7 x (by omega), N6 x (by omega), N5 x (by omega), N4 x (by omega), N3 x (by omega),
      N2 x (by omega)]

/-! ### The gradient row and the unit rows -/

def gS : Stmt :=
  forN 50 3 (code [.load 31 ⟨16, 0, 0, 50⟩, .load 32 ⟨12, 0, 0, 50⟩, .mul 33 31 32,
    .store ⟨21, 27, 3, 50⟩ 33])

lemma gS_spec (m1 : Mem) (hI : Idx m n m1.N) (hB : Base A st m1.R) (g : Fin n → ℝ)
    (hg : ∀ j : Fin n, m1.R (bg m n + j) = g j) :
    H gS m1 (fun m2 => (∀ j < n, m2.R (bE m n + 3 * m * n + j) = ext (rowg st g) j) ∧
      (∀ a, ¬ Reg a → (∀ j < n, a ≠ bE m n + 3 * m * n + j) → m2.R a = m1.R a) ∧
      ∀ x < 50, m2.N x = m1.N x) (n * 1) := by
  have bs := bases m n
  have e0 : bE m n = bg m n + n + n * n + n * n + n + n := rfl
  refine H_map1 (c := 50) (bnd := 3) (K := n) (r := 1) (body := code _)
    (fun j => bE m n + 3 * m * n + j) (fun j => ext (rowg st g) j) Reg (by decide) (by decide)
    m1 hI.i0 hI.i1 hI.i3 (fun a _ b _ h => by omega) (fun a _ => by unfold Reg; omega)
    (fun j hj m2 hc hN hF => ?_)
  have hB2 : Base A st m2.R := hB.congr
    (fun a ha => hF a (by unfold Reg; omega) (fun _ _ => by omega))
  have e1 : Ad.val ⟨16, 0, 0, 50⟩ m2.N = bg m n + j := by
    unfold Ad.val; simp [hN 16 (by decide), hN 0 (by decide), hI.i16, hI.i0, hc]
  have e2 : Ad.val ⟨12, 0, 0, 50⟩ m2.N = bV m n + j := by
    unfold Ad.val; simp [hN 12 (by decide), hN 0 (by decide), hI.i12, hI.i0, hc]
  have e3 : Ad.val ⟨21, 27, 3, 50⟩ m2.N = bE m n + 3 * m * n + j := by
    unfold Ad.val
    simp [hN 21 (by decide), hN 27 (by decide), hN 3 (by decide), hI.i21, hI.i27, hI.i3, hc]
  have gv : m2.R (bg m n + j) = g ⟨j, hj⟩ := by
    rw [hF _ (by unfold Reg; omega) (fun _ _ => by omega)]; exact hg ⟨j, hj⟩
  refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI.i0])
    (by rw [hN 1 (by decide), hI.i1]) (by simp [cost, RI.cost]) (by decide) (fun m3 R3 N3 => ?_)
  refine ⟨?_, fun a ha hne => ?_, fun x hx => N3 x (by omega)⟩
  · have key : ext (rowg st g) j = g ⟨j, hj⟩ * vn st j := by
      unfold ext rowg vn ext vind
      rw [dif_pos hj, dif_pos hj]
      split_ifs <;> simp
    rw [R3, key, ← gv, ← hB2.vv j hj]
    simp (disch := omega) [run, List.foldl, RI.sem, e1, e2, e3, Function.update_self,
      Function.update_of_ne]
  · rw [R3]
    refine run_frame _ _ _ _ (fun y hy => ?_)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    unfold Reg at ha
    rcases hy with rfl | rfl | rfl | rfl <;> simp only [RI.dst, e3] <;> omega

def unitBody : Stmt :=
  .seq (RAM.block [.nadd 51 28 50])
  (.seq (forN 52 3 (code [.store ⟨21, 51, 3, 52⟩ 10]))
    (code [.load 31 ⟨12, 0, 0, 50⟩, .sub 32 11 31, .store ⟨21, 51, 3, 50⟩ 32]))

def unitS : Stmt := forN 50 3 unitBody

lemma unitBody_spec (i : Fin n) (m1 : Mem) (hI : Idx m n m1.N) (hB : Base A st m1.R)
    (hc : m1.N 50 = i) :
    H unitBody m1 (fun m2 =>
      (∀ j < n, m2.R (bE m n + (3 * m + 1 + i) * n + j) = ext (rowE st i) j) ∧
      (∀ a, ¬ Reg a → (∀ j < n, a ≠ bE m n + (3 * m + 1 + i) * n + j) → m2.R a = m1.R a) ∧
      ∀ x ≤ 50, m2.N x = m1.N x) 1 := by
  have bs := bases m n
  have s00 : H (RAM.block [.nadd 51 28 50]) m1 (fun m2 => m2.R = m1.R ∧
      m2.N 51 = 3 * m + 1 + i ∧ ∀ x, x ≠ 51 → m2.N x = m1.N x) 0 := by
    refine (H.block (Q := fun m2 => m2.R = m1.R ∧ m2.N 51 = 3 * m + 1 + i ∧
      ∀ x, x ≠ 51 → m2.N x = m1.N x) ⟨rfl, ?_, fun x hx => ?_⟩).mono (fun _ h => h)
      (by simp [costs, Op.cost])
    · simp only [effs, List.foldl, Op.eff, Function.update_self, hI.i28, hc]
    · simp [effs, Op.eff, Function.update_of_ne hx]
  refine (H.seq (r2 := n * 0 + 1) s00 (fun m2 ⟨R2, v30, N2⟩ => ?_)).mono (fun _ h => h) (by omega)
  have hB2 : Base A st m2.R := R2 ▸ hB
  have c50 : m2.N 50 = i := by rw [N2 50 (by decide), hc]
  have hI2 : Idx m n m2.N := hI.congr (fun x hx => N2 x (by omega))
  have s1 := H_map1 (c := 52) (bnd := 3) (K := n) (r := 0)
    (body := code [.store ⟨21, 51, 3, 52⟩ 10])
    (fun j => bE m n + (3 * m + 1 + i) * n + j) (fun _ => (0 : ℝ)) Reg (by decide) (by decide)
    m2 hI2.i0 hI2.i1 hI2.i3 (fun a _ b _ h => by omega) (fun a _ => by unfold Reg; omega)
    (fun j hj m3 hcj hN hF => by
      have e : Ad.val ⟨21, 51, 3, 52⟩ m3.N = bE m n + (3 * m + 1 + i) * n + j := by
        unfold Ad.val
        simp [hN 21 (by decide), hN 51 (by decide), hN 3 (by decide), hI2.i21, hI2.i3, v30, hcj]
      have z : m3.R 10 = 0 := by
        rw [hF 10 (by unfold Reg; omega) (fun _ _ => by omega), hB2.con.c0]
      refine H_codeK (c := 52) (by simp [RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI2.i0])
        (by rw [hN 1 (by decide), hI2.i1]) (by simp [cost, RI.cost]) (by decide)
        (fun m4 R4 N4 => ⟨?_, fun a ha hne => ?_, fun x hx => N4 x (by omega)⟩)
      · rw [R4]; simp only [run, List.foldl, RI.sem, e, z, Function.update_self]
      · rw [R4]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        rw [List.mem_singleton] at hy
        subst hy; simp only [RI.dst, e]; exact hne)
  refine H.seq s1 (fun m3 ⟨v3, F3, N3⟩ => ?_)
  have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
  have hB3 : Base A st m3.R := hB2.congr
    (fun a ha => F3 a (by unfold Reg; omega) (fun _ _ => by omega))
  have c503 : m3.N 50 = i := by rw [N3 50 (by decide), c50]
  have c303 : m3.N 51 = 3 * m + 1 + i := by rw [N3 51 (by decide), v30]
  have e1 : Ad.val ⟨12, 0, 0, 50⟩ m3.N = bV m n + i := by
    unfold Ad.val; simp [hI3.i12, hI3.i0, c503]
  have e2 : Ad.val ⟨21, 51, 3, 50⟩ m3.N = bE m n + (3 * m + 1 + i) * n + i := by
    unfold Ad.val; simp [hI3.i21, hI3.i3, c303, c503]
  have hil := i.isLt
  refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) hI3.i0 hI3.i1 (by simp [cost, RI.cost])
    (by decide) (fun m4 R4 N4 => ?_)
  have rest : ∀ a, ¬ Reg a → a ≠ bE m n + (3 * m + 1 + i) * n + i → m4.R a = m3.R a := by
    intro a ha hne
    rw [R4]
    refine run_frame _ _ _ _ (fun y hy => ?_)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    unfold Reg at ha
    rcases hy with rfl | rfl | rfl <;> simp only [RI.dst, e2] <;> omega
  refine ⟨fun j hj => ?_, fun a ha hne => ?_, fun x hx => ?_⟩
  · by_cases h : j = i
    · subst h
      have key : ext (rowE st i) i = 1 - vn st i := by
        simp only [vn, ext_fin, rowE, vind, if_true]
        split_ifs <;> norm_num
      rw [key, ← hB3.vv _ hil, ← hB3.con.c1, R4]
      simp (disch := omega) [run, List.foldl, RI.sem, e1, e2, Function.update_self,
        Function.update_of_ne]
    · have key : ext (rowE st i) j = 0 := by
        have : (⟨j, hj⟩ : Fin n) ≠ i := fun e => h (congrArg Fin.val e)
        simp [ext, hj, rowE, this]
      rw [key, rest _ (by unfold Reg; omega) (by omega), v3 j hj]
  · rw [rest a ha (hne i hil), F3 a ha hne, R2]
  · rw [N4 x (by omega), N3 x (by omega), N2 x (by omega)]

end VecBalPoly.Dev.L21
end

section
set_option autoImplicit false
set_option linter.all false

/-! The orthogonal basis, the projector `P` and the matrix `Q`. -/

namespace VecBalPoly.Dev.L21

open VecBalPoly VecBalPoly.Dev.RAM VecBalPoly.Dev.D1P MatMulTimeLP Finset Matrix

variable {m n : ℕ}

open Classical
attribute [local irreducible] Ad.val

/-! ### Short code lemmas -/

def dotkl : List RI :=
  [.load 31 ⟨21, 50, 3, 52⟩, .load 32 ⟨21, 51, 3, 52⟩, .mul 33 31 32, .add 30 30 33]

def subkl : List RI :=
  [.load 31 ⟨21, 50, 3, 52⟩, .load 32 ⟨21, 51, 3, 52⟩, .mul 33 35 32, .sub 36 31 33,
    .store ⟨21, 50, 3, 52⟩ 36]

def sqk : List RI := [.load 31 ⟨21, 50, 3, 52⟩, .mul 33 31 31, .add 30 30 33]

lemma run_dotkl (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 : ℕ) (e1 : Ad.val ⟨21, 50, 3, 52⟩ N = a1)
    (e2 : Ad.val ⟨21, 51, 3, 52⟩ N = a2) (h1 : 100 ≤ a1) (h2 : 100 ≤ a2) :
    run N dotkl R 30 = R 30 + R a1 * R a2 := by
  unfold dotkl
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e2, Function.update_self, Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma run_subkl (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 : ℕ) (e1 : Ad.val ⟨21, 50, 3, 52⟩ N = a1)
    (e2 : Ad.val ⟨21, 51, 3, 52⟩ N = a2) (h1 : 100 ≤ a1) (h2 : 100 ≤ a2) :
    run N subkl R a1 = R a1 - R 35 * R a2 := by
  unfold subkl
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e2, Function.update_self, Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma run_sqk (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 : ℕ) (e1 : Ad.val ⟨21, 50, 3, 52⟩ N = a1)
    (h1 : 100 ≤ a1) : run N sqk R 30 = R 30 + R a1 * R a1 := by
  unfold sqk
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, Function.update_self, Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma frame_code (N : ℕ → ℕ) (l : List RI) (R : ℕ → ℝ) (a : ℕ) (ha : ¬ Reg a)
    (h : ∀ x ∈ l, Reg (x.dst N) ∨ a ≠ x.dst N) : run N l R a = R a := by
  refine run_frame _ _ _ _ (fun x hx => ?_)
  rcases h x hx with h | h
  · intro e; exact ha (e ▸ h)
  · exact h

lemma const30 (m1 : Mem) (h0 : m1.N 0 = 0) (h1 : m1.N 1 = 1) :
    H (code [.const 30 0]) m1 (fun m2 => m2.R 30 = 0 ∧
      (∀ a, a ≠ 30 → m2.R a = m1.R a) ∧ ∀ x < 100, m2.N x = m1.N x) 0 := by
  refine H_codeK (c := 50) (by simp [RI.ok]) h0 h1 (by simp [cost, RI.cost]) (by decide)
    (fun m2 R2 N2 => ⟨?_, fun a ha => ?_, N2⟩)
  · rw [R2]; simp [run, RI.sem]
  · rw [R2]; simp [run, RI.sem, Function.update_of_ne ha]

/-! ### Gram–Schmidt -/

def gsProj : Stmt :=
  .seq (code [.const 30 0]) (.seq (forN 52 3 (code dotkl))
    (.seq (code [.load 34 ⟨22, 0, 0, 51⟩, .div 35 30 34]) (forN 52 3 (code subkl))))

def gsNorm : Stmt :=
  .seq (code [.const 30 0]) (.seq (forN 52 3 (code sqk)) (code [.store ⟨22, 0, 0, 50⟩ 30]))

def gsS : Stmt := forN 50 23 (.seq (forN 51 50 gsProj) gsNorm)

/-- The rows of `E` in memory. -/
def Emem (m n : ℕ) (R : ℕ → ℝ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ k < rows m n, ∀ j < n, R (bE m n + k * n + j) = f k j

lemma gsProj_spec (K L : ℕ) (hK : K < rows m n) (hL : L < K) (m1 : Mem) (hI : Idx m n m1.N)
    (c50 : m1.N 50 = K) (c51 : m1.N 51 = L) (w v : ℕ → ℝ)
    (hw : ∀ j < n, m1.R (bE m n + K * n + j) = w j)
    (hv : ∀ j < n, m1.R (bE m n + L * n + j) = v j)
    (hnrm : m1.R (bN m n + L) = dot n v v) :
    H gsProj m1 (fun m2 => (∀ j < n, m2.R (bE m n + K * n + j) = gstep n w v j) ∧
      (∀ a, ¬ Reg a → (∀ j < n, a ≠ bE m n + K * n + j) → m2.R a = m1.R a) ∧
      ∀ x ≤ 51, m2.N x = m1.N x) (n * 2 + (1 + n * 2)) := by
  have bs := bases m n
  have bsN : bN m n = bE m n + rows m n * n := rfl
  have hLr : L < rows m n := hL.trans hK
  have cK : ∀ j < n, bE m n + K * n + j < bN m n := fun j hj => by
    have := cell_lt' hK hj; omega
  have cL : ∀ j < n, bE m n + L * n + j < bN m n := fun j hj => by
    have := cell_lt' hLr hj; omega
  unfold gsProj
  refine (H.seq (r2 := n * 2 + (1 + n * 2)) (const30 m1 hI.i0 hI.i1)
    (fun m2 ⟨z2, F2, N2⟩ => ?_)).mono (fun _ h => h) (by omega)
  have hI2 : Idx m n m2.N := hI.congr (fun x hx => N2 x (by omega))
  have s1 := H_sum (c := 52) (bnd := 3) (K := n) (r := 2) (body := code dotkl) 30 (by decide)
    (fun j => w j * v j) (by decide) (by decide) m2 hI2.i0 hI2.i1 hI2.i3 z2
    (fun j hj m3 hcj hN hF => by
      have e1 : Ad.val ⟨21, 50, 3, 52⟩ m3.N = bE m n + K * n + j := by
        unfold Ad.val
        simp [hN 21 (by decide), hN 50 (by decide), hN 3 (by decide), hI2.i21, hI2.i3,
          N2 50 (by decide), c50, hcj]
      have e2 : Ad.val ⟨21, 51, 3, 52⟩ m3.N = bE m n + L * n + j := by
        unfold Ad.val
        simp [hN 21 (by decide), hN 51 (by decide), hN 3 (by decide), hI2.i21, hI2.i3,
          N2 51 (by decide), c51, hcj]
      have a1 : m3.R (bE m n + K * n + j) = w j := by
        rw [hF _ (by unfold Reg; omega), F2 _ (by omega), hw j hj]
      have a2 : m3.R (bE m n + L * n + j) = v j := by
        rw [hF _ (by unfold Reg; omega), F2 _ (by omega), hv j hj]
      refine H_codeK (c := 52) (by simp [dotkl, RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI2.i0])
        (by rw [hN 1 (by decide), hI2.i1]) (by simp [dotkl, cost, RI.cost]) (by decide)
        (fun m4 R4 N4 => ⟨?_, fun a ha => ?_, fun x hx => N4 x (by omega)⟩)
      · rw [R4, run_dotkl _ _ _ _ e1 e2 (by omega) (by omega), a1, a2]
      · rw [R4]
        refine frame_code _ _ _ _ ha (fun y hy => Or.inl ?_)
        simp only [dotkl, List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> simp only [RI.dst] <;> unfold Reg <;> omega)
  refine H.seq s1 (fun m3 ⟨v3, F3, N3⟩ => ?_)
  have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
  have s2 : H (code [.load 34 ⟨22, 0, 0, 51⟩, .div 35 30 34]) m3 (fun m4 =>
      m4.R 35 = dot n w v / dot n v v ∧ (∀ a, ¬ Reg a → m4.R a = m3.R a) ∧
      ∀ x < 100, m4.N x = m3.N x) 1 := by
    have e : Ad.val ⟨22, 0, 0, 51⟩ m3.N = bN m n + L := by
      unfold Ad.val
      simp [hI3.i22, hI3.i0, N3 51 (by decide), N2 51 (by decide), c51]
    have a1 : m3.R (bN m n + L) = dot n v v := by
      rw [F3 _ (by unfold Reg; omega), F2 _ (by omega), hnrm]
    have a2 : m3.R 30 = dot n w v := v3
    refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) hI3.i0 hI3.i1 (by simp [cost, RI.cost])
      (by decide) (fun m4 R4 N4 => ⟨?_, fun a ha => ?_, N4⟩)
    · rw [R4]
      simp (disch := omega) [run, List.foldl, RI.sem, e, a1, a2, Function.update_self,
        Function.update_of_ne]
    · rw [R4]
      refine frame_code _ _ _ _ ha (fun y hy => Or.inl ?_)
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl <;> simp only [RI.dst] <;> unfold Reg <;> omega
  refine H.seq s2 (fun m4 ⟨v4, F4, N4⟩ => ?_)
  have hI4 : Idx m n m4.N := hI3.congr (fun x hx => N4 x (by omega))
  have s3 := H_map1 (c := 52) (bnd := 3) (K := n) (r := 2) (body := code subkl)
    (fun j => bE m n + K * n + j) (fun j => gstep n w v j) (fun a => Reg a ∧ a ≠ 35)
    (by decide) (by decide) m4 hI4.i0 hI4.i1 hI4.i3 (fun a _ b _ h => by omega)
    (fun a _ => by unfold Reg; omega)
    (fun j hj m5 hcj hN hF => by
      have e1 : Ad.val ⟨21, 50, 3, 52⟩ m5.N = bE m n + K * n + j := by
        unfold Ad.val
        simp [hN 21 (by decide), hN 50 (by decide), hN 3 (by decide), hI4.i21, hI4.i3,
          N4 50 (by decide), N3 50 (by decide), N2 50 (by decide), c50, hcj]
      have e2 : Ad.val ⟨21, 51, 3, 52⟩ m5.N = bE m n + L * n + j := by
        unfold Ad.val
        simp [hN 21 (by decide), hN 51 (by decide), hN 3 (by decide), hI4.i21, hI4.i3,
          N4 51 (by decide), N3 51 (by decide), N2 51 (by decide), c51, hcj]
      have a1 : m5.R (bE m n + K * n + j) = w j := by
        rw [hF _ (by unfold Reg; omega) (fun i hi => by omega), F4 _ (by unfold Reg; omega),
          F3 _ (by unfold Reg; omega), F2 _ (by omega), hw j hj]
      have a2 : m5.R (bE m n + L * n + j) = v j := by
        have h1 := cell_lt' hL hj
        rw [hF _ (by unfold Reg; omega) (fun i hi => by omega), F4 _ (by unfold Reg; omega),
          F3 _ (by unfold Reg; omega), F2 _ (by omega), hv j hj]
      have a3 : m5.R 35 = dot n w v / dot n v v := by
        rw [hF 35 (by simp) (fun i _ => by omega), v4]
      refine H_codeK (c := 52) (by simp [subkl, RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI4.i0])
        (by rw [hN 1 (by decide), hI4.i1]) (by simp [subkl, cost, RI.cost]) (by decide)
        (fun m6 R6 N6 => ⟨?_, fun a ha hne => ?_, fun x hx => N6 x (by omega)⟩)
      · rw [R6, run_subkl _ _ _ _ e1 e2 (by omega) (by omega), a1, a2, a3]
        rfl
      · rw [R6]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp only [subkl, List.mem_cons, List.mem_nil_iff, or_false] at hy
        unfold Reg at ha
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp only [RI.dst, e1] <;> omega)
  refine s3.mono (fun m5 ⟨v5, F5, N5⟩ => ⟨v5, fun a ha hne => ?_, fun x hx => ?_⟩) le_rfl
  · rw [F5 a (fun h => ha h.1) hne, F4 a ha, F3 a ha, F2 a (by unfold Reg at ha; omega)]
  · rw [N5 x (by omega), N4 x (by omega), N3 x (by omega), N2 x (by omega)]

lemma gsNorm_spec (K : ℕ) (hK : K < rows m n) (m1 : Mem) (hI : Idx m n m1.N)
    (c50 : m1.N 50 = K) (w : ℕ → ℝ) (hw : ∀ j < n, m1.R (bE m n + K * n + j) = w j) :
    H gsNorm m1 (fun m2 => m2.R (bN m n + K) = dot n w w ∧
      (∀ a, ¬ Reg a → a ≠ bN m n + K → m2.R a = m1.R a) ∧ ∀ x ≤ 51, m2.N x = m1.N x)
      (n * 2) := by
  have bs := bases m n
  have bsN : bN m n = bE m n + rows m n * n := rfl
  have cK : ∀ j < n, bE m n + K * n + j < bN m n := fun j hj => by
    have := cell_lt' hK hj; omega
  unfold gsNorm
  refine (H.seq (r2 := n * 2 + 0) (const30 m1 hI.i0 hI.i1)
    (fun m2 ⟨z2, F2, N2⟩ => ?_)).mono (fun _ h => h) (by omega)
  have hI2 : Idx m n m2.N := hI.congr (fun x hx => N2 x (by omega))
  have s1 := H_sum (c := 52) (bnd := 3) (K := n) (r := 2) (body := code sqk) 30 (by decide)
    (fun j => w j * w j) (by decide) (by decide) m2 hI2.i0 hI2.i1 hI2.i3 z2
    (fun j hj m3 hcj hN hF => by
      have e1 : Ad.val ⟨21, 50, 3, 52⟩ m3.N = bE m n + K * n + j := by
        unfold Ad.val
        simp [hN 21 (by decide), hN 50 (by decide), hN 3 (by decide), hI2.i21, hI2.i3,
          N2 50 (by decide), c50, hcj]
      have a1 : m3.R (bE m n + K * n + j) = w j := by
        rw [hF _ (by unfold Reg; omega), F2 _ (by omega), hw j hj]
      refine H_codeK (c := 52) (by simp [sqk, RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI2.i0])
        (by rw [hN 1 (by decide), hI2.i1]) (by simp [sqk, cost, RI.cost]) (by decide)
        (fun m4 R4 N4 => ⟨?_, fun a ha => ?_, fun x hx => N4 x (by omega)⟩)
      · rw [R4, run_sqk _ _ _ e1 (by omega), a1]
      · rw [R4]
        refine frame_code _ _ _ _ ha (fun y hy => Or.inl ?_)
        simp only [sqk, List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp only [RI.dst] <;> unfold Reg <;> omega)
  refine H.seq s1 (fun m3 ⟨v3, F3, N3⟩ => ?_)
  have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
  have e : Ad.val ⟨22, 0, 0, 50⟩ m3.N = bN m n + K := by
    unfold Ad.val
    simp [hI3.i22, hI3.i0, N3 50 (by decide), N2 50 (by decide), c50]
  refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) hI3.i0 hI3.i1 (by simp [cost, RI.cost])
    (by decide) (fun m4 R4 N4 => ⟨?_, fun a ha hne => ?_, fun x hx => ?_⟩)
  · rw [R4]
    simp only [run, List.foldl, RI.sem, e, Function.update_self]
    exact v3
  · rw [R4]
    simp only [run, List.foldl, RI.sem, e, Function.update_of_ne hne]
    rw [F3 a ha, F2 a (by unfold Reg at ha; omega)]
  · rw [N4 x (by omega), N3 x (by omega), N2 x (by omega)]

def gsCost (m n : ℕ) : ℕ := rows m n * (rows m n * (n * 2 + (1 + n * 2)) + n * 2)

lemma gsS_spec (m1 : Mem) (hI : Idx m n m1.N) (e : ℕ → ℕ → ℝ) (he : Emem m n m1.R e) :
    H gsS m1 (fun m2 => Emem m n m2.R (gsOut n e (rows m n)) ∧
      (∀ k < rows m n, m2.R (bN m n + k) = dot n (basis n e k) (basis n e k)) ∧
      (∀ a, ¬ Reg a → ¬ (bE m n ≤ a ∧ a < bP m n) → m2.R a = m1.R a) ∧
      ∀ x < 50, m2.N x = m1.N x) (gsCost m n) := by
  have bs := bases m n
  have bsN : bN m n = bE m n + rows m n * n := rfl
  have bsP : bP m n = bN m n + rows m n := rfl
  have cE : ∀ k < rows m n, ∀ j < n, bE m n + k * n + j < bN m n := fun k hk j hj => by
    have := cell_lt' hk hj; omega
  have main := H_forR (c := 50) (bnd := 23) (K := rows m n)
    (r := rows m n * (n * 2 + (1 + n * 2)) + n * 2) (body := .seq (forN 51 50 gsProj) gsNorm)
    (fun K R => Emem m n R (gsOut n e K) ∧
      (∀ k < K, R (bN m n + k) = dot n (basis n e k) (basis n e k)) ∧
      (∀ a, ¬ Reg a → ¬ (bE m n ≤ a ∧ a < bP m n) → R a = m1.R a))
    (by decide) (by decide) m1 hI.i0 hI.i1 hI.i23
    ⟨he, fun k hk => absurd hk (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun K hK m2 hJ hcK hN => by
      obtain ⟨JE, JN, JF⟩ := hJ
      have hI2 : Idx m n m2.N := hI.congr (fun x hx => hN x (by omega))
      -- the loop over the earlier rows
      have inner := H_forR (c := 51) (bnd := 50) (K := K) (r := n * 2 + (1 + n * 2))
        (body := gsProj)
        (fun L R => (∀ j < n, R (bE m n + K * n + j)
              = gsIn n (gsOut n e K) (gsOut n e K K) L j) ∧
          (∀ a, ¬ Reg a → (∀ j < n, a ≠ bE m n + K * n + j) → R a = m2.R a))
        (by decide) (by decide) m2 hI2.i0 hI2.i1 hcK
        ⟨fun j hj => JE K hK j hj, fun _ _ _ => rfl⟩
        (fun L hL m3 hJ3 hcL hN3 => by
          obtain ⟨J3E, J3F⟩ := hJ3
          have hI3 : Idx m n m3.N := hI2.congr (fun x hx => hN3 x (by omega))
          have hLr : L < rows m n := hL.trans hK
          have eL : gsOut n e K L = basis n e L := gsOut_lt n e K L hL
          have other : ∀ k < rows m n, k ≠ K → ∀ j < n,
              m3.R (bE m n + k * n + j) = gsOut n e K k j := by
            intro k hk hne j hj
            have := cE k hk j hj
            rw [J3F _ (by unfold Reg; omega) (fun j' hj' h => ?_), JE k hk j hj]
            exact hne (cell_inj' hj hj' (show k * n + j = K * n + j' by omega)).1
          have hnrm : m3.R (bN m n + L) = dot n (gsOut n e K L) (gsOut n e K L) := by
            rw [J3F _ (by unfold Reg; omega) (fun j' hj' h => by
              have := cE K hK j' hj'; omega), JN L hL, eL]
          refine (gsProj_spec K L hK hL m3 hI3 (by rw [hN3 50 (by decide), hcK]) hcL
            (gsIn n (gsOut n e K) (gsOut n e K K) L) (gsOut n e K L) J3E
            (fun j hj => other L hLr (by omega) j hj) hnrm).mono
            (fun m4 ⟨v4, F4, N4⟩ => ⟨⟨fun j hj => v4 j hj, fun a ha hne => by
              rw [F4 a ha hne, J3F a ha hne]⟩, N4⟩) le_rfl)
      refine (H.seq (r2 := n * 2) (inner.mono (fun _ h => h) (Nat.mul_le_mul_right _ hK.le))
        (fun m3 ⟨⟨v3, F3⟩, N3⟩ => ?_))
      have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
      have eK : gsIn n (gsOut n e K) (gsOut n e K K) K = basis n e K := by
        have : basis n e K = gsOut n e (K + 1) K := rfl
        rw [this]; simp [gsOut]
      refine (gsNorm_spec K hK m3 hI3 (by rw [N3 50 (by decide), hcK])
        (basis n e K) (fun j hj => by rw [v3 j hj, eK])).mono
        (fun m4 ⟨v4, F4, N4⟩ => ⟨⟨?_, ?_, ?_⟩, fun x hx => by
          rw [N4 x (by omega), N3 x (by omega)]⟩) le_rfl
      · intro k hk j hj
        have h1 := cE k hk j hj
        rw [F4 _ (by unfold Reg; omega) (by omega)]
        by_cases h : k = K
        · subst h
          rw [v3 j hj]
          simp [gsOut]
        · rw [F3 _ (by unfold Reg; omega) (fun j' hj' e' =>
              h (cell_inj' hj hj' (show k * n + j = K * n + j' by omega)).1), JE k hk j hj]
          simp only [gsOut]
          rw [Function.update_of_ne h]
      · intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
        · rw [F4 _ (by unfold Reg; omega) (by omega),
            F3 _ (by unfold Reg; omega) (fun j' hj' e' => by
              have := cE K hK j' hj'; omega), JN k h]
        · subst h; exact v4
      · intro a ha hne
        rw [F4 a ha (by omega), F3 a ha (fun j hj e' => by
          have := cE K hK j hj; omega), JF a ha hne])
  exact main.mono (fun m2 ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩) le_rfl

/-! ### Matrix loops -/

def matS (bnd : ℕ) (term fin : List RI) : Stmt :=
  forN 50 3 (forN 51 3 (.seq (code [.const 30 0]) (.seq (forN 52 bnd (code term)) (code fin))))

/-- `for j, l < n: T[j, l] := val j l`, where `val` is computed from an accumulated sum. -/
lemma matS_spec (bnd K base rt rf : ℕ) (term fin : List RI) (f : ℕ → ℕ → ℕ → ℝ)
    (val : ℕ → ℕ → ℝ) (hb : bnd < 30) (m1 : Mem) (hI : Idx m n m1.N) (hK : m1.N bnd = K)
    (hbase : 100 ≤ base)
    (tok : ∀ x ∈ term, x.ok) (fok : ∀ x ∈ fin, x.ok) (tc : cost term ≤ rt) (fc : cost fin ≤ rf)
    (hterm : ∀ j < n, ∀ l < n, ∀ k < K, ∀ m3 : Mem, Idx m n m3.N → m3.N 50 = j → m3.N 51 = l →
      m3.N 52 = k → (∀ a, ¬ Reg a → ¬ (base ≤ a ∧ a < base + n * n) → m3.R a = m1.R a) →
      run m3.N term m3.R 30 = m3.R 30 + f j l k ∧
        (∀ a, ¬ Reg a → run m3.N term m3.R a = m3.R a))
    (hfin : ∀ j < n, ∀ l < n, ∀ m3 : Mem, Idx m n m3.N → m3.N 50 = j → m3.N 51 = l →
      (∀ a, ¬ Reg a → ¬ (base ≤ a ∧ a < base + n * n) → m3.R a = m1.R a) →
      m3.R 30 = ∑ k ∈ range K, f j l k →
      run m3.N fin m3.R (base + j * n + l) = val j l ∧
        (∀ a, ¬ Reg a → a ≠ base + j * n + l → run m3.N fin m3.R a = m3.R a)) :
    H (matS bnd term fin) m1 (fun m2 => (∀ j < n, ∀ l < n, m2.R (base + j * n + l) = val j l) ∧
      (∀ a, ¬ Reg a → ¬ (base ≤ a ∧ a < base + n * n) → m2.R a = m1.R a) ∧
      ∀ x < 50, m2.N x = m1.N x) (n * (n * (K * rt + rf))) := by
  have main := H_map2 (ci := 50) (cj := 51) (bi := 3) (bj := 3) (K := n) (L := n)
    (r := K * rt + rf)
    (body := .seq (code [.const 30 0]) (.seq (forN 52 bnd (code term)) (code fin)))
    (fun j l => base + j * n + l) val Reg (by decide) (by decide) (by decide) (by decide)
    m1 hI.i0 hI.i1 hI.i3 hI.i3
    (fun i _ j hj i' _ j' hj' h => cell_inj' hj hj' (by omega))
    (fun i _ j _ => by unfold Reg; omega)
    (fun j hj l hl m2 hc1 hc2 hN hF => by
      have hI2 : Idx m n m2.N := hI.congr (fun x hx => hN x (by omega))
      have F2 : ∀ a, ¬ Reg a → ¬ (base ≤ a ∧ a < base + n * n) → m2.R a = m1.R a := by
        intro a ha hne
        refine hF a ha (fun i' hi' j' hj' _ e => ?_)
        have := cell_lt' hi' hj'
        omega
      refine (H.seq (r2 := K * rt + rf) (const30 m2 hI2.i0 hI2.i1)
        (fun m3 ⟨z3, F3, N3⟩ => ?_)).mono (fun _ h => h) (by omega)
      have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
      have s1 := H_sum (c := 52) (bnd := bnd) (K := K) (r := rt) (body := code term) 30
        (by decide) (fun k => f j l k) (by decide) (by omega) m3 hI3.i0 hI3.i1
        (by rw [N3 bnd (by omega), hN bnd (by omega), hK]) z3
        (fun k hk m4 hck hN4 hF4 => by
          have hI4 : Idx m n m4.N := hI3.congr (fun x hx => hN4 x (by omega))
          obtain ⟨t1, t2⟩ := hterm j hj l hl k hk m4 hI4
            (by rw [hN4 50 (by decide), N3 50 (by decide), hc1])
            (by rw [hN4 51 (by decide), N3 51 (by decide), hc2]) hck
            (fun a ha hne => by
              rw [hF4 a ha, F3 a (by unfold Reg at ha; omega), F2 a ha hne])
          exact H_codeK (c := 52) tok hI4.i0 hI4.i1 tc (by decide)
            (fun m5 R5 N5 => ⟨by rw [R5]; exact t1, fun a ha => by rw [R5]; exact t2 a ha,
              fun x hx => N5 x (by omega)⟩))
      refine H.seq s1 (fun m4 ⟨v4, F4, N4⟩ => ?_)
      have hI4 : Idx m n m4.N := hI3.congr (fun x hx => N4 x (by omega))
      obtain ⟨t1, t2⟩ := hfin j hj l hl m4 hI4
        (by rw [N4 50 (by decide), N3 50 (by decide), hc1])
        (by rw [N4 51 (by decide), N3 51 (by decide), hc2])
        (fun a ha hne => by rw [F4 a ha, F3 a (by unfold Reg at ha; omega), F2 a ha hne]) v4
      refine H_codeK (c := 52) fok hI4.i0 hI4.i1 fc (by decide)
        (fun m5 R5 N5 => ⟨by rw [R5]; exact t1, fun a ha hne => ?_, fun x hx => ?_⟩)
      · rw [R5, t2 a ha hne, F4 a ha, F3 a (by unfold Reg at ha; omega)]
      · rw [N5 x (by omega), N4 x (by omega), N3 x (by omega)])
  refine main.mono (fun m2 ⟨v, F, N⟩ => ⟨v, fun a ha hne => F a ha (fun i hi j hj e => ?_), N⟩)
    le_rfl
  have := cell_lt' hi hj
  omega

/-- Add `1` to the diagonal of the `n × n` array whose base is in the index cell `b`. -/
def diagS (b : ℕ) : Stmt :=
  forN 50 3 (code [.load 31 ⟨b, 50, 3, 50⟩, .add 31 31 11, .store ⟨b, 50, 3, 50⟩ 31])

lemma diagS_spec (b base : ℕ) (hb : b < 30) (hbase : 100 ≤ base) (m1 : Mem) (hI : Idx m n m1.N)
    (hB : m1.N b = base) (h11 : m1.R 11 = 1) (M : ℕ → ℕ → ℝ)
    (hM : ∀ j < n, ∀ l < n, m1.R (base + j * n + l) = M j l) :
    H (diagS b) m1 (fun m2 =>
      (∀ j < n, ∀ l < n, m2.R (base + j * n + l) = M j l + if j = l then 1 else 0) ∧
      (∀ a, ¬ Reg a → ¬ (base ≤ a ∧ a < base + n * n) → m2.R a = m1.R a) ∧
      ∀ x < 50, m2.N x = m1.N x) (n * 1) := by
  have main := H_map1 (c := 50) (bnd := 3) (K := n) (r := 1)
    (body := code [.load 31 ⟨b, 50, 3, 50⟩, .add 31 31 11, .store ⟨b, 50, 3, 50⟩ 31])
    (fun j => base + j * n + j) (fun j => M j j + 1) Reg (by decide) (by decide)
    m1 hI.i0 hI.i1 hI.i3 (fun i hi j hj h => (cell_inj' hi hj (by omega)).1)
    (fun i _ => by unfold Reg; omega)
    (fun j hj m2 hc hN hF => by
      have e : Ad.val ⟨b, 50, 3, 50⟩ m2.N = base + j * n + j := by
        unfold Ad.val
        simp [hN b (by omega), hN 3 (by decide), hB, hI.i3, hc]
      have cl := cell_lt' hj hj
      have a1 : m2.R (base + j * n + j) = M j j := by
        rw [hF _ (by unfold Reg; omega) (fun i hi h => ?_), hM j hj j hj]
        have := (cell_inj' hj (hi.trans hj) (show j * n + j = i * n + i by omega)).1
        omega
      have a2 : m2.R 11 = 1 := by
        rw [hF 11 (by unfold Reg; omega) (fun _ _ => by omega), h11]
      refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]; omega) (by rw [hN 0 (by decide), hI.i0])
        (by rw [hN 1 (by decide), hI.i1]) (by simp [cost, RI.cost]) (by decide)
        (fun m3 R3 N3 => ⟨?_, fun a ha hne => ?_, fun x hx => N3 x (by omega)⟩)
      · rw [R3]
        simp (disch := omega) [run, List.foldl, RI.sem, e, a1, a2, Function.update_self,
          Function.update_of_ne]
      · rw [R3]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        unfold Reg at ha
        rcases hy with rfl | rfl | rfl <;> simp only [RI.dst, e] <;> omega)
  refine main.mono (fun m2 ⟨v, F, N⟩ => ⟨fun j hj l hl => ?_, fun a ha hne => ?_, N⟩) le_rfl
  · by_cases h : j = l
    · subst h; rw [if_pos rfl]; exact v j hj
    · have cl := cell_lt' hj hl
      rw [if_neg h, add_zero, F _ (by unfold Reg; omega) (fun i hi e => ?_), hM j hj l hl]
      have := cell_inj' hl hi (show j * n + l = i * n + i by omega)
      omega
  · refine F a ha (fun i hi e => ?_)
    have := cell_lt' hi hi
    omega

/-! ### `P` and `Q` -/

def pterm : List RI :=
  [.load 31 ⟨21, 52, 3, 50⟩, .load 32 ⟨21, 52, 3, 51⟩, .mul 33 31 32, .load 34 ⟨22, 0, 0, 52⟩,
    .div 35 33 34, .add 30 30 35]

def pfin : List RI := [.sub 36 10 30, .store ⟨24, 50, 3, 51⟩ 36]

def mterm : List RI :=
  [.load 31 ⟨17, 50, 3, 52⟩, .load 32 ⟨12, 0, 0, 50⟩, .mul 33 31 32, .load 34 ⟨12, 0, 0, 52⟩,
    .mul 35 33 34, .load 36 ⟨24, 52, 3, 51⟩, .mul 37 35 36, .add 30 30 37]

def mfin : List RI :=
  [.load 34 ⟨24, 50, 3, 51⟩, .mul 35 16 34, .add 36 30 35, .store ⟨25, 50, 3, 51⟩ 36]

def qterm : List RI :=
  [.load 31 ⟨24, 50, 3, 52⟩, .load 32 ⟨25, 52, 3, 51⟩, .mul 33 31 32, .add 30 30 33]

def qfin : List RI :=
  [.load 34 ⟨24, 50, 3, 51⟩, .sub 35 30 34, .store ⟨18, 50, 3, 51⟩ 35]

lemma run_pterm (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 a3 : ℕ) (e1 : Ad.val ⟨21, 52, 3, 50⟩ N = a1)
    (e2 : Ad.val ⟨21, 52, 3, 51⟩ N = a2) (e3 : Ad.val ⟨22, 0, 0, 52⟩ N = a3)
    (h1 : 100 ≤ a1) (h2 : 100 ≤ a2) (h3 : 100 ≤ a3) :
    run N pterm R 30 = R 30 + R a1 * R a2 / R a3 := by
  unfold pterm
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e2, e3, Function.update_self,
      Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma run_pfin (N : ℕ → ℕ) (R : ℕ → ℝ) (a : ℕ) (e : Ad.val ⟨24, 50, 3, 51⟩ N = a)
    (h : 100 ≤ a) : run N pfin R a = R 10 - R 30 := by
  unfold pfin
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e, Function.update_self, Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma run_mterm (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 a3 a4 : ℕ)
    (e1 : Ad.val ⟨17, 50, 3, 52⟩ N = a1) (e2 : Ad.val ⟨12, 0, 0, 50⟩ N = a2)
    (e3 : Ad.val ⟨12, 0, 0, 52⟩ N = a3) (e4 : Ad.val ⟨24, 52, 3, 51⟩ N = a4)
    (h1 : 100 ≤ a1) (h2 : 100 ≤ a2) (h3 : 100 ≤ a3) (h4 : 100 ≤ a4) :
    run N mterm R 30 = R 30 + R a1 * R a2 * R a3 * R a4 := by
  unfold mterm
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e2, e3, e4, Function.update_self,
      Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma run_mfin (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 : ℕ) (e1 : Ad.val ⟨24, 50, 3, 51⟩ N = a1)
    (e2 : Ad.val ⟨25, 50, 3, 51⟩ N = a2) (h1 : 100 ≤ a1) (h2 : 100 ≤ a2) :
    run N mfin R a2 = R 30 + R 16 * R a1 := by
  unfold mfin
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e2, Function.update_self, Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma run_qterm (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 : ℕ) (e1 : Ad.val ⟨24, 50, 3, 52⟩ N = a1)
    (e2 : Ad.val ⟨25, 52, 3, 51⟩ N = a2) (h1 : 100 ≤ a1) (h2 : 100 ≤ a2) :
    run N qterm R 30 = R 30 + R a1 * R a2 := by
  unfold qterm
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e2, Function.update_self, Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma run_qfin (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 : ℕ) (e1 : Ad.val ⟨24, 50, 3, 51⟩ N = a1)
    (e2 : Ad.val ⟨18, 50, 3, 51⟩ N = a2) (h1 : 100 ≤ a1) (h2 : 100 ≤ a2) :
    run N qfin R a2 = R 30 - R a1 := by
  unfold qfin
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e2, Function.update_self, Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

end VecBalPoly.Dev.L21
end

section
set_option autoImplicit false
set_option linter.all false

/-! The assembled programs `g1` and `g2`. -/

namespace VecBalPoly.Dev.L21

open VecBalPoly VecBalPoly.Dev.RAM VecBalPoly.Dev.D1P MatMulTimeLP Finset Matrix

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n}

open Classical
attribute [local irreducible] Ad.val

def zeroIf : Stmt := .ite (.nlt 2 1) zeroS .skip

def pqS : Stmt :=
  .seq (matS 23 pterm pfin) (.seq (diagS 24)
    (.seq (matS 3 mterm mfin) (.seq (matS 3 qterm qfin) (diagS 18))))

def rowsS : Stmt := .seq largeS (.seq (medS true) (.seq (medS false) (.seq gS unitS)))

def g1 : Stmt :=
  .seq decode (.seq idxS (.seq conS (.seq zeroIf (.seq rowsS (.seq gsS pqS)))))

def rowsCost (m n : ℕ) : ℕ :=
  m * (n * 3 + (1 + n * 2)) + (m * (n * 9 + (8 + (3 + n * 9)))
    + (m * (n * 9 + (8 + (3 + n * 9))) + (n * 1 + n * 1)))

def pqCost (m n : ℕ) : ℕ :=
  n * (n * (rows m n * 3 + 1)) + (n * 1 + (n * (n * (n * 4 + 2)) + (n * (n * (n * 2 + 1)) + n * 1)))

def g1Cost (m n : ℕ) : ℕ :=
  (10 * (m + n) + 30) + (0 + (4 + ((n * 1 + (n * (n * 0) + n * 0) + 0)
    + (rowsCost m n + (gsCost m n + pqCost m n)))))

lemma rowsS_spec (m1 : Mem) (hI : Idx m n m1.N) (hB : Base A st m1.R) (g : Fin n → ℝ)
    (hg : ∀ j : Fin n, m1.R (bg m n + j) = g j) :
    H rowsS m1 (fun m2 => Emem m n m2.R (erow A st g) ∧
      (∀ a, ¬ Reg a → ¬ (bE m n ≤ a ∧ a < bN m n) → m2.R a = m1.R a) ∧
      ∀ x < 50, m2.N x = m1.N x) (rowsCost m n) := by
  have bs := bases m n
  have bsN : bN m n = bE m n + rows m n * n := rfl
  have hrows : rows m n = 3 * m + 1 + n := rfl
  have cE : ∀ k < rows m n, ∀ j < n, bE m n + k * n + j < bN m n := fun k hk j hj => by
    have := cell_lt' hk hj; omega
  have base_of : ∀ (m3 m2 : Mem), Base A st m2.R →
      (∀ a, ¬ Reg a → ¬ (bE m n ≤ a ∧ a < bN m n) → m3.R a = m2.R a) → Base A st m3.R :=
    fun m3 m2 h f => h.congr (fun a ha => f a (by unfold Reg; omega) (by omega))
  unfold rowsS rowsCost
  -- large rows
  have L := H_mapRow (c := 50) (bnd := 2) (K := m) (L := n) (r := n * 3 + (1 + n * 2))
    (body := largeBody) (fun i j => bE m n + i * n + j)
    (fun i j => erow A st g i j) (by decide) (by decide) m1 hI.i0 hI.i1 hI.i2
    (fun i _ j hj i' _ j' hj' h => (cell_inj' hj hj' (by omega)).1)
    (fun i _ j _ => by unfold Reg; omega)
    (fun i hi m2 hc hN hF => by
      have hI2 : Idx m n m2.N := hI.congr (fun x hx => hN x (by omega))
      have hB2 : Base A st m2.R := hB.congr (fun a ha => hF a (by unfold Reg; omega)
        (fun i' _ j _ => by omega))
      refine (largeBody_spec ⟨i, hi⟩ m2 hI2 hB2 hc).mono (fun m3 ⟨v, F, N⟩ => ⟨?_, F, N⟩) le_rfl
      intro j hj
      rw [v j hj, ← erow_L A st g ⟨i, hi⟩])
  refine H.seq (Q := _) (L.mono (fun m2 h => h) le_rfl) (fun m2 ⟨v2, F2, N2⟩ => ?_)
  have F2' : ∀ a, ¬ Reg a → ¬ (bE m n ≤ a ∧ a < bN m n) → m2.R a = m1.R a := fun a ha hne =>
    F2 a ha (fun i hi j hj e => by
      have := cE i (by omega) j hj
      omega)
  have hI2 : Idx m n m2.N := hI.congr (fun x hx => N2 x (by omega))
  have hB2 : Base A st m2.R := base_of _ _ hB F2'
  -- medium rows
  have med : ∀ (σ : Bool) (m2 : Mem), Idx m n m2.N → Base A st m2.R →
      H (medS σ) m2 (fun m3 =>
        (∀ i < m, ∀ j < n, m3.R (bE m n + (rowOff m σ + i) * n + j)
          = erow A st g (rowOff m σ + i) j) ∧
        (∀ a, ¬ Reg a → (∀ i < m, ∀ j < n, a ≠ bE m n + (rowOff m σ + i) * n + j) →
          m3.R a = m2.R a) ∧ ∀ x < 50, m3.N x = m2.N x)
        (m * (n * 9 + (8 + (3 + n * 9)))) := by
    intro σ m2 hI2 hB2
    exact H_mapRow (c := 50) (bnd := 2) (K := m) (L := n) (r := n * 9 + (8 + (3 + n * 9)))
      (body := medBody σ) (fun i j => bE m n + (rowOff m σ + i) * n + j)
      (fun i j => erow A st g (rowOff m σ + i) j) (by decide) (by decide) m2 hI2.i0 hI2.i1 hI2.i2
      (fun i _ j hj i' _ j' hj' h => by
        have := (cell_inj' hj hj'
          (show (rowOff m σ + i) * n + j = (rowOff m σ + i') * n + j' by omega)).1
        omega)
      (fun i _ j _ => by unfold Reg; omega)
      (fun i hi m3 hc hN hF => by
        have hI3 : Idx m n m3.N := hI2.congr (fun x hx => hN x (by omega))
        have hB3 : Base A st m3.R := hB2.congr (fun a ha => hF a (by unfold Reg; omega)
          (fun i' _ j _ => by omega))
        refine (medBody_spec σ ⟨i, hi⟩ m3 hI3 hB3 hc).mono (fun m4 ⟨v, F, N⟩ => ⟨?_, F, N⟩) le_rfl
        intro j hj
        rw [v j hj]
        cases σ
        · rw [show rowOff m false = m + m from rfl, erow_f A st g ⟨i, hi⟩]
        · rw [show rowOff m true = m from rfl, erow_t A st g ⟨i, hi⟩])
  have offlt : ∀ σ : Bool, ∀ i < m, rowOff m σ + i < 3 * m := by
    intro σ i hi
    cases σ <;> simp only [rowOff] <;> omega
  have medF : ∀ (σ : Bool) (m3 m2 : Mem), (∀ a, ¬ Reg a →
      (∀ i < m, ∀ j < n, a ≠ bE m n + (rowOff m σ + i) * n + j) → m3.R a = m2.R a) →
      ∀ a, ¬ Reg a → ¬ (bE m n ≤ a ∧ a < bN m n) → m3.R a = m2.R a := by
    intro σ m3 m2 F a ha hne
    refine F a ha (fun i hi j hj e => ?_)
    have := offlt σ i hi
    have := cE (rowOff m σ + i) (by omega) j hj
    omega
  refine H.seq (med true m2 hI2 hB2) (fun m3 ⟨v3, F3, N3⟩ => ?_)
  have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
  have hB3 : Base A st m3.R := base_of _ _ hB2 (medF true _ _ F3)
  refine H.seq (med false m3 hI3 hB3) (fun m4 ⟨v4, F4, N4⟩ => ?_)
  have hI4 : Idx m n m4.N := hI3.congr (fun x hx => N4 x (by omega))
  have hB4 : Base A st m4.R := base_of _ _ hB3 (medF false _ _ F4)
  have F4' : ∀ a, ¬ Reg a → ¬ (bE m n ≤ a ∧ a < bN m n) → m4.R a = m1.R a := fun a ha hne => by
    rw [medF false _ _ F4 a ha hne, medF true _ _ F3 a ha hne, F2' a ha hne]
  have hg4 : ∀ j : Fin n, m4.R (bg m n + j) = g j := fun j => by
    have := j.isLt
    have bsH : bH m n = bg m n + n := rfl
    rw [F4' _ (by unfold Reg; omega) (by omega)]
    exact hg j
  refine H.seq (gS_spec m4 hI4 hB4 g hg4) (fun m5 ⟨v5, F5, N5⟩ => ?_)
  have e3 : bE m n + 3 * m * n = bE m n + (3 * m) * n := rfl
  have F5' : ∀ a, ¬ Reg a → ¬ (bE m n ≤ a ∧ a < bN m n) → m5.R a = m4.R a := fun a ha hne =>
    F5 a ha (fun j hj e => by
      have := cE (3 * m) (by omega) j hj
      omega)
  have hI5 : Idx m n m5.N := hI4.congr (fun x hx => N5 x (by omega))
  have hB5 : Base A st m5.R := base_of _ _ hB4 F5'
  have U := H_mapRow (c := 50) (bnd := 3) (K := n) (L := n) (r := 1) (body := unitBody)
    (fun i j => bE m n + (3 * m + 1 + i) * n + j) (fun i j => erow A st g (3 * m + 1 + i) j)
    (by decide) (by decide) m5 hI5.i0 hI5.i1 hI5.i3
    (fun i _ j hj i' _ j' hj' h => by
      have := (cell_inj' hj hj'
        (show (3 * m + 1 + i) * n + j = (3 * m + 1 + i') * n + j' by omega)).1
      omega)
    (fun i _ j _ => by unfold Reg; omega)
    (fun i hi m6 hc hN hF => by
      have hI6 : Idx m n m6.N := hI5.congr (fun x hx => hN x (by omega))
      have hB6 : Base A st m6.R := hB5.congr (fun a ha => hF a (by unfold Reg; omega)
        (fun i' _ j _ => by omega))
      refine (unitBody_spec ⟨i, hi⟩ m6 hI6 hB6 hc).mono (fun m7 ⟨v, F, N⟩ => ⟨?_, F, N⟩) le_rfl
      intro j hj
      rw [v j hj, ← erow_E A st g ⟨i, hi⟩])
  refine U.mono (fun m6 ⟨v6, F6, N6⟩ => ⟨?_, fun a ha hne => ?_, fun x hx => ?_⟩) le_rfl
  · intro k hk j hj
    have ck := cE k hk j hj
    -- which block is `k` in
    have nU : k < 3 * m + 1 → m6.R (bE m n + k * n + j) = m5.R (bE m n + k * n + j) := by
      intro h
      refine F6 _ (by unfold Reg; omega) (fun i hi j' hj' e => ?_)
      have := (cell_inj' hj hj' (show k * n + j = (3 * m + 1 + i) * n + j' by omega)).1
      omega
    have ng : k < 3 * m → m5.R (bE m n + k * n + j) = m4.R (bE m n + k * n + j) := by
      intro h
      refine F5 _ (by unfold Reg; omega) (fun j' hj' e => ?_)
      have := (cell_inj' hj hj' (show k * n + j = (3 * m) * n + j' by omega)).1
      omega
    have nm : ∀ (σ : Bool) (m3 m2 : Mem), (∀ a, ¬ Reg a →
        (∀ i < m, ∀ j < n, a ≠ bE m n + (rowOff m σ + i) * n + j) → m3.R a = m2.R a) →
        (k < rowOff m σ ∨ rowOff m σ + m ≤ k) →
        m3.R (bE m n + k * n + j) = m2.R (bE m n + k * n + j) := by
      intro σ m3 m2 F h
      refine F _ (by unfold Reg; omega) (fun i hi j' hj' e => ?_)
      have := (cell_inj' hj hj' (show k * n + j = (rowOff m σ + i) * n + j' by omega)).1
      omega
    have ot : rowOff m true = m := rfl
    have of' : rowOff m false = m + m := rfl
    by_cases c1 : k < m
    · rw [nU (by omega), ng (by omega), nm false _ _ F4 (Or.inl (by omega)),
        nm true _ _ F3 (Or.inl (by omega))]
      exact v2 k c1 j hj
    by_cases c2 : k < m + m
    · rw [nU (by omega), ng (by omega), nm false _ _ F4 (Or.inl (by omega))]
      have := v3 (k - m) (by omega) j hj
      rwa [ot, show m + (k - m) = k by omega] at this
    by_cases c3 : k < 3 * m
    · rw [nU (by omega), ng c3]
      have := v4 (k - (m + m)) (by omega) j hj
      rwa [of', show m + m + (k - (m + m)) = k by omega] at this
    by_cases c4 : k = 3 * m
    · subst c4
      rw [nU (by omega), erow_g]
      exact v5 j hj
    · have := v6 (k - (3 * m + 1)) (by omega) j hj
      rwa [show 3 * m + 1 + (k - (3 * m + 1)) = k by omega] at this
  · rw [F6 a ha (fun i hi j hj e => by
      have := cE (3 * m + 1 + i) (by omega) j hj
      omega), F5' a ha hne, F4' a ha hne]
  · rw [N6 x hx, N5 x hx, N4 x hx, N3 x hx, N2 x hx]

lemma pqS_spec (m1 : Mem) (hI : Idx m n m1.N) (hC : Const n m1.R)
    (hV : ∀ j : Fin n, m1.R (bV m n + j) = vind st j) (g : Fin n → ℝ)
    (Hm : Matrix (Fin n) (Fin n) ℝ) (hH : ∀ j k : Fin n, m1.R (bH m n + j * n + k) = Hm j k)
    (hE : Emem m n m1.R (gsOut n (erow A st g) (rows m n)))
    (hN : ∀ k < rows m n, m1.R (bN m n + k)
      = dot n (basis n (erow A st g) k) (basis n (erow A st g) k)) :
    H pqS m1 (fun m2 => (∀ j l : Fin n, m2.R (bP m n + j * n + l) = Pmat A st g j l) ∧
      (∀ j l : Fin n, m2.R (bQ m n + j * n + l) = Qm A st g Hm j l) ∧
      (∀ a, ¬ Reg a → ¬ (bP m n ≤ a ∧ a < bM m n + n * n) → ¬ (bQ m n ≤ a ∧ a < bQ m n + n * n) →
        m2.R a = m1.R a) ∧
      ∀ x < 50, m2.N x = m1.N x) (pqCost m n) := by
  have bs := bases m n
  have bsN : bN m n = bE m n + rows m n * n := rfl
  have bsP : bP m n = bN m n + rows m n := rfl
  have bsM : bM m n = bP m n + n * n := rfl
  have bsQ : bz m n = bQ m n + n * n := rfl
  have bsH : bQ m n = bH m n + n * n := rfl
  have bsV : bT m n = bV m n + n := rfl
  have cE : ∀ k < rows m n, ∀ j < n, bE m n + k * n + j < bN m n := fun k hk j hj => by
    have := cell_lt' hk hj; omega
  set e := erow A st g with he
  have hrows : rows m n = 3 * m + 1 + n := rfl
  unfold pqS pqCost
  -- P
  have s1 := matS_spec (m := m) (n := n) 23 (rows m n) (bP m n) 3 1 pterm pfin
    (fun j l k => basis n e k j * basis n e k l / dot n (basis n e k) (basis n e k))
    (fun j l => 0 - ∑ k ∈ range (rows m n),
      basis n e k j * basis n e k l / dot n (basis n e k) (basis n e k))
    (by decide) m1 hI hI.i23 (by omega) (by simp [pterm, RI.ok, Ad.ok])
    (by simp [pfin, RI.ok, Ad.ok]) (by simp [pterm, cost, RI.cost])
    (by simp [pfin, cost, RI.cost])
    (fun j hj l hl k hk m3 hI3 c50 c51 c52 hF => by
      have e1 : Ad.val ⟨21, 52, 3, 50⟩ m3.N = bE m n + k * n + j := by
        unfold Ad.val; simp [hI3.i21, hI3.i3, c50, c52]
      have e2 : Ad.val ⟨21, 52, 3, 51⟩ m3.N = bE m n + k * n + l := by
        unfold Ad.val; simp [hI3.i21, hI3.i3, c51, c52]
      have e3 : Ad.val ⟨22, 0, 0, 52⟩ m3.N = bN m n + k := by
        unfold Ad.val; simp [hI3.i22, hI3.i0, c52]
      have c1 := cE k hk j hj
      have c2 := cE k hk l hl
      have v1 : m3.R (bE m n + k * n + j) = basis n e k j := by
        rw [hF _ (by unfold Reg; omega) (by omega), hE k hk j hj, gsOut_lt n e _ k hk]
      have v2 : m3.R (bE m n + k * n + l) = basis n e k l := by
        rw [hF _ (by unfold Reg; omega) (by omega), hE k hk l hl, gsOut_lt n e _ k hk]
      have v3 : m3.R (bN m n + k) = dot n (basis n e k) (basis n e k) := by
        rw [hF _ (by unfold Reg; omega) (by omega), hN k hk]
      refine ⟨by rw [run_pterm _ _ _ _ _ e1 e2 e3 (by omega) (by omega) (by omega), v1, v2, v3],
        fun a ha => frame_code _ _ _ _ ha (fun y hy => Or.inl ?_)⟩
      simp only [pterm, List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [RI.dst] <;> unfold Reg <;>
        omega)
    (fun j hj l hl m3 hI3 c50 c51 hF h30 => by
      have e1 : Ad.val ⟨24, 50, 3, 51⟩ m3.N = bP m n + j * n + l := by
        unfold Ad.val; simp [hI3.i24, hI3.i3, c50, c51]
      have z : m3.R 10 = 0 := by
        rw [hF 10 (by unfold Reg; omega) (by omega), hC.c0]
      refine ⟨by rw [run_pfin _ _ _ e1 (by omega), z, h30], fun a ha hne => frame_code _ _ _ _ ha
        (fun y hy => ?_)⟩
      simp only [pfin, List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl
      · exact Or.inl (by simp only [RI.dst]; unfold Reg; omega)
      · exact Or.inr (by simp only [RI.dst, e1]; exact hne))
  refine H.seq s1 (fun m2 ⟨v2, F2, N2⟩ => ?_)
  have hI2 : Idx m n m2.N := hI.congr (fun x hx => N2 x (by omega))
  have s2 := diagS_spec (m := m) (n := n) 24 (bP m n) (by decide) (by omega) m2 hI2 hI2.i24
    (by rw [F2 11 (by unfold Reg; omega) (by omega), hC.c1]) _ v2
  refine H.seq s2 (fun m3 ⟨v3, F3, N3⟩ => ?_)
  have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
  have F3' : ∀ a, ¬ Reg a → ¬ (bP m n ≤ a ∧ a < bP m n + n * n) → m3.R a = m1.R a :=
    fun a ha hne => by rw [F3 a ha hne, F2 a ha hne]
  have P3 : ∀ j < n, ∀ l < n, m3.R (bP m n + j * n + l) = Pm n e (rows m n) j l := by
    intro j hj l hl
    rw [v3 j hj l hl]
    unfold Pm
    split_ifs <;> ring
  -- M1
  have s3 := matS_spec (m := m) (n := n) 3 n (bM m n) 4 2 mterm mfin
    (fun j l k => m1.R (bH m n + j * n + k) * m1.R (bV m n + j) * m1.R (bV m n + k)
      * Pm n e (rows m n) k l)
    (fun j l => (∑ k ∈ range n, m1.R (bH m n + j * n + k) * m1.R (bV m n + j)
      * m1.R (bV m n + k) * Pm n e (rows m n) k l) + eta n * Pm n e (rows m n) j l)
    (by decide) m3 hI3 hI3.i3 (by omega) (by simp [mterm, RI.ok, Ad.ok])
    (by simp [mfin, RI.ok, Ad.ok]) (by simp [mterm, cost, RI.cost])
    (by simp [mfin, cost, RI.cost])
    (fun j hj l hl k hk m4 hI4 c50 c51 c52 hF => by
      have e1 : Ad.val ⟨17, 50, 3, 52⟩ m4.N = bH m n + j * n + k := by
        unfold Ad.val; simp [hI4.i17, hI4.i3, c50, c52]
      have e2 : Ad.val ⟨12, 0, 0, 50⟩ m4.N = bV m n + j := by
        unfold Ad.val; simp [hI4.i12, hI4.i0, c50]
      have e3 : Ad.val ⟨12, 0, 0, 52⟩ m4.N = bV m n + k := by
        unfold Ad.val; simp [hI4.i12, hI4.i0, c52]
      have e4 : Ad.val ⟨24, 52, 3, 51⟩ m4.N = bP m n + k * n + l := by
        unfold Ad.val; simp [hI4.i24, hI4.i3, c52, c51]
      have c1 := cell_lt' hj hk
      have c2 := cell_lt' hk hl
      have v1 : m4.R (bH m n + j * n + k) = m1.R (bH m n + j * n + k) := by
        rw [hF _ (by unfold Reg; omega) (by omega), F3' _ (by unfold Reg; omega) (by omega)]
      have v2' : m4.R (bV m n + j) = m1.R (bV m n + j) := by
        rw [hF _ (by unfold Reg; omega) (by omega), F3' _ (by unfold Reg; omega) (by omega)]
      have v3' : m4.R (bV m n + k) = m1.R (bV m n + k) := by
        rw [hF _ (by unfold Reg; omega) (by omega), F3' _ (by unfold Reg; omega) (by omega)]
      have v4' : m4.R (bP m n + k * n + l) = Pm n e (rows m n) k l := by
        rw [hF _ (by unfold Reg; omega) (by omega), P3 k hk l hl]
      refine ⟨by rw [run_mterm _ _ _ _ _ _ e1 e2 e3 e4 (by omega) (by omega) (by omega)
          (by omega), v1, v2', v3', v4'],
        fun a ha => frame_code _ _ _ _ ha (fun y hy => Or.inl ?_)⟩
      simp only [mterm, List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [RI.dst] <;>
        unfold Reg <;> omega)
    (fun j hj l hl m4 hI4 c50 c51 hF h30 => by
      have e1 : Ad.val ⟨24, 50, 3, 51⟩ m4.N = bP m n + j * n + l := by
        unfold Ad.val; simp [hI4.i24, hI4.i3, c50, c51]
      have e2 : Ad.val ⟨25, 50, 3, 51⟩ m4.N = bM m n + j * n + l := by
        unfold Ad.val; simp [hI4.i25, hI4.i3, c50, c51]
      have c1 := cell_lt' hj hl
      have z : m4.R 16 = eta n := by
        rw [hF 16 (by unfold Reg; omega) (by omega), F3' 16 (by unfold Reg; omega) (by omega),
          hC.ceta]
      have v1 : m4.R (bP m n + j * n + l) = Pm n e (rows m n) j l := by
        rw [hF _ (by unfold Reg; omega) (by omega), P3 j hj l hl]
      refine ⟨by rw [run_mfin _ _ _ _ e1 e2 (by omega) (by omega), z, h30, v1],
        fun a ha hne => frame_code _ _ _ _ ha (fun y hy => ?_)⟩
      simp only [mfin, List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact Or.inl (by simp only [RI.dst]; unfold Reg; omega)
      · exact Or.inl (by simp only [RI.dst]; unfold Reg; omega)
      · exact Or.inl (by simp only [RI.dst]; unfold Reg; omega)
      · exact Or.inr (by simp only [RI.dst, e2]; exact hne))
  refine H.seq s3 (fun m4 ⟨v4, F4, N4⟩ => ?_)
  have hI4 : Idx m n m4.N := hI3.congr (fun x hx => N4 x (by omega))
  have P4 : ∀ j < n, ∀ l < n, m4.R (bP m n + j * n + l) = Pm n e (rows m n) j l := by
    intro j hj l hl
    have := cell_lt' hj hl
    rw [F4 _ (by unfold Reg; omega) (by omega), P3 j hj l hl]
  have M4 : ∀ j l : Fin n, m4.R (bM m n + j * n + l) = (Hp st Hm * Pmat A st g) j l := by
    intro j l
    rw [v4 j j.isLt l l.isLt, Matrix.mul_apply]
    have h1 : ∀ k : Fin n, Hp st Hm j k * Pmat A st g k l
        = m1.R (bH m n + j * n + k) * m1.R (bV m n + j) * m1.R (bV m n + k)
            * Pm n e (rows m n) k l
          + (if j = k then eta n * Pm n e (rows m n) k l else 0) := by
      intro k
      rw [hH, hV, hV]
      unfold Hp Pmat
      rw [← he, ← hrows, add_mul, ite_mul, zero_mul]
    rw [sum_congr rfl (fun k _ => h1 k), sum_add_distrib, sum_ite_eq univ j, if_pos (mem_univ _),
      ← Fin.sum_univ_eq_sum_range (fun k => m1.R (bH m n + j * n + k) * m1.R (bV m n + j)
        * m1.R (bV m n + k) * Pm n e (rows m n) k l) n]
  -- Q
  have s5 := matS_spec (m := m) (n := n) 3 n (bQ m n) 2 1 qterm qfin
    (fun j l k => Pm n e (rows m n) j k * m4.R (bM m n + k * n + l))
    (fun j l => (∑ k ∈ range n, Pm n e (rows m n) j k * m4.R (bM m n + k * n + l))
      - Pm n e (rows m n) j l)
    (by decide) m4 hI4 hI4.i3 (by omega) (by simp [qterm, RI.ok, Ad.ok])
    (by simp [qfin, RI.ok, Ad.ok]) (by simp [qterm, cost, RI.cost])
    (by simp [qfin, cost, RI.cost])
    (fun j hj l hl k hk m5 hI5 c50 c51 c52 hF => by
      have e1 : Ad.val ⟨24, 50, 3, 52⟩ m5.N = bP m n + j * n + k := by
        unfold Ad.val; simp [hI5.i24, hI5.i3, c50, c52]
      have e2 : Ad.val ⟨25, 52, 3, 51⟩ m5.N = bM m n + k * n + l := by
        unfold Ad.val; simp [hI5.i25, hI5.i3, c52, c51]
      have c1 := cell_lt' hj hk
      have c2 := cell_lt' hk hl
      have v1 : m5.R (bP m n + j * n + k) = Pm n e (rows m n) j k := by
        rw [hF _ (by unfold Reg; omega) (by omega), P4 j hj k hk]
      have v2' : m5.R (bM m n + k * n + l) = m4.R (bM m n + k * n + l) :=
        hF _ (by unfold Reg; omega) (by omega)
      refine ⟨by rw [run_qterm _ _ _ _ e1 e2 (by omega) (by omega), v1, v2'],
        fun a ha => frame_code _ _ _ _ ha (fun y hy => Or.inl ?_)⟩
      simp only [qterm, List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp only [RI.dst] <;> unfold Reg <;> omega)
    (fun j hj l hl m5 hI5 c50 c51 hF h30 => by
      have e1 : Ad.val ⟨24, 50, 3, 51⟩ m5.N = bP m n + j * n + l := by
        unfold Ad.val; simp [hI5.i24, hI5.i3, c50, c51]
      have e2 : Ad.val ⟨18, 50, 3, 51⟩ m5.N = bQ m n + j * n + l := by
        unfold Ad.val; simp [hI5.i18, hI5.i3, c50, c51]
      have c1 := cell_lt' hj hl
      have v1 : m5.R (bP m n + j * n + l) = Pm n e (rows m n) j l := by
        rw [hF _ (by unfold Reg; omega) (by omega), P4 j hj l hl]
      refine ⟨by rw [run_qfin _ _ _ _ e1 e2 (by omega) (by omega), h30, v1],
        fun a ha hne => frame_code _ _ _ _ ha (fun y hy => ?_)⟩
      simp only [qfin, List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact Or.inl (by simp only [RI.dst]; unfold Reg; omega)
      · exact Or.inl (by simp only [RI.dst]; unfold Reg; omega)
      · exact Or.inr (by simp only [RI.dst, e2]; exact hne))
  refine H.seq s5 (fun m5 ⟨v5, F5, N5⟩ => ?_)
  have hI5 : Idx m n m5.N := hI4.congr (fun x hx => N5 x (by omega))
  have s6 := diagS_spec (m := m) (n := n) 18 (bQ m n) (by decide) (by omega) m5 hI5 hI5.i18
    (by rw [F5 11 (by unfold Reg; omega) (by omega), F4 11 (by unfold Reg; omega) (by omega),
      F3' 11 (by unfold Reg; omega) (by omega), hC.c1]) _ v5
  refine s6.mono (fun m6 ⟨v6, F6, N6⟩ => ⟨?_, ?_, ?_, ?_⟩) le_rfl
  · intro j l
    have := cell_lt' j.isLt l.isLt
    rw [F6 _ (by unfold Reg; omega) (by omega), F5 _ (by unfold Reg; omega) (by omega),
      P4 j j.isLt l l.isLt]
    rfl
  · intro j l
    rw [v6 j j.isLt l l.isLt]
    unfold Qm
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
    have h1 : ∑ k : Fin n, Pmat A st g j k * (Hp st Hm * Pmat A st g) k l
        = ∑ k ∈ range n, Pm n e (rows m n) j k * m4.R (bM m n + k * n + l) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => Pm n e (rows m n) j k
        * m4.R (bM m n + k * n + l)) n]
      refine sum_congr rfl fun k _ => ?_
      rw [M4 k l]
      rfl
    rw [h1]
    have h2 : Pmat A st g j l = Pm n e (rows m n) j l := rfl
    have h3 : (1 : Matrix (Fin n) (Fin n) ℝ) j l = if (j : ℕ) = l then 1 else 0 := by
      rw [Matrix.one_apply]; simp only [Fin.ext_iff]
    rw [h2, h3]
    ring
  · intro a ha h1 h2
    have h3 : ¬ (bM m n ≤ a ∧ a < bM m n + n * n) := by omega
    have h4 : ¬ (bP m n ≤ a ∧ a < bP m n + n * n) := by omega
    rw [F6 a ha h2, F5 a ha h2, F4 a ha h3, F3' a ha h4]
  · intro x hx
    rw [N6 x hx, N5 x hx, N4 x hx, N3 x hx, N2 x hx]

lemma g1_spec (hn : 17 ≤ n) (m0 : Mem) (h0 : m0.R 0 = m) (h1 : m0.R 1 = n)
    (h101 : m0.R 101 = n) (hinp : Inp3 A st m0.R)
    (hD : m ≠ 0 → Approx A st (fun j => m0.R (bg m n + j))
      (Matrix.of fun j k : Fin n => m0.R (bH m n + j * n + k))) :
    H g1 m0 (fun m' => Idx m n m'.N ∧ m'.R 10 = 0 ∧ m'.R 11 = 1 ∧ m'.R 17 = 2 ∧
      ∃ (g : Fin n → ℝ) (Hm : Matrix (Fin n) (Fin n) ℝ), Approx A st g Hm ∧
        (∀ j l : Fin n, m'.R (bP m n + j * n + l) = Pmat A st g j l) ∧
        (∀ j l : Fin n, m'.R (bQ m n + j * n + l) = Qm A st g Hm j l)) (g1Cost m n) := by
  have bs := bases m n
  have bsH : bH m n = bg m n + n := rfl
  have bsQ : bQ m n = bH m n + n * n := rfl
  have bsx : bV m n = bx m n + n := rfl
  have bsN : bN m n = bE m n + rows m n * n := rfl
  have bsP : bP m n = bN m n + rows m n := rfl
  have bsM : bM m n = bP m n + n * n := rfl
  have bsz : bz m n = bQ m n + n * n := rfl
  unfold g1 g1Cost
  refine H.seq (decode_spec m n (by omega) m0 h0 h1) (fun m1 ⟨z1, o1, a2, a3, F1⟩ => ?_)
  refine H.seq (idxS_spec m n m1 z1 o1 a2 a3) (fun m2 ⟨hI2, R2⟩ => ?_)
  have F2 : ∀ a, 2 ≤ a → m2.R a = m0.R a := fun a ha => by
    rw [R2, F1 a (by omega) (by omega)]
  refine H.seq (conS_spec n m2 (by rw [F2 101 (by omega), h101])) (fun m3 ⟨hC3, F3, N3⟩ => ?_)
  have hI3 : Idx m n m3.N := hI2.congr N3
  have F3' : ∀ a, 100 ≤ a → m3.R a = m0.R a := fun a ha => by
    rw [F3 a (by omega), F2 a (by omega)]
  have hinp3 : Inp3 A st m3.R := by
    obtain ⟨a, x, V, T, c, r⟩ := hinp
    refine ⟨fun i j => by rw [F3' _ (by omega), a], fun j => by rw [F3' _ (by omega), x],
      fun j => by rw [F3' _ (by omega), V], fun i j => by rw [F3' _ (by omega), T],
      fun i => by rw [F3' _ (by omega), c], fun i => by rw [F3' _ (by omega), r]⟩
  have hB3 : Base A st m3.R := ⟨hinp3, hC3⟩
  -- the case without rows
  have Z : H zeroIf m3 (fun m4 => Idx m n m4.N ∧ Base A st m4.R ∧
      ∃ (g : Fin n → ℝ) (Hm : Matrix (Fin n) (Fin n) ℝ), Approx A st g Hm ∧
        (∀ j : Fin n, m4.R (bg m n + j) = g j) ∧
        (∀ j k : Fin n, m4.R (bH m n + j * n + k) = Hm j k))
      (n * 1 + (n * (n * 0) + n * 0) + 0) := by
    unfold zeroIf
    refine (H.ite (r := n * 1 + (n * (n * 0) + n * 0)) (fun h => ?_) (fun h => ?_)).mono
      (fun _ h => h) (by simp [Cond.cost])
    · have hm : m = 0 := by
        simp only [Cond.holds, hI3.i2, hI3.i1] at h; omega
      refine (zeroS_spec m n m3 hI3 hC3).mono (fun m4 ⟨vg, vH, F, N⟩ => ?_) le_rfl
      have hI4 : Idx m n m4.N := hI3.congr N
      have hB4 : Base A st m4.R := hB3.congr (fun a ha => F a (by unfold Reg; omega) (by omega))
      have xv : ∀ j : Fin n, m3.R (bx m n + j) = st.x j := fun j => hB3.inp.x j
      have ap : Approx A st (fun j => -2 * eta n * st.x j)
          (Matrix.of fun j k : Fin n => if j = k then -2 * eta n else 0) := by
        subst hm
        exact approx_zero A st hn
      refine ⟨hI4, hB4, _, _, ap, fun j => ?_, fun j k => ?_⟩
      · rw [vg j j.isLt, xv]
      · rw [vH j j.isLt k k.isLt, Matrix.of_apply]
        simp only [Fin.ext_iff]
    · have hm : m ≠ 0 := by
        simp only [Cond.holds, hI3.i2, hI3.i1] at h; omega
      refine H.skip ⟨⟨hI3, hB3, _, _, hD hm, fun j => ?_, fun j k => ?_⟩,
        by rw [hI3.i0, hI3.i1]; exact Nat.one_pos⟩
      · have := j.isLt
        rw [F3' _ (by omega)]
      · rw [F3' _ (by omega), Matrix.of_apply]
  refine H.seq Z (fun m4 ⟨hI4, hB4, g, Hm, ap, vg, vH⟩ => ?_)
  refine H.seq (rowsS_spec m4 hI4 hB4 g vg) (fun m5 ⟨E5, F5, N5⟩ => ?_)
  have hI5 : Idx m n m5.N := hI4.congr (fun x hx => N5 x (by omega))
  refine H.seq (gsS_spec m5 hI5 _ E5) (fun m6 ⟨E6, V6, F6, N6⟩ => ?_)
  have hI6 : Idx m n m6.N := hI5.congr (fun x hx => N6 x (by omega))
  have F64 : ∀ a, ¬ Reg a → ¬ (bE m n ≤ a ∧ a < bP m n) → m6.R a = m4.R a := fun a ha hne => by
    rw [F6 a ha hne, F5 a ha (by omega)]
  have hB6 : Base A st m6.R := hB4.congr (fun a ha => F64 a (by unfold Reg; omega) (by omega))
  have H6 : ∀ j k : Fin n, m6.R (bH m n + j * n + k) = Hm j k := fun j k => by
    have := cell_lt' j.isLt k.isLt
    rw [F64 _ (by unfold Reg; omega) (by omega), vH]
  refine (pqS_spec (A := A) (st := st) m6 hI6 hB6.con (fun j => hB6.inp.V j) g Hm H6 E6 V6).mono
    (fun m7 ⟨vP, vQ, F7, N7⟩ => ?_) le_rfl
  have hI7 : Idx m n m7.N := hI6.congr (fun x hx => N7 x (by omega))
  have F7' : ∀ a, 10 ≤ a → a < 20 → m7.R a = m6.R a := fun a h1 h2 =>
    F7 a (by unfold Reg; omega) (by omega) (by omega)
  exact ⟨hI7, by rw [F7' 10 (by omega) (by omega), hB6.con.c0],
    by rw [F7' 11 (by omega) (by omega), hB6.con.c1],
    by rw [F7' 17 (by omega) (by omega), hB6.con.c2], g, Hm, ap, vP, vQ⟩

/-! ### The direction: `g2` -/

def hS : Stmt :=
  forN 50 3 (.seq (code [.const 30 0]) (.seq (forN 51 3
    (code [.load 31 ⟨24, 50, 3, 51⟩, .load 32 ⟨19, 0, 0, 51⟩, .mul 33 31 32, .add 30 30 33]))
    (code [.store ⟨20, 0, 0, 50⟩ 30])))

def maxBody : Stmt :=
  .seq (code [.load 31 ⟨20, 0, 0, 50⟩])
    (.seq (.ite (.rlt 31 10) (code [.sub 31 10 31]) .skip)
      (.ite (.rlt 21 31) (code [.add 21 31 10]) .skip))

def maxS : Stmt := .seq (code [.const 21 0]) (forN 50 3 maxBody)

def divS (r : ℕ) : Stmt :=
  forN 50 3 (code [.load 31 ⟨20, 0, 0, 50⟩, .div 32 31 r, .store ⟨20, 0, 0, 50⟩ 32])

def normS : Stmt :=
  .seq (code [.const 22 0]) (forN 50 3
    (code [.load 31 ⟨20, 0, 0, 50⟩, .mul 32 31 31, .add 22 22 32]))

def halveS : Stmt :=
  .loop (.rlt 11 22) (.seq (.op (.nadd 31 31 1)) (.seq (divS 17) normS))

def g2 : Stmt := .seq hS (.seq maxS (.seq (divS 21) (.seq (.op (.nconst 31 0)) (.seq normS halveS))))

lemma divS_spec (r : ℕ) (hr : r ∈ [17, 21]) (m1 : Mem) (hI : Idx m n m1.N) (h : ℕ → ℝ) (d : ℝ)
    (hd : m1.R r = d) (hh : ∀ j < n, m1.R (bh m n + j) = h j) :
    H (divS r) m1 (fun m2 => (∀ j < n, m2.R (bh m n + j) = h j / d) ∧
      (∀ a, ¬ (31 ≤ a ∧ a < 33) → ¬ (bh m n ≤ a ∧ a < bh m n + n) → m2.R a = m1.R a) ∧
      ∀ x < 50, m2.N x = m1.N x) (n * 1) := by
  have bs := bases m n
  have hr' : r = 17 ∨ r = 21 := by simpa using hr
  have main := H_map1 (c := 50) (bnd := 3) (K := n) (r := 1)
    (body := code [.load 31 ⟨20, 0, 0, 50⟩, .div 32 31 r, .store ⟨20, 0, 0, 50⟩ 32])
    (fun j => bh m n + j) (fun j => h j / d) (fun a => 31 ≤ a ∧ a < 33) (by decide) (by decide)
    m1 hI.i0 hI.i1 hI.i3 (fun i _ j _ e => by omega) (fun i _ => by omega)
    (fun j hj m2 hc hN hF => by
      have e : Ad.val ⟨20, 0, 0, 50⟩ m2.N = bh m n + j := by
        unfold Ad.val; simp [hN 20 (by decide), hN 0 (by decide), hI.i20, hI.i0, hc]
      have a1 : m2.R (bh m n + j) = h j := by
        rw [hF _ (by omega) (fun i hi => by omega), hh j hj]
      have a2 : m2.R r = d := by
        rw [hF r (by omega) (fun i hi => by omega), hd]
      have r1 : r ≠ 31 := by omega
      refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI.i0])
        (by rw [hN 1 (by decide), hI.i1]) (by simp [cost, RI.cost]) (by decide)
        (fun m3 R3 N3 => ⟨?_, fun a ha hne => ?_, fun x hx => N3 x (by omega)⟩)
      · rw [R3]
        simp (disch := omega) [run, List.foldl, RI.sem, e, a1, a2, Function.update_self,
          Function.update_of_ne]
      · rw [R3]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp only [RI.dst, e] <;> omega)
  exact main.mono (fun m2 ⟨v, F, N⟩ => ⟨v, fun a ha hne => F a ha (fun i hi e => by omega), N⟩)
    le_rfl

lemma normS_spec (m1 : Mem) (hI : Idx m n m1.N) (h : ℕ → ℝ)
    (hh : ∀ j < n, m1.R (bh m n + j) = h j) :
    H normS m1 (fun m2 => m2.R 22 = ∑ j ∈ range n, h j * h j ∧
      (∀ a, ¬ (a = 22 ∨ a = 31 ∨ a = 32) → m2.R a = m1.R a) ∧
      ∀ x < 50, m2.N x = m1.N x) (n * 2) := by
  have bs := bases m n
  have s0 : H (code [.const 22 0]) m1 (fun m2 => m2.R 22 = 0 ∧
      (∀ a, a ≠ 22 → m2.R a = m1.R a) ∧ ∀ x < 100, m2.N x = m1.N x) 0 := by
    refine H_codeK (c := 50) (by simp [RI.ok]) hI.i0 hI.i1 (by simp [cost, RI.cost]) (by decide)
      (fun m2 R2 N2 => ⟨?_, fun a ha => ?_, N2⟩)
    · rw [R2]; simp [run, RI.sem]
    · rw [R2]; simp [run, RI.sem, Function.update_of_ne ha]
  unfold normS
  refine (H.seq (r2 := n * 2) s0 (fun m2 ⟨z, F2, N2⟩ => ?_)).mono (fun _ h => h) (by omega)
  have hI2 : Idx m n m2.N := hI.congr (fun x hx => N2 x (by omega))
  have main := H_forR (c := 50) (bnd := 3) (K := n) (r := 2)
    (body := code [.load 31 ⟨20, 0, 0, 50⟩, .mul 32 31 31, .add 22 22 32])
    (fun k R => R 22 = ∑ j ∈ range k, h j * h j ∧
      ∀ a, ¬ (a = 22 ∨ a = 31 ∨ a = 32) → R a = m2.R a) (by decide) (by decide) m2
    hI2.i0 hI2.i1 hI2.i3 ⟨by simpa using z, fun _ _ => rfl⟩
    (fun j hj m3 ⟨J1, J2⟩ hc hN => by
      have e : Ad.val ⟨20, 0, 0, 50⟩ m3.N = bh m n + j := by
        unfold Ad.val; simp [hN 20 (by decide), hN 0 (by decide), hI2.i20, hI2.i0, hc]
      have a1 : m3.R (bh m n + j) = h j := by
        rw [J2 _ (by omega), F2 _ (by omega), hh j hj]
      refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI2.i0])
        (by rw [hN 1 (by decide), hI2.i1]) (by simp [cost, RI.cost]) (by decide)
        (fun m4 R4 N4 => ⟨⟨?_, fun a ha => ?_⟩, fun x hx => N4 x (by omega)⟩)
      · rw [R4, sum_range_succ, ← J1]
        simp (disch := omega) [run, List.foldl, RI.sem, e, a1, Function.update_self,
          Function.update_of_ne]
      · rw [R4, ← J2 a ha]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp only [RI.dst] <;> omega)
  exact main.mono (fun m3 ⟨⟨v, F⟩, N⟩ => ⟨v, fun a ha => by rw [F a ha, F2 a (by omega)],
    fun x hx => by rw [N x hx, N2 x (by omega)]⟩) le_rfl

lemma maxS_spec (m1 : Mem) (hI : Idx m n m1.N) (h10 : m1.R 10 = 0) (h : ℕ → ℝ)
    (hh : ∀ j < n, m1.R (bh m n + j) = h j) :
    H maxS m1 (fun m2 => ((∀ j < n, |h j| ≤ m2.R 21) ∧
        (m2.R 21 = 0 ∨ ∃ j < n, |h j| = m2.R 21)) ∧
      (∀ a, ¬ (a = 21 ∨ a = 31) → m2.R a = m1.R a) ∧
      ∀ x < 50, m2.N x = m1.N x) (n * 4) := by
  have bs := bases m n
  have s0 : H (code [.const 21 0]) m1 (fun m2 => m2.R 21 = 0 ∧
      (∀ a, a ≠ 21 → m2.R a = m1.R a) ∧ ∀ x < 100, m2.N x = m1.N x) 0 := by
    refine H_codeK (c := 50) (by simp [RI.ok]) hI.i0 hI.i1 (by simp [cost, RI.cost]) (by decide)
      (fun m2 R2 N2 => ⟨?_, fun a ha => ?_, N2⟩)
    · rw [R2]; simp [run, RI.sem]
    · rw [R2]; simp [run, RI.sem, Function.update_of_ne ha]
  unfold maxS
  refine (H.seq (r2 := n * 4) s0 (fun m2 ⟨z, F2, N2⟩ => ?_)).mono (fun _ h => h) (by omega)
  have hI2 : Idx m n m2.N := hI.congr (fun x hx => N2 x (by omega))
  have main := H_forR (c := 50) (bnd := 3) (K := n) (r := 4) (body := maxBody)
    (fun k R => ((∀ j < k, |h j| ≤ R 21) ∧ 0 ≤ R 21 ∧ (R 21 = 0 ∨ ∃ j < k, |h j| = R 21)) ∧
      ∀ a, ¬ (a = 21 ∨ a = 31) → R a = m2.R a) (by decide) (by decide) m2
    hI2.i0 hI2.i1 hI2.i3
    ⟨⟨fun j hj => absurd hj (Nat.not_lt_zero _), le_of_eq z.symm, Or.inl z⟩, fun _ _ => rfl⟩
    (fun k hk m3 ⟨⟨J1, J0, J2⟩, J3⟩ hc hN => by
      have z0 : m3.N 0 = 0 := by rw [hN 0 (by decide), hI2.i0]
      have o1 : m3.N 1 = 1 := by rw [hN 1 (by decide), hI2.i1]
      have e : Ad.val ⟨20, 0, 0, 50⟩ m3.N = bh m n + k := by
        unfold Ad.val; simp [hN 20 (by decide), hN 0 (by decide), hI2.i20, hI2.i0, hc]
      have a1 : m3.R (bh m n + k) = h k := by
        rw [J3 _ (by omega), F2 _ (by omega), hh k hk]
      have r10 : m3.R 10 = 0 := by rw [J3 10 (by omega), F2 10 (by omega), h10]
      have s1 : H (code [.load 31 ⟨20, 0, 0, 50⟩]) m3 (fun m4 => m4.R 31 = h k ∧
          (∀ a, a ≠ 31 → m4.R a = m3.R a) ∧ ∀ x < 100, m4.N x = m3.N x) 0 := by
        refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) z0 o1 (by simp [cost, RI.cost])
          (by decide) (fun m4 R4 N4 => ⟨?_, fun a ha => ?_, N4⟩)
        · rw [R4]; simp [run, RI.sem, e, a1]
        · rw [R4]; simp [run, RI.sem, Function.update_of_ne ha]
      unfold maxBody
      refine (H.seq (r2 := 4) s1 (fun m4 ⟨v4, F4, N4⟩ => ?_)).mono (fun _ h => h) (by omega)
      have z4 : m4.N 0 = 0 := by rw [N4 0 (by decide), z0]
      have o4 : m4.N 1 = 1 := by rw [N4 1 (by decide), o1]
      have s2 : H (.ite (.rlt 31 10) (code [.sub 31 10 31]) .skip) m4 (fun m5 => m5.R 31 = |h k| ∧
          (∀ a, a ≠ 31 → m5.R a = m4.R a) ∧ ∀ x < 100, m5.N x = m4.N x) 2 := by
        have r104 : m4.R 10 = 0 := by rw [F4 10 (by decide), r10]
        refine (H.ite (r := 1) (fun hc' => ?_) (fun hc' => ?_)).mono (fun _ h => h)
          (by simp [Cond.cost])
        · have neg : h k < 0 := by simpa only [Cond.holds, v4, r104] using hc'
          refine H_codeK (c := 50) (by simp [RI.ok]) z4 o4 (by simp [cost, RI.cost])
            (by decide) (fun m5 R5 N5 => ⟨?_, fun a ha => ?_, N5⟩)
          · rw [R5]; simp [run, RI.sem, v4, r104, abs_of_neg neg]
          · rw [R5]; simp [run, RI.sem, Function.update_of_ne ha]
        · have nn : 0 ≤ h k := by
            simpa only [Cond.holds, v4, r104, not_lt] using hc'
          exact H.skip ⟨⟨by rw [v4, abs_of_nonneg nn], fun _ _ => rfl, fun _ _ => rfl⟩,
            by rw [z4, o4]; exact Nat.one_pos⟩
      refine H.seq (r1 := 2) (r2 := 2) s2 (fun m5 ⟨v5, F5, N5⟩ => ?_)
      have z5 : m5.N 0 = 0 := by rw [N5 0 (by decide), z4]
      have o5 : m5.N 1 = 1 := by rw [N5 1 (by decide), o4]
      have r105 : m5.R 10 = 0 := by rw [F5 10 (by decide), F4 10 (by decide), r10]
      have r215 : m5.R 21 = m3.R 21 := by rw [F5 21 (by decide), F4 21 (by decide)]
      have fin : ∀ m6 : Mem, m6.R 21 = max (m3.R 21) |h k| →
          (∀ a, ¬ (a = 21 ∨ a = 31) → m6.R a = m5.R a) →
          (∀ x < 100, m6.N x = m5.N x) →
          (((∀ j < k + 1, |h j| ≤ m6.R 21) ∧ 0 ≤ m6.R 21 ∧
            (m6.R 21 = 0 ∨ ∃ j < k + 1, |h j| = m6.R 21)) ∧
            ∀ a, ¬ (a = 21 ∨ a = 31) → m6.R a = m2.R a) ∧ ∀ x ≤ 50, m6.N x = m3.N x := by
        intro m6 v6 F6 N6
        refine ⟨⟨⟨fun j hj => ?_, ?_, ?_⟩, fun a ha => ?_⟩, fun x hx => ?_⟩
        · rw [v6]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | h'
          · exact (J1 j h').trans (le_max_left _ _)
          · subst h'; exact le_max_right _ _
        · rw [v6]; exact J0.trans (le_max_left _ _)
        · rw [v6]
          rcases le_total |h k| (m3.R 21) with h' | h'
          · rw [max_eq_left h']
            rcases J2 with h2 | ⟨j, hj, h2⟩
            · exact Or.inl h2
            · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, h2⟩
          · rw [max_eq_right h']
            exact Or.inr ⟨k, Nat.lt_succ_self _, rfl⟩
        · rw [F6 a ha, F5 a (by omega), F4 a (by omega), J3 a ha]
        · rw [N6 x (by omega), N5 x (by omega), N4 x (by omega)]
      refine (H.ite (r := 1) (fun hc' => ?_) (fun hc' => ?_)).mono (fun _ h => h)
        (by simp [Cond.cost])
      · have lt : m3.R 21 < |h k| := by simpa only [Cond.holds, v5, r215] using hc'
        refine H_codeK (c := 50) (by simp [RI.ok]) z5 o5 (by simp [cost, RI.cost])
          (by decide) (fun m6 R6 N6 => fin m6 ?_ (fun a ha => ?_) N6)
        · rw [R6]; simp [run, RI.sem, v5, r105, max_eq_right lt.le]
        · rw [R6]
          have : a ≠ 21 := fun e => ha (Or.inl e)
          simp [run, RI.sem, Function.update_of_ne this]
      · have le : |h k| ≤ m3.R 21 := by
          simpa only [Cond.holds, v5, r215, not_lt] using hc'
        refine H.skip ⟨fin m5 (by rw [r215, max_eq_left le]) (fun _ _ => rfl) (fun _ _ => rfl),
          by rw [z5, o5]; exact Nat.one_pos⟩)
  exact main.mono (fun m3 ⟨⟨⟨v1, _, v2⟩, F⟩, N⟩ => ⟨⟨v1, v2⟩,
    fun a ha => by rw [F a ha, F2 a (by omega)], fun x hx => by rw [N x hx, N2 x (by omega)]⟩)
    le_rfl

def hCost (n : ℕ) : ℕ := n * (n * 2)

lemma hS_spec (m1 : Mem) (hI : Idx m n m1.N) (P : ℕ → ℕ → ℝ) (z : ℕ → ℝ)
    (hP : ∀ j < n, ∀ l < n, m1.R (bP m n + j * n + l) = P j l)
    (hz : ∀ l < n, m1.R (bz m n + l) = z l) :
    H hS m1 (fun m2 => (∀ j < n, m2.R (bh m n + j) = ∑ l ∈ range n, P j l * z l) ∧
      (∀ a, ¬ Reg a → ¬ (bh m n ≤ a ∧ a < bh m n + n) → m2.R a = m1.R a) ∧
      ∀ x < 50, m2.N x = m1.N x) (hCost n) := by
  have bs := bases m n
  have bsh : bh m n = bz m n + n := rfl
  have bsE : bE m n = bh m n + n := rfl
  have bsN : bN m n = bE m n + rows m n * n := rfl
  have bsP : bP m n = bN m n + rows m n := rfl
  have main := H_map1 (c := 50) (bnd := 3) (K := n) (r := n * 2)
    (body := .seq (code [.const 30 0]) (.seq (forN 51 3
      (code [.load 31 ⟨24, 50, 3, 51⟩, .load 32 ⟨19, 0, 0, 51⟩, .mul 33 31 32, .add 30 30 33]))
      (code [.store ⟨20, 0, 0, 50⟩ 30])))
    (fun j => bh m n + j) (fun j => ∑ l ∈ range n, P j l * z l) Reg (by decide) (by decide)
    m1 hI.i0 hI.i1 hI.i3 (fun i _ j _ e => by omega) (fun i _ => by unfold Reg; omega)
    (fun j hj m2 hc hN hF => by
      have hI2 : Idx m n m2.N := hI.congr (fun x hx => hN x (by omega))
      refine (H.seq (r2 := n * 2 + 0) (const30 m2 hI2.i0 hI2.i1)
        (fun m3 ⟨z3, F3, N3⟩ => ?_)).mono (fun _ h => h) (by omega)
      have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
      have s1 := H_sum (c := 51) (bnd := 3) (K := n) (r := 2)
        (body := code [.load 31 ⟨24, 50, 3, 51⟩, .load 32 ⟨19, 0, 0, 51⟩, .mul 33 31 32,
          .add 30 30 33]) 30 (by decide) (fun l => P j l * z l) (by decide) (by decide) m3
        hI3.i0 hI3.i1 hI3.i3 z3
        (fun l hl m4 hcl hN4 hF4 => by
          have e1 : Ad.val ⟨24, 50, 3, 51⟩ m4.N = bP m n + j * n + l := by
            unfold Ad.val
            simp [hN4 24 (by decide), hN4 50 (by decide), hN4 3 (by decide), hI3.i24, hI3.i3,
              N3 50 (by decide), hc, hcl]
          have e2 : Ad.val ⟨19, 0, 0, 51⟩ m4.N = bz m n + l := by
            unfold Ad.val
            simp [hN4 19 (by decide), hN4 0 (by decide), hI3.i19, hI3.i0, hcl]
          have c1 := cell_lt' hj hl
          have a1 : m4.R (bP m n + j * n + l) = P j l := by
            rw [hF4 _ (by unfold Reg; omega), F3 _ (by omega),
              hF _ (by unfold Reg; omega) (fun i hi => by omega), hP j hj l hl]
          have a2 : m4.R (bz m n + l) = z l := by
            rw [hF4 _ (by unfold Reg; omega), F3 _ (by omega),
              hF _ (by unfold Reg; omega) (fun i hi => by omega), hz l hl]
          refine H_codeK (c := 51) (by simp [RI.ok, Ad.ok]) (by rw [hN4 0 (by decide), hI3.i0])
            (by rw [hN4 1 (by decide), hI3.i1]) (by simp [cost, RI.cost]) (by decide)
            (fun m5 R5 N5 => ⟨?_, fun a ha => ?_, fun x hx => N5 x (by omega)⟩)
          · rw [R5]
            simp (disch := omega) [run, List.foldl, RI.sem, e1, e2, a1, a2, Function.update_self,
              Function.update_of_ne]
          · rw [R5]
            refine frame_code _ _ _ _ ha (fun y hy => Or.inl ?_)
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl <;> simp only [RI.dst] <;> unfold Reg <;> omega)
      refine H.seq s1 (fun m4 ⟨v4, F4, N4⟩ => ?_)
      have hI4 : Idx m n m4.N := hI3.congr (fun x hx => N4 x (by omega))
      have e : Ad.val ⟨20, 0, 0, 50⟩ m4.N = bh m n + j := by
        unfold Ad.val
        simp [hI4.i20, hI4.i0, N4 50 (by decide), N3 50 (by decide), hc]
      refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) hI4.i0 hI4.i1 (by simp [cost, RI.cost])
        (by decide) (fun m5 R5 N5 => ⟨?_, fun a ha hne => ?_, fun x hx => ?_⟩)
      · rw [R5]
        simp only [run, List.foldl, RI.sem, e, Function.update_self]
        exact v4
      · rw [R5]
        simp only [run, List.foldl, RI.sem, e, Function.update_of_ne hne]
        rw [F4 a ha, F3 a (by unfold Reg at ha; omega)]
      · rw [N5 x (by omega), N4 x (by omega), N3 x (by omega)])
  exact main.mono (fun m2 ⟨v, F, N⟩ => ⟨v, fun a ha hne => F a ha (fun i hi e => by omega), N⟩)
    le_rfl

def g2Cost (n : ℕ) : ℕ :=
  hCost n + (n * 4 + (n * 1 + (0 + (n * 2 + (n * (n * 1 + n * 2 + 1) + 1)))))

lemma g2_spec (m1 : Mem) (hI : Idx m n m1.N) (h10 : m1.R 10 = 0) (h11 : m1.R 11 = 1)
    (h17 : m1.R 17 = 2) (P : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ)
    (hP : ∀ j l : Fin n, m1.R (bP m n + j * n + l) = P j l)
    (hz : ∀ l : Fin n, m1.R (bz m n + l) = z l) (h0 : P *ᵥ z ≠ 0) :
    H g2 m1 (fun m' => ∃ (h : Fin n → ℝ) (c : ℝ), 0 < c ∧ (∀ j, h j = c * (P *ᵥ z) j) ∧
      1 / 4 ≤ ∑ j, h j ^ 2 ∧ ∑ j, h j ^ 2 ≤ 1 ∧ ∀ j : Fin n, m'.R (bh m n + j) = h j)
      (g2Cost n) := by
  have bs := bases m n
  have bsh : bh m n = bz m n + n := rfl
  set v : ℕ → ℝ := ext (P *ᵥ z) with hv
  unfold g2 g2Cost
  have s1 := hS_spec (m := m) (n := n) m1 hI
    (fun j l => if h : j < n ∧ l < n then P ⟨j, h.1⟩ ⟨l, h.2⟩ else 0) (ext z)
    (fun j hj l hl => by rw [dif_pos ⟨hj, hl⟩]; exact hP ⟨j, hj⟩ ⟨l, hl⟩)
    (fun l hl => by rw [hz ⟨l, hl⟩]; simp [ext, hl])
  refine H.seq s1 (fun m2 ⟨v2, F2, N2⟩ => ?_)
  have hI2 : Idx m n m2.N := hI.congr (fun x hx => N2 x (by omega))
  have V2 : ∀ j < n, m2.R (bh m n + j) = v j := by
    intro j hj
    rw [v2 j hj, hv]
    have : ext (P *ᵥ z) j = (P *ᵥ z) ⟨j, hj⟩ := by simp [ext, hj]
    rw [this]
    unfold mulVec dotProduct
    rw [← Fin.sum_univ_eq_sum_range (fun l =>
      (if h : j < n ∧ l < n then P ⟨j, h.1⟩ ⟨l, h.2⟩ else 0) * ext z l) n]
    refine sum_congr rfl fun l _ => ?_
    rw [dif_pos ⟨hj, l.isLt⟩, ext_fin]
  have c10 : m2.R 10 = 0 := by rw [F2 10 (by unfold Reg; omega) (by omega), h10]
  refine H.seq (maxS_spec m2 hI2 c10 v V2) (fun m3 ⟨⟨mx1, mx2⟩, F3, N3⟩ => ?_)
  have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
  set M := m3.R 21 with hM
  have Mpos : 0 < M ∧ ∃ j < n, |v j| = M := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h0
    have vi : v i ≠ 0 := by simpa [hv] using hi
    have : 0 < M := lt_of_lt_of_le (abs_pos.2 vi) (mx1 i i.isLt)
    rcases mx2 with h | h
    · exact absurd h this.ne'
    · exact ⟨this, h⟩
  obtain ⟨Mp, j0, hj0, hj0M⟩ := Mpos
  have V3 : ∀ j < n, m3.R (bh m n + j) = v j := fun j hj => by
    rw [F3 _ (by omega), V2 j hj]
  refine H.seq (divS_spec 21 (by simp) m3 hI3 v M hM.symm V3) (fun m4 ⟨v4, F4, N4⟩ => ?_)
  have hI4 : Idx m n m4.N := hI3.congr (fun x hx => N4 x (by omega))
  set w : ℕ → ℝ := fun j => v j / M with hw
  set S0 := ∑ j ∈ range n, w j * w j with hS0
  have w1 : ∀ j < n, w j * w j ≤ 1 := by
    intro j hj
    have h1 : |w j| ≤ 1 := by
      simp only [hw, abs_div, abs_of_pos Mp]
      rw [div_le_one Mp]; exact mx1 j hj
    have := abs_le.1 h1
    nlinarith [this.1, this.2]
  have S0le : S0 ≤ n := by
    have : S0 ≤ ∑ _j ∈ range n, (1 : ℝ) := sum_le_sum fun j hj => w1 j (mem_range.1 hj)
    simpa using this
  have S0ge : 1 ≤ S0 := by
    have h1 : w j0 * w j0 = 1 := by
      have : |w j0| = 1 := by
        simp only [hw, abs_div, abs_of_pos Mp, hj0M]
        exact div_self Mp.ne'
      rw [← abs_mul_abs_self, this, one_mul]
    rw [← h1]
    exact single_le_sum (f := fun j => w j * w j) (fun _ _ => mul_self_nonneg _)
      (mem_range.2 hj0)
  have s4 : H (.op (.nconst 31 0)) m4 (fun m5 => m5.R = m4.R ∧ m5.N 31 = 0 ∧
      ∀ x, x ≠ 31 → m5.N x = m4.N x) 0 := by
    refine ⟨_, _, _, Exec.op _ m4, le_rfl, rfl, by simp [Op.eff], fun x hx => ?_⟩
    simp [Op.eff, Function.update_of_ne hx]
  refine H.seq s4 (fun m5 ⟨R5, k5, N5⟩ => ?_)
  have idx31 : ∀ (m' m'' : Mem), Idx m n m''.N → (∀ x < 30, m'.N x = m''.N x) → Idx m n m'.N :=
    fun _ _ h e => h.congr e
  have hI5 : Idx m n m5.N := idx31 _ _ hI4 (fun x hx => N5 x (by omega))
  have V5 : ∀ j < n, m5.R (bh m n + j) = w j := fun j hj => by rw [R5]; exact v4 j hj
  refine H.seq (normS_spec m5 hI5 w V5) (fun m6 ⟨v6, F6, N6⟩ => ?_)
  have hI6 : Idx m n m6.N := hI5.congr (fun x hx => N6 x (by omega))
  -- the halving loop
  set I : Mem → Prop := fun m' => Idx m n m'.N ∧ m'.N 31 ≤ n ∧ m'.R 11 = 1 ∧ m'.R 17 = 2 ∧
    (∀ j < n, m'.R (bh m n + j) = w j / 2 ^ (m'.N 31)) ∧
    m'.R 22 = S0 / 4 ^ (m'.N 31) ∧ (1 / 4 ≤ m'.R 22) with hI
  have const : ∀ a, (a = 11 ∨ a = 17) → m6.R a = m1.R a := by
    intro a ha
    rw [F6 a (by omega), R5, F4 a (by omega) (by omega), F3 a (by omega),
      F2 a (by unfold Reg; omega) (by omega)]
  have I6 : I m6 := by
    have k6 : m6.N 31 = 0 := by rw [N6 31 (by decide), k5]
    refine ⟨hI6, by omega, by rw [const 11 (Or.inl rfl), h11], by rw [const 17 (Or.inr rfl), h17],
      fun j hj => ?_, by rw [v6, k6, ← hS0]; simp, by rw [v6, ← hS0]; linarith⟩
    rw [k6, pow_zero, div_one, F6 _ (by omega), V5 j hj]
  have L := H.loop (c := .rlt 11 22) (body := .seq (.op (.nadd 31 31 1)) (.seq (divS 17) normS))
    (I := I) (μ := fun m' => n - m'.N 31) (r := n * 1 + n * 2)
    (fun m' h => by rw [h.1.i0, h.1.i1]; exact Nat.one_pos)
    (fun m7 h hc => by
      obtain ⟨h7, kn, c11, c17, V7, s7, low⟩ := h
      have big : 1 < m7.R 22 := by simpa only [Cond.holds, c11] using hc
      set k := m7.N 31 with hk
      have klt : k < n := by
        rw [s7] at big
        have h4 : (4 : ℝ) ^ k < S0 := by
          rwa [lt_div_iff₀ (by positivity), one_mul] at big
        have h5 : k < 4 ^ k := Nat.lt_pow_self (by norm_num)
        have h6 : (4 : ℝ) ^ k < n := lt_of_lt_of_le h4 S0le
        have h7 : 4 ^ k < n := by exact_mod_cast h6
        omega
      have t1 : H (.op (.nadd 31 31 1)) m7 (fun m8 => m8.R = m7.R ∧ m8.N 31 = k + 1 ∧
          ∀ x, x ≠ 31 → m8.N x = m7.N x) 0 := by
        refine ⟨_, _, _, Exec.op _ m7, le_rfl, rfl, by simp [Op.eff, h7.i1, ← hk], fun x hx => ?_⟩
        simp [Op.eff, Function.update_of_ne hx]
      refine (H.seq (r2 := n * 1 + n * 2) t1 (fun m8 ⟨R8, k8, N8⟩ => ?_)).mono (fun _ h => h)
        (by omega)
      have hI8 : Idx m n m8.N := idx31 _ _ h7 (fun x hx => N8 x (by omega))
      refine H.seq (divS_spec 17 (by simp) m8 hI8 (fun j => w j / 2 ^ k) 2 (by rw [R8, c17])
        (fun j hj => by rw [R8]; exact V7 j hj)) (fun m9 ⟨v9, F9, N9⟩ => ?_)
      have hI9 : Idx m n m9.N := hI8.congr (fun x hx => N9 x (by omega))
      have V9 : ∀ j < n, m9.R (bh m n + j) = w j / 2 ^ (k + 1) := fun j hj => by
        rw [v9 j hj, div_div, ← pow_succ]
      refine (normS_spec m9 hI9 (fun j => w j / 2 ^ (k + 1)) V9).mono
        (fun m10 ⟨v10, F10, N10⟩ => ?_) le_rfl
      have k10 : m10.N 31 = k + 1 := by rw [N10 31 (by decide), N9 31 (by decide), k8]
      have sum10 : m10.R 22 = S0 / 4 ^ (k + 1) := by
        rw [v10, hS0, sum_div]
        refine sum_congr rfl fun j _ => ?_
        rw [div_mul_div_comm, ← mul_pow]
        norm_num
      have c : ∀ a, (a = 11 ∨ a = 17) → m10.R a = m7.R a := fun a ha => by
        rw [F10 a (by omega), F9 a (by omega) (by omega), R8]
      have low10 : 1 / 4 ≤ m10.R 22 := by
        have : S0 / 4 ^ (k + 1) = m7.R 22 / 4 := by rw [s7, pow_succ, div_div]
        rw [sum10, this]
        linarith
      refine ⟨⟨hI9.congr (fun x hx => N10 x (by omega)), by omega,
        by rw [c 11 (Or.inl rfl), c11], by rw [c 17 (Or.inr rfl), c17],
        fun j hj => by rw [k10, F10 _ (by omega), V9 j hj], by rw [k10, sum10], low10⟩, ?_⟩
      rw [k10]; omega) m6 I6
  have mu6 : n - m6.N 31 ≤ n := Nat.sub_le _ _
  refine L.mono (fun m7 ⟨h, hc⟩ => ?_) (by
    simp only [Cond.cost]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ mu6) _)
  obtain ⟨h7, kn, c11, c17, V7, s7, low⟩ := h
  have le1 : m7.R 22 ≤ 1 := by simpa only [Cond.holds, c11, not_lt] using hc
  set k := m7.N 31 with hk
  have hsum : ∑ j : Fin n, (w j / 2 ^ k) ^ 2 = m7.R 22 := by
    rw [s7, Fin.sum_univ_eq_sum_range (fun j => (w j / 2 ^ k) ^ 2) n, hS0, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [div_pow, ← pow_mul, mul_comm k 2, pow_mul, pow_two (w j)]
    norm_num
  refine ⟨fun j => w j / 2 ^ k, 1 / (M * 2 ^ k), by positivity, fun j => ?_,
    by rw [hsum]; exact low, by rw [hsum]; exact le1, fun j => V7 j j.isLt⟩
  simp only [hw, hv, ext_fin]
  rw [div_div, one_div, inv_mul_eq_div]

end VecBalPoly.Dev.L21
end

section
set_option autoImplicit false
set_option linter.all false

/-! Reading the listing of a state (with one more real appended). -/

namespace VecBalPoly.Dev.L21

open VecBalPoly MatMulTimeLP Finset Matrix
open Classical

variable {m n : ℕ}

lemma cell_lt'' {a b i j : ℕ} (hi : i < a) (hj : j < b) : i * b + j < a * b := by
  have : (i + 1) * b ≤ a * b := Nat.mul_le_mul_right _ hi
  have e : (i + 1) * b = i * b + b := by ring
  omega

/-! ### The input list -/

lemma length_vecToList (v : Fin n → ℝ) : (vecToList v).length = n := by simp [vecToList]

lemma matToList_succ {a b : ℕ} (M : Matrix (Fin (a + 1)) (Fin b) ℝ) :
    matToList M = vecToList (M 0) ++ matToList (fun i => M i.succ) := by
  unfold matToList
  rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]

lemma length_matToList {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    (matToList M).length = a * b := by
  induction a with
  | zero => simp [matToList]
  | succ a ih =>
      rw [matToList_succ, List.length_append, length_vecToList, ih (fun i => M i.succ)]
      ring

lemma get_vec (v : Fin n → ℝ) (j : Fin n) : (vecToList v).getD j 0 = v j := by
  rw [List.getD_eq_getElem _ _ (by rw [length_vecToList]; exact j.isLt)]
  simp [vecToList]

lemma get_mat {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) (j : Fin b) :
    (matToList M).getD (i * b + j) 0 = M i j := by
  induction a with
  | zero => exact i.elim0
  | succ a ih =>
      rw [matToList_succ]
      refine Fin.cases ?_ (fun i' => ?_) i
      · rw [Fin.val_zero, Nat.zero_mul, Nat.zero_add,
          List.getD_append _ _ _ _ (by rw [length_vecToList]; exact j.isLt), get_vec]
      · rw [List.getD_append_right _ _ _ _ (by
          rw [length_vecToList, Fin.val_succ, Nat.succ_mul]; lia), length_vecToList,
          show (i'.succ : ℕ) * b + j - b = i' * b + j by
            rw [Fin.val_succ, Nat.succ_mul]; omega]
        exact ih (fun i => M i.succ) i'

/-- Read a block which follows `pre`. -/
lemma get_mid (pre blk suf : List ℝ) (o a : ℕ) (ho : pre.length = o) (ha : a < blk.length) :
    (pre ++ blk ++ suf).getD (o + a) 0 = blk.getD a 0 := by
  rw [List.getD_append _ _ _ _ (by rw [List.length_append]; lia),
    List.getD_append_right _ _ _ _ (by lia), show o + a - pre.length = a by lia]

noncomputable def inputL (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (ε : ℝ) : List ℝ :=
  stateLayout A st ++ [ε]

section Input

variable (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (ε : ℝ)

lemma in_split : inputL A st ε
    = [(m : ℝ), (n : ℝ)] ++ matToList A ++ vecToList st.x
      ++ vecToList (fun j => if j ∈ st.V then (1 : ℝ) else 0)
      ++ matToList (Matrix.of fun i j => if j ∈ st.T i then (1 : ℝ) else 0) ++ vecToList st.c
      ++ vecToList st.r ++ [ε] := rfl

lemma length_inputL : (inputL A st ε).length = (3 + 2 * (m * n) + 2 * n + 2 * m) := by
  rw [in_split]
  simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
    List.length_nil]
  ring

lemma in_m : (inputL A st ε).getD 0 0 = (m : ℝ) := by simp [inputL, stateLayout, layout]

lemma in_n : (inputL A st ε).getD 1 0 = (n : ℝ) := by simp [inputL, stateLayout, layout]

lemma in_A (i : Fin m) (j : Fin n) :
    (inputL A st ε).getD (2 + (i * n + j)) 0 = A i j := by
  have h := cell_lt'' i.isLt j.isLt
  rw [in_split]
  simp only [List.append_assoc]
  rw [← List.append_assoc [(m : ℝ), (n : ℝ)],
    get_mid _ (matToList A) _ 2 _ rfl (by rw [length_matToList]; exact h), get_mat]

lemma in_x (j : Fin n) : (inputL A st ε).getD (2 + m * n + j) 0 = st.x j := by
  rw [in_split]
  simp only [List.append_assoc]
  rw [← List.append_assoc [(m : ℝ), (n : ℝ)], ← List.append_assoc (_ ++ matToList A),
    get_mid _ (vecToList st.x) _ (2 + m * n) _ (by
      simp only [List.length_append, length_matToList, List.length_cons, List.length_nil])
      (by rw [length_vecToList]; exact j.isLt), get_vec]

lemma in_V (j : Fin n) :
    (inputL A st ε).getD (2 + m * n + n + j) 0 = if j ∈ st.V then 1 else 0 := by
  rw [in_split]
  simp only [List.append_assoc]
  rw [← List.append_assoc [(m : ℝ), (n : ℝ)], ← List.append_assoc (_ ++ matToList A),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x),
    get_mid _ (vecToList (fun j => if j ∈ st.V then (1 : ℝ) else 0)) _ (2 + m * n + n) _ (by
      simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
        List.length_nil])
      (by rw [length_vecToList]; exact j.isLt), get_vec]

lemma in_T (i : Fin m) (j : Fin n) :
    (inputL A st ε).getD (2 + m * n + n + n + (i * n + j)) 0
      = if j ∈ st.T i then 1 else 0 := by
  have h := cell_lt'' i.isLt j.isLt
  rw [in_split]
  simp only [List.append_assoc]
  rw [← List.append_assoc [(m : ℝ), (n : ℝ)], ← List.append_assoc (_ ++ matToList A),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x ++ _),
    get_mid _ (matToList (Matrix.of fun i j => if j ∈ st.T i then (1 : ℝ) else 0)) _
      (2 + m * n + n + n) _
      (by simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
        List.length_nil])
      (by rw [length_matToList]; exact h), get_mat, Matrix.of_apply]

lemma in_c (i : Fin m) :
    (inputL A st ε).getD (2 + m * n + n + n + m * n + i) 0 = st.c i := by
  rw [in_split]
  simp only [List.append_assoc]
  rw [← List.append_assoc [(m : ℝ), (n : ℝ)], ← List.append_assoc (_ ++ matToList A),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x ++ _),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x ++ _ ++ _),
    get_mid _ (vecToList st.c) _ (2 + m * n + n + n + m * n) _
      (by simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
        List.length_nil])
      (by rw [length_vecToList]; exact i.isLt), get_vec]

lemma in_r (i : Fin m) :
    (inputL A st ε).getD (2 + m * n + n + n + m * n + m + i) 0 = st.r i := by
  rw [in_split]
  simp only [List.append_assoc]
  rw [← List.append_assoc [(m : ℝ), (n : ℝ)], ← List.append_assoc (_ ++ matToList A),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x ++ _),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x ++ _ ++ _),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x ++ _ ++ _ ++ _),
    get_mid _ (vecToList st.r) _ (2 + m * n + n + n + m * n + m) _
      (by simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
        List.length_nil])
      (by rw [length_vecToList]; exact i.isLt), get_vec]

lemma in_eps : (inputL A st ε).getD (2 + m * n + n + n + m * n + m + m) 0 = ε := by
  rw [in_split, List.getD_append_right _ _ _ _ (by
    simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
      List.length_nil]
    lia)]
  have : ∀ x, x = 0 → ([ε] : List ℝ).getD x 0 = ε := fun x hx => by rw [hx]; rfl
  apply this
  simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
    List.length_nil]
  lia

end Input

end VecBalPoly.Dev.L21
end

section
set_option autoImplicit false
set_option linter.all false

/-! The host program of Lemma 2.1 and the assembly. -/

namespace VecBalPoly.Dev.L21

open VecBalPoly VecBalPoly.Dev.RAM VecBalPoly.Dev.D1P VecBalPoly.Dev.Reloc MatMulTimeLP Finset
  Matrix

open Classical

variable {m n : ℕ}

/-- The length of `stateLayout`. -/
def ell (m n : ℕ) : ℕ := 2 + 2 * (m * n) + 2 * n + 2 * m

/-! ### Evaluating blocks of index instructions -/

/-- Run index instructions on a table of known cell values. -/
def nev : List Op → List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | [], e => some e
  | .nconst i v :: l, e => nev l ((i, v) :: e)
  | .nadd i j k :: l, e =>
      (e.lookup j).bind fun a => (e.lookup k).bind fun b => nev l ((i, a + b) :: e)
  | .nsub i j k :: l, e =>
      (e.lookup j).bind fun a => (e.lookup k).bind fun b => nev l ((i, a - b) :: e)
  | _ :: _, _ => none

/-- The index cell written by an index instruction. -/
def dstN : Op → ℕ
  | .nconst i _ => i
  | .nadd i _ _ => i
  | .nsub i _ _ => i
  | _ => 0

def Agrees (e : List (ℕ × ℕ)) (N : ℕ → ℕ) : Prop := ∀ c v, e.lookup c = some v → N c = v

lemma Agrees.nil (N : ℕ → ℕ) : Agrees [] N := fun c v h => by simp at h

lemma Agrees.cons {e : List (ℕ × ℕ)} {N : ℕ → ℕ} (h : Agrees e N) {c v : ℕ} (hc : N c = v) :
    Agrees ((c, v) :: e) N := by
  intro x y hx
  rw [List.lookup_cons] at hx
  by_cases q : x = c
  · subst q; simp at hx; rw [hc, hx]
  · rw [beq_false_of_ne q] at hx; exact h x y hx

lemma Agrees.upd {e : List (ℕ × ℕ)} {N : ℕ → ℕ} (h : Agrees e N) (i v : ℕ) :
    Agrees ((i, v) :: e) (Function.update N i v) := by
  intro x y hx
  rw [List.lookup_cons] at hx
  by_cases q : x = i
  · subst q; simp at hx; rw [Function.update_self, hx]
  · rw [beq_false_of_ne q] at hx; rw [Function.update_of_ne q]; exact h x y hx

lemma nev_spec : ∀ (l : List Op) (e e' : List (ℕ × ℕ)) (m0 : Mem), nev l e = some e' →
    Agrees e m0.N → (effs l m0).R = m0.R ∧ Agrees e' (effs l m0).N ∧
      ∀ x, (∀ o ∈ l, dstN o ≠ x) → (effs l m0).N x = m0.N x := by
  intro l
  induction l with
  | nil =>
      intro e e' m0 h ha
      simp only [nev, Option.some.injEq] at h
      subst h
      exact ⟨rfl, ha, fun _ _ => rfl⟩
  | cons o l ih =>
      intro e e' m0 h ha
      have step : ∀ (i v : ℕ), dstN o = i → o.eff m0 = ⟨m0.R, Function.update m0.N i v⟩ →
          nev l ((i, v) :: e) = some e' →
          (effs (o :: l) m0).R = m0.R ∧ Agrees e' (effs (o :: l) m0).N ∧
            ∀ x, (∀ o' ∈ o :: l, dstN o' ≠ x) → (effs (o :: l) m0).N x = m0.N x := by
        intro i v hd he hn
        have q : effs (o :: l) m0 = effs l (o.eff m0) := rfl
        rw [q, he]
        obtain ⟨a, b, c⟩ := ih _ _ ⟨m0.R, Function.update m0.N i v⟩ hn (ha.upd i v)
        refine ⟨a, b, fun x hx => ?_⟩
        rw [c x (fun o' ho' => hx o' (List.mem_cons_of_mem _ ho'))]
        have : x ≠ i := fun w => hx o List.mem_cons_self (hd.trans w.symm)
        exact Function.update_of_ne this _ _
      cases o with
      | nconst i v => exact step i v rfl rfl h
      | nadd i j k =>
          simp only [nev, Option.bind_eq_some_iff] at h
          obtain ⟨a, ha1, b, hb1, h⟩ := h
          exact step i (a + b) rfl (by simp only [Op.eff, ha _ _ ha1, ha _ _ hb1]) h
      | nsub i j k =>
          simp only [nev, Option.bind_eq_some_iff] at h
          obtain ⟨a, ha1, b, hb1, h⟩ := h
          exact step i (a - b) rfl (by simp only [Op.eff, ha _ _ ha1, ha _ _ hb1]) h
      | rconst _ _ => simp [nev] at h
      | radd _ _ _ => simp [nev] at h
      | rsub _ _ _ => simp [nev] at h
      | rmul _ _ _ => simp [nev] at h
      | rdiv _ _ _ => simp [nev] at h
      | rload _ _ => simp [nev] at h
      | rstore _ _ => simp [nev] at h
      | nload _ _ => simp [nev] at h
      | nstore _ _ => simp [nev] at h

/-! ### Preparation -/

def lenS : Stmt :=
  .seq (mulN 4 2 3 40) (.seq (mulN 5 3 3 40)
    (RAM.block [.nadd 6 4 4, .nadd 6 6 3, .nadd 6 6 3, .nadd 6 6 2, .nadd 6 6 2, .nadd 6 6 1,
      .nadd 6 6 1, .nsub 7 6 1, .nsub 7 7 1, .nsub 8 6 1, .nadd 16 3 5, .nconst 15 101,
      .nadd 15 15 6, .nadd 15 15 16]))

def copyBody : Stmt :=
  RAM.block [.nsub 31 8 30, .nadd 32 31 31, .nadd 32 32 32, .rload 0 31, .nadd 33 32 1, .rstore 33 0,
    .nconst 34 403, .nadd 34 32 34, .rstore 34 0, .rconst 0 0, .nadd 35 33 1, .rstore 35 0]

def copyS : Stmt := forN 30 7 copyBody

def mS : Stmt :=
  .seq (RAM.block [.rconst 4 1, .rconst 0 0])
    (.seq (forN 30 2 (.op (.radd 0 0 4)))
      (RAM.block [.nconst 12 1, .rstore 12 0, .nconst 13 3, .rstore 13 0, .nconst 13 403,
        .rstore 13 0, .rconst 8 0, .nconst 14 2, .rstore 14 8]))

def nS : Stmt :=
  .seq (forN 30 3 (.op (.radd 8 8 4)))
    (RAM.block [.nconst 12 5, .rstore 12 8, .nconst 13 7, .rstore 13 8, .nconst 13 407,
      .rstore 13 8, .rconst 12 0, .nconst 14 6, .rstore 14 12])

def epsS : Stmt :=
  RAM.block [.rconst 12 (1 / 17592186044416), .rdiv 12 12 8, .rdiv 12 12 8, .rdiv 12 12 8,
    .rdiv 12 12 8, .nadd 11 6 6, .nadd 11 11 11, .nadd 11 11 1, .rstore 11 12]

def prepS : Stmt :=
  .seq decode (.seq lenS (.seq copyS (.seq mS (.seq nS epsS))))

/-- The host index registers set up by `prepS`. -/
structure HN (m n : ℕ) (N : ℕ → ℕ) : Prop where
  i0 : N 0 = 0
  i1 : N 1 = 1
  i2 : N 2 = m
  i3 : N 3 = n
  i5 : N 5 = n * n
  i6 : N 6 = ell m n
  i15 : N 15 = 101 + ell m n + (n + n * n)
  i16 : N 16 = n + n * n

lemma HN.congr {N N' : ℕ → ℕ} (h : HN m n N)
    (e : ∀ x, (x < 10 ∨ x = 15 ∨ x = 16) → N' x = N x) : HN m n N' := by
  obtain ⟨a, b, c, d, f, g, i, j⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e _ (by decide)] <;> assumption

lemma lenS_spec (m0 : Mem) (z : m0.N 0 = 0) (o : m0.N 1 = 1) (hm : m0.N 2 = m)
    (hn : m0.N 3 = n) :
    H lenS m0 (fun m' => HN m n m'.N ∧ m'.N 7 = ell m n - 2 ∧ m'.N 8 = ell m n - 1 ∧
      m'.R = m0.R ∧ ∀ x, 900 ≤ x → m'.N x = m0.N x) 0 := by
  have h1 := H_mulN (d := 4) (a := 2) (b := 3) (c := 40) m0 z o (by decide) (by decide)
  refine (H.seq (r2 := 0) h1 (fun m1 ⟨R1, v1, f1⟩ => ?_)).mono (fun _ h => h) (by decide)
  have z1 : m1.N 0 = 0 := by rw [f1 0 (by decide) (by decide), z]
  have o1 : m1.N 1 = 1 := by rw [f1 1 (by decide) (by decide), o]
  have h2 := H_mulN (d := 5) (a := 3) (b := 3) (c := 40) m1 z1 o1 (by decide) (by decide)
  refine (H.seq (r2 := 0) h2 (fun m2 ⟨R2, v2, f2⟩ => ?_)).mono (fun _ h => h) (by decide)
  have a0 : m2.N 0 = 0 := by rw [f2 0 (by decide) (by decide), z1]
  have a1 : m2.N 1 = 1 := by rw [f2 1 (by decide) (by decide), o1]
  have a2 : m2.N 2 = m := by
    rw [f2 2 (by decide) (by decide), f1 2 (by decide) (by decide), hm]
  have a3 : m2.N 3 = n := by
    rw [f2 3 (by decide) (by decide), f1 3 (by decide) (by decide), hn]
  have a4 : m2.N 4 = m * n := by rw [f2 4 (by decide) (by decide), v1, hm, hn]
  have a5 : m2.N 5 = n * n := by rw [v2, f1 3 (by decide) (by decide), hn]
  have hi : ∀ x, 900 ≤ x → m2.N x = m0.N x := fun x hx => by
    rw [f2 x (by omega) (by omega), f1 x (by omega) (by omega)]
  apply H.block
  have ag : Agrees [(0, 0), (1, 1), (2, m), (3, n), (4, m * n), (5, n * n)] m2.N :=
    ((((((Agrees.nil _).cons a5).cons a4).cons a3).cons a2).cons a1).cons a0
  obtain ⟨hR, hv, hf⟩ := nev_spec [.nadd 6 4 4, .nadd 6 6 3, .nadd 6 6 3, .nadd 6 6 2,
    .nadd 6 6 2, .nadd 6 6 1, .nadd 6 6 1, .nsub 7 6 1, .nsub 7 7 1, .nsub 8 6 1, .nadd 16 3 5,
    .nconst 15 101, .nadd 15 15 6, .nadd 15 15 16] _ _ m2 rfl ag
  have v0 := hv 0 _ rfl
  have v1' := hv 1 _ rfl
  have v2' := hv 2 _ rfl
  have v3 := hv 3 _ rfl
  have v5 := hv 5 _ rfl
  have v6 := hv 6 _ rfl
  have v7 := hv 7 _ rfl
  have v8 := hv 8 _ rfl
  have v15 := hv 15 _ rfl
  have v16 := hv 16 _ rfl
  refine ⟨⟨v0, v1', v2', v3, v5, ?_, ?_, v16⟩, ?_, ?_, by rw [hR, R2, R1], fun x hx => ?_⟩
  · rw [v6]; unfold ell; omega
  · rw [v15]; unfold ell; omega
  · rw [v7]; unfold ell; omega
  · rw [v8]; unfold ell; omega
  · rw [hf x (fun o ho => ?_), hi x hx]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp only [dstN] <;> omega

/-- Cells holding the copies of the input cell `i`. -/
def Dst (i a : ℕ) : Prop := a = 4 * i + 1 ∨ a = 4 * i + 2 ∨ a = 4 * i + 403

lemma copyS_spec (L : ℕ) (hL : 2 ≤ L) (m0 : Mem) (z : m0.N 0 = 0) (o : m0.N 1 = 1)
    (h7 : m0.N 7 = L - 2) (h8 : m0.N 8 = L - 1) :
    H copyS m0 (fun m' => (∀ i, 2 ≤ i → i < L → m'.R (4 * i + 1) = m0.R i ∧
        m'.R (4 * i + 2) = 0 ∧ m'.R (4 * i + 403) = m0.R i) ∧
      (∀ a, a ≠ 0 → (∀ i, 2 ≤ i → i < L → ¬ Dst i a) → m'.R a = m0.R a) ∧
      (∀ x, x < 30 → m'.N x = m0.N x)) 0 := by
  set J : ℕ → Mem → Prop := fun k m' => (∀ i, L - k ≤ i → i < L →
      m'.R (4 * i + 1) = m0.R i ∧ m'.R (4 * i + 2) = 0 ∧ m'.R (4 * i + 403) = m0.R i) ∧
    (∀ a, a ≠ 0 → (∀ i, L - k ≤ i → i < L → ¬ Dst i a) → m'.R a = m0.R a) ∧
    (∀ x, x < 30 → m'.N x = m0.N x) with hJ
  have main := H.for_ (c := 30) (bnd := 7) (K := L - 2) (body := copyBody) (J := J) (r := 0)
    (by decide) (by decide) m0 z o h7
    (fun k m' v ⟨a, b, c⟩ => ⟨a, b, fun x hx => by
      have : x ≠ 30 := by omega
      simp only [Mem.setN, Function.update_of_ne this]
      exact c x hx⟩)
    ⟨fun i hi hi2 => by omega, fun _ _ _ => rfl, fun _ _ => rfl⟩
    (fun k hk m1 ⟨J1, J2, J3⟩ hc hN => by
      set i := L - 1 - k with hi
      have i2 : 2 ≤ i := by omega
      have iL : i < L := by omega
      have e8 : m1.N 8 = L - 1 := by rw [J3 8 (by omega), h8]
      have e1 : m1.N 1 = 1 := by rw [J3 1 (by omega), o]
      have src : m1.R i = m0.R i := by
        refine J2 i (by omega) (fun i' h1 h2 hd => ?_)
        unfold Dst at hd; omega
      refine (H.block (Q := fun m2 => J (k + 1) m2 ∧ ∀ x ≤ 30, m2.N x = m1.N x) ?_).mono
        (fun _ h => h) (by simp [costs, Op.cost])
      set R' := Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update m1.R 0 (m1.R i)) (4 * i + 1) (m1.R i))
          (4 * i + 403) (m1.R i)) 0 0) (4 * i + 2) 0) 0 (((0 : ℚ) : ℝ)) with hR'
      have eff : (effs [.nsub 31 8 30, .nadd 32 31 31, .nadd 32 32 32, .rload 0 31, .nadd 33 32 1,
          .rstore 33 0, .nconst 34 403, .nadd 34 32 34, .rstore 34 0, .rconst 0 0,
          .nadd 35 33 1, .rstore 35 0] m1).R
            = Function.update (Function.update (Function.update (Function.update
              (Function.update m1.R 0 (m1.R i)) (4 * i + 1) (m1.R i)) (4 * i + 403) (m1.R i))
              0 0) (4 * i + 2) 0 ∧
          ∀ x, x ≤ 30 → (effs [.nsub 31 8 30, .nadd 32 31 31, .nadd 32 32 32,
            .rload 0 31, .nadd 33 32 1, .rstore 33 0, .nconst 34 403, .nadd 34 32 34,
            .rstore 34 0, .rconst 0 0, .nadd 35 33 1, .rstore 35 0] m1).N x = m1.N x := by
        have q1 : i + i + (i + i) = 4 * i := by omega
        have q2 : 4 * i + 1 + 1 = 4 * i + 2 := by omega
        constructor
        · simp (disch := omega) only [effs, List.foldl, Op.eff, Function.update_self,
            Function.update_of_ne, e8, e1, hc, ← hi, q1, q2, Rat.cast_zero]
        · intro x hx
          simp (disch := omega) only [effs, List.foldl, Op.eff, Function.update_of_ne]
      obtain ⟨eR, eN⟩ := eff
      have r1 : ∀ a, a ≠ 0 → ¬ Dst i a →
          (Function.update (Function.update (Function.update (Function.update
            (Function.update m1.R 0 (m1.R i)) (4 * i + 1) (m1.R i)) (4 * i + 403) (m1.R i))
            0 0) (4 * i + 2) 0) a = m1.R a := by
        intro a a0 hd
        unfold Dst at hd
        simp (disch := omega) only [Function.update_of_ne]
      refine ⟨⟨fun i' h1 h2 => ?_, fun a a0 hd => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
      · rw [eR]
        by_cases h : i' = i
        · subst h
          refine ⟨?_, ?_, ?_⟩ <;>
            simp (disch := omega) only [Function.update_self, Function.update_of_ne, src]
        · have old := J1 i' (by omega) h2
          refine ⟨?_, ?_, ?_⟩
          · rw [r1 _ (by omega) (by unfold Dst; omega)]; exact old.1
          · rw [r1 _ (by omega) (by unfold Dst; omega)]; exact old.2.1
          · rw [r1 _ (by omega) (by unfold Dst; omega)]; exact old.2.2
      · rw [eR, r1 a a0 (hd i (by omega) iL)]
        exact J2 a a0 (fun i' h1 h2 => hd i' (by omega) h2)
      · rw [eN x (by omega)]
        exact J3 x hx
      · rw [eN x (by omega)])
  refine main.mono (fun m' ⟨⟨a, b, c⟩, _⟩ => ⟨fun i h1 h2 => a i (by omega) h2,
    fun x x0 hx => b x x0 (fun i h1 h2 => hx i (by omega) h2), c⟩) (by simp)

/-- A loop adding `R[4]` to `R[r]`, `N[bnd]` times. -/
lemma count_spec (r bnd K : ℕ) (hb : bnd < 30) (hr : r ≠ 4) (m0 : Mem) (z : m0.N 0 = 0)
    (o : m0.N 1 = 1) (hK : m0.N bnd = K) (h4 : m0.R 4 = 1) (hr0 : m0.R r = 0) :
    H (forN 30 bnd (.op (.radd r r 4))) m0 (fun m' => m'.R r = K ∧
      (∀ a, a ≠ r → m'.R a = m0.R a) ∧ ∀ x < 30, m'.N x = m0.N x) K := by
  have main := H_forR (c := 30) (bnd := bnd) (K := K) (r := 1) (body := .op (.radd r r 4))
    (fun k R => R r = k ∧ ∀ a, a ≠ r → R a = m0.R a) (by decide) hb m0 z o hK
    ⟨by simpa using hr0, fun _ _ => rfl⟩
    (fun k hk m1 ⟨J1, J2⟩ hc hN => by
      refine ⟨_, _, _, Exec.op _ m1, le_rfl, ⟨?_, fun a ha => ?_⟩, fun x _ => rfl⟩
      · simp only [Op.eff, Function.update_self]
        rw [J1, J2 4 (Ne.symm hr), h4]; push_cast; ring
      · simp only [Op.eff, Function.update_of_ne ha]
        exact J2 a ha)
  exact main.mono (fun m' ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩) (by omega)

lemma mS_spec (m0 : Mem) (z : m0.N 0 = 0) (o : m0.N 1 = 1) (hm : m0.N 2 = m) :
    H mS m0 (fun m' => m'.R 4 = 1 ∧ m'.R 8 = 0 ∧ m'.R 1 = m ∧ m'.R 3 = m ∧ m'.R 403 = m ∧
      m'.R 2 = 0 ∧
      (∀ a, a ≠ 0 → a ≠ 1 → a ≠ 2 → a ≠ 3 → a ≠ 4 → a ≠ 8 → a ≠ 403 → m'.R a = m0.R a) ∧
      ∀ x, x < 12 ∨ x = 15 ∨ x = 16 → m'.N x = m0.N x) m := by
  have s1 : H (RAM.block [.rconst 4 1, .rconst 0 0]) m0 (fun m1 => m1.R 4 = 1 ∧ m1.R 0 = 0 ∧
      (∀ a, a ≠ 0 → a ≠ 4 → m1.R a = m0.R a) ∧ m1.N = m0.N) 0 := by
    refine (H.block (Q := fun m1 => m1.R 4 = 1 ∧ m1.R 0 = 0 ∧
      (∀ a, a ≠ 0 → a ≠ 4 → m1.R a = m0.R a) ∧ m1.N = m0.N) ?_).mono (fun _ h => h)
      (by simp [costs, Op.cost])
    simp only [effs, List.foldl, Op.eff]
    refine ⟨?_, ?_, fun a a0 a4 => ?_, trivial⟩
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp (disch := omega) only [Function.update_of_ne]
  unfold mS
  refine (H.seq (r2 := m + 0) s1 (fun m1 ⟨a4, a0, F1, N1⟩ => ?_)).mono (fun _ h => h) (by omega)
  have s2 := count_spec 0 2 m (by decide) (by decide) m1 (by rw [N1, z]) (by rw [N1, o])
    (by rw [N1, hm]) a4 a0
  have s3 : ∀ m2 : Mem, m2.R 0 = m → H (RAM.block [.nconst 12 1, .rstore 12 0, .nconst 13 3,
      .rstore 13 0, .nconst 13 403, .rstore 13 0, .rconst 8 0, .nconst 14 2, .rstore 14 8]) m2
      (fun m3 => m3.R 8 = 0 ∧ m3.R 1 = m ∧ m3.R 3 = m ∧ m3.R 403 = m ∧ m3.R 2 = 0 ∧
        (∀ a, a ≠ 1 → a ≠ 2 → a ≠ 3 → a ≠ 8 → a ≠ 403 → m3.R a = m2.R a) ∧
        ∀ x, x < 12 ∨ x = 15 ∨ x = 16 → m3.N x = m2.N x) 0 := by
    intro m2 h0
    refine (H.block (Q := fun m3 => m3.R 8 = 0 ∧ m3.R 1 = m ∧ m3.R 3 = m ∧ m3.R 403 = m ∧
        m3.R 2 = 0 ∧ (∀ a, a ≠ 1 → a ≠ 2 → a ≠ 3 → a ≠ 8 → a ≠ 403 → m3.R a = m2.R a) ∧
        ∀ x, x < 12 ∨ x = 15 ∨ x = 16 → m3.N x = m2.N x) ?_).mono (fun _ h => h)
      (by simp [costs, Op.cost])
    simp only [effs, List.foldl, Op.eff]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun a b c d e f => ?_, fun x hx => ?_⟩
    · simp [Function.update_apply]
    · simp [Function.update_apply, h0]
    · simp [Function.update_apply, h0]
    · simp [Function.update_apply, h0]
    · simp [Function.update_apply]
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    · simp (disch := omega) only [Function.update_of_ne]
  refine H.seq s2 (fun m2 ⟨b0, F2, N2⟩ => ?_)
  refine (s3 m2 b0).mono (fun m3 ⟨c8, c1, c3, c403, c2, F3, N3⟩ => ⟨?_, c8, c1, c3, c403, c2,
    fun a x0 x1 x2 x3 x4 x8 x403 => ?_, fun x hx => ?_⟩) le_rfl
  · rw [F3 4 (by decide) (by decide) (by decide) (by decide) (by decide), F2 4 (by decide), a4]
  · rw [F3 a x1 x2 x3 x8 x403, F2 a x0, F1 a x0 x4]
  · rw [N3 x hx, N2 x (by omega), N1]

lemma nS_spec (m0 : Mem) (z : m0.N 0 = 0) (o : m0.N 1 = 1) (hn : m0.N 3 = n) (h4 : m0.R 4 = 1)
    (h8 : m0.R 8 = 0) :
    H nS m0 (fun m' => m'.R 8 = n ∧ m'.R 5 = n ∧ m'.R 7 = n ∧ m'.R 407 = n ∧ m'.R 6 = 0 ∧
      (∀ a, a ≠ 5 → a ≠ 6 → a ≠ 7 → a ≠ 8 → a ≠ 12 → a ≠ 407 → m'.R a = m0.R a) ∧
      ∀ x, x < 12 ∨ x = 15 ∨ x = 16 → m'.N x = m0.N x) n := by
  unfold nS
  have s2 := count_spec 8 3 n (by decide) (by decide) m0 z o hn h4 h8
  refine (H.seq (r2 := 0) s2 (fun m1 ⟨b8, F1, N1⟩ => ?_)).mono (fun _ h => h) (by omega)
  refine (H.block (Q := fun m2 => m2.R 8 = n ∧ m2.R 5 = n ∧ m2.R 7 = n ∧ m2.R 407 = n ∧
      m2.R 6 = 0 ∧ (∀ a, a ≠ 5 → a ≠ 6 → a ≠ 7 → a ≠ 12 → a ≠ 407 → m2.R a = m1.R a) ∧
      ∀ x, x < 12 ∨ x = 15 ∨ x = 16 → m2.N x = m1.N x) ?_).mono
    (fun m2 ⟨c8, c5, c7, c407, c6, F2, N2⟩ => ⟨c8, c5, c7, c407, c6,
      fun a x5 x6 x7 x8 x12 x407 => by rw [F2 a x5 x6 x7 x12 x407, F1 a x8],
      fun x hx => by rw [N2 x hx, N1 x (by omega)]⟩)
    (by simp [costs, Op.cost])
  simp only [effs, List.foldl, Op.eff]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun a b c d e f => ?_, fun x hx => ?_⟩
  · simp [Function.update_apply, b8]
  · simp [Function.update_apply, b8]
  · simp [Function.update_apply, b8]
  · simp [Function.update_apply, b8]
  · simp [Function.update_apply]
  · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  · simp (disch := omega) only [Function.update_of_ne]

lemma epsS_spec (m0 : Mem) (L : ℕ) (o : m0.N 1 = 1) (h6 : m0.N 6 = L) (h8 : m0.R 8 = n) :
    H epsS m0 (fun m' => m'.R (4 * L + 1) = 1 / 17592186044416 / n / n / n / n ∧
      (∀ a, a ≠ 12 → a ≠ 4 * L + 1 → m'.R a = m0.R a) ∧
      ∀ x, x ≠ 11 → m'.N x = m0.N x) 4 := by
  refine (H.block (Q := fun m' => m'.R (4 * L + 1) = 1 / 17592186044416 / n / n / n / n ∧
      (∀ a, a ≠ 12 → a ≠ 4 * L + 1 → m'.R a = m0.R a) ∧
      ∀ x, x ≠ 11 → m'.N x = m0.N x) ?_).mono (fun _ h => h) (by simp [costs, Op.cost])
  have e : L + L + (L + L) = 4 * L := by omega
  have q : (((1 / 17592186044416 : ℚ)) : ℝ) = 1 / 17592186044416 := by norm_num
  simp only [effs, List.foldl, Op.eff]
  refine ⟨?_, fun a a1 a2 => ?_, fun x hx => ?_⟩
  · simp (disch := omega) only [Function.update_self, Function.update_of_ne, h6, o, e, h8, q]
  · simp (disch := omega) only [Function.update_self, Function.update_of_ne, h6, o, e]
  · simp (disch := omega) only [Function.update_of_ne]

/-! ### Index cells from `900` on are left alone by low programs -/

def opLo : Op → Bool
  | .nconst i _ => decide (i < 900)
  | .nadd i _ _ => decide (i < 900)
  | .nsub i _ _ => decide (i < 900)
  | .nload i _ => decide (i < 900)
  | .nstore _ _ => false
  | _ => true

def stmtLo : Stmt → Bool
  | .skip => true
  | .op o => opLo o
  | .seq a b => stmtLo a && stmtLo b
  | .ite _ a b => stmtLo a && stmtLo b
  | .loop _ b => stmtLo b

lemma op_hi (o : Op) (h : opLo o = true) (m0 : Mem) (x : ℕ) (hx : 900 ≤ x) :
    (o.eff m0).N x = m0.N x := by
  cases o <;> simp [opLo] at h <;> simp only [Op.eff] <;>
    exact Function.update_of_ne (by omega) _ _

lemma exec_hi {S : Stmt} {m0 m1 : Mem} {t r : ℕ} (h : Exec S m0 m1 t r) :
    stmtLo S = true → ∀ x, 900 ≤ x → m1.N x = m0.N x := by
  induction h with
  | skip m => intro _ x _; rfl
  | op o m => intro hS x hx; exact op_hi o hS m x hx
  | seq _ _ iha ihb =>
      intro hS x hx
      simp only [stmtLo, Bool.and_eq_true] at hS
      rw [ihb hS.2 x hx, iha hS.1 x hx]
  | iteT _ _ ih =>
      intro hS x hx
      simp only [stmtLo, Bool.and_eq_true] at hS
      exact ih hS.1 x hx
  | iteF _ _ _ ih =>
      intro hS x hx
      simp only [stmtLo, Bool.and_eq_true] at hS
      exact ih hS.2 x hx
  | loopF _ _ => intro _ x _; rfl
  | loopT _ _ _ _ ih1 ih2 =>
      intro hS x hx
      rw [ih2 hS x hx, ih1 hS x hx]

lemma H_hi {S : Stmt} {m0 : Mem} {Q : Mem → Prop} {r : ℕ} (hS : stmtLo S = true)
    (h : H S m0 Q r) : H S m0 (fun m' => Q m' ∧ ∀ x, 900 ≤ x → m'.N x = m0.N x) r := by
  obtain ⟨m', t, k, he, hk, hq⟩ := h
  exact ⟨m', t, k, he, hk, hq, exec_hi he hS⟩

/-! ### Fragments -/

lemma FH_ofH {S : Stmt} {m0 : Mem} {Q : Mem → Prop} {r : ℕ} (h : H S m0 Q r) :
    FH (Frag.ofStmt S) m0 Q r := by
  obtain ⟨m', t, k, he, hk, hq⟩ := h
  exact FH.ofExec he hk hq

lemma FH_sub {br cr : ℕ} (hbr : br < 4) (hcr : 1000 ≤ cr) {S : Stmt} {v : Mem} {Q : Mem → Prop}
    {r : ℕ} (hS : H S v Q r) (h : Mem) (hs : Sim br cr h v.R v.N) (z : h.N 0 = 0)
    (o : h.N 1 = 1) :
    FH (reloc br cr (RAM.prog S)) h
      (fun h' => ∃ v', Q v' ∧ Sim br cr h' v'.R v'.N ∧ Fr br cr h h') r := by
  obtain ⟨v', t, k, he, hk, hq⟩ := hS
  have hc : CodeAt (RAM.prog S) 0 (compile S 0) := ⟨[], [Instr.halt], by simp [RAM.prog], rfl⟩
  have hrun := exec_run he 0 hc
  have hh : IsHalted (RAM.prog S) ⟨0 + S.size, v'.R, v'.N⟩ := by
    right
    simp [RAM.prog, compile_length]
  exact (FH_reloc hbr hcr (prog_admissible S) hrun hh h hs z o).mono
    (fun h' q => ⟨v', hq, q.1, q.2⟩) hk

/-! ### Copy loops -/

def copyL (bnd : ℕ) (aops : List Op) : Stmt :=
  forN 30 bnd (.seq (RAM.block aops) (RAM.block [.rload 0 32, .rstore 33 0]))

lemma copy_spec (bnd K : ℕ) (hb : bnd < 30) (aops : List Op) (hc0 : costs aops = 0)
    (src dst : ℕ → ℕ) (m0 : Mem) (z : m0.N 0 = 0) (o : m0.N 1 = 1) (hK : m0.N bnd = K)
    (ha : ∀ k < K, ∀ m1 : Mem, (∀ x < 30, m1.N x = m0.N x) → m1.N 30 = k →
      (effs aops m1).R = m1.R ∧ (effs aops m1).N 32 = src k ∧ (effs aops m1).N 33 = dst k ∧
      ∀ x ≤ 30, (effs aops m1).N x = m1.N x)
    (dinj : ∀ i < K, ∀ j < K, dst i = dst j → i = j)
    (h0 : ∀ k < K, src k ≠ 0 ∧ dst k ≠ 0)
    (hsd : ∀ k < K, ∀ i < k, src k ≠ dst i) :
    H (copyL bnd aops) m0 (fun m' => (∀ k < K, m'.R (dst k) = m0.R (src k)) ∧
      (∀ a, a ≠ 0 → (∀ k < K, a ≠ dst k) → m'.R a = m0.R a) ∧ ∀ x < 30, m'.N x = m0.N x) 0 := by
  have main := H.for_ (c := 30) (bnd := bnd) (K := K)
    (body := .seq (RAM.block aops) (RAM.block [.rload 0 32, .rstore 33 0]))
    (J := fun k m' => (∀ i < k, m'.R (dst i) = m0.R (src i)) ∧
      (∀ a, a ≠ 0 → (∀ i < k, a ≠ dst i) → m'.R a = m0.R a)) (r := 0)
    (by decide) hb m0 z o hK (fun _ _ _ h => h)
    ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk m1 ⟨J1, J2⟩ hc hN => by
      obtain ⟨eR, e32, e33, eN⟩ := ha k hk m1 hN hc
      have s1 : H (RAM.block aops) m1 (fun m2 => m2 = effs aops m1) 0 :=
        (H.block (Q := fun m2 => m2 = effs aops m1) rfl).mono (fun _ h => h) (by rw [hc0])
      refine (H.seq (r2 := 0) s1 (fun m2 e => ?_)).mono (fun _ h => h) (by omega)
      subst e
      refine (H.block (l := [.rload 0 32, .rstore 33 0]) (Q := fun m3 =>
        ((∀ i < k + 1, m3.R (dst i) = m0.R (src i)) ∧
          (∀ a, a ≠ 0 → (∀ i < k + 1, a ≠ dst i) → m3.R a = m0.R a)) ∧
        ∀ x ≤ 30, m3.N x = m1.N x) ?_).mono (fun _ h => h) (by simp [costs, Op.cost])
      have src0 : m1.R (src k) = m0.R (src k) := J2 _ (h0 k hk).1 (hsd k hk)
      have d0 := (h0 k hk).2
      simp only [effs, List.foldl, Op.eff] at eR e32 e33 eN ⊢
      rw [eR, e32, e33, Function.update_self, src0]
      refine ⟨⟨fun i hi => ?_, fun a a0 hd => ?_⟩, eN⟩
      · by_cases h : i = k
        · subst h; rw [Function.update_self]
        · have hik : i < k := by omega
          have n1 : dst i ≠ dst k := fun e => h (dinj i (by omega) k hk e)
          rw [Function.update_of_ne n1, Function.update_of_ne (h0 i (by omega)).2]
          exact J1 i hik
      · rw [Function.update_of_ne (hd k (by omega)), Function.update_of_ne a0]
        exact J2 a a0 (fun i hi => hd i (by omega)))
  exact main.mono (fun m' ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩) (by simp)

/-! ### Phase A -/

lemma getD_state (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (ε : ℝ) :
    (stateLayout A st).length = ell m n ∧
    (∀ i < ell m n, (stateLayout A st).getD i 0 = (inputL A st ε).getD i 0) ∧
    (∀ i, ell m n ≤ i → (stateLayout A st).getD i 0 = 0) ∧
    (inputL A st ε).getD (ell m n) 0 = ε ∧
    (∀ i, ell m n < i → (inputL A st ε).getD i 0 = 0) := by
  have l1 : (inputL A st ε).length = ell m n + 1 := by
    rw [length_inputL]; unfold ell; omega
  have l0 : (stateLayout A st).length = ell m n := by
    have : (inputL A st ε).length = (stateLayout A st).length + 1 := by simp [inputL]
    omega
  refine ⟨l0, fun i hi => ?_, fun i hi => ?_, ?_, fun i hi => ?_⟩
  · exact (List.getD_append _ _ _ _ (by omega)).symm
  · exact List.getD_eq_default _ _ (by omega)
  · have e : ell m n = 2 + m * n + n + n + m * n + m + m := by unfold ell; omega
    rw [e]; exact in_eps A st ε
  · exact List.getD_eq_default _ _ (by omega)

/-- The state of the host after phase A. -/
structure Pre (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (h : Mem) : Prop where
  hn : HN m n h.N
  r1 : ∀ i, h.R (4 * i + 1) = (inputL A st (epsA n)).getD i 0
  r2 : ∀ i, h.R (4 * i + 2) = 0
  r3 : ∀ i < ell m n, h.R (4 * i + 403) = (inputL A st (epsA n)).getD i 0
  h3 : h.R 3 = m
  h7 : h.R 7 = n
  hi : ∀ x, 900 ≤ x → h.N x = 0

lemma prep_spec (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hn : 17 ≤ n) :
    H prepS ⟨fun i => (stateLayout A st).getD i 0, fun _ => 0⟩ (Pre A st)
      (10 * (m + n) + 30 + (m + n + 4)) := by
  set m00 : Mem := ⟨fun i => (stateLayout A st).getD i 0, fun _ => 0⟩ with hm00
  obtain ⟨l0, gA, gB, gE, gF⟩ := getD_state A st (epsA n)
  have hL : 2 ≤ ell m n := by unfold ell; omega
  have g0 : (stateLayout A st).getD 0 0 = (m : ℝ) := by
    rw [gA 0 (by omega)]; exact in_m A st _
  have g1' : (stateLayout A st).getD 1 0 = (n : ℝ) := by
    rw [gA 1 (by omega)]; exact in_n A st _
  suffices h : H prepS m00 (fun h => HN m n h.N ∧
      (∀ i, h.R (4 * i + 1) = (inputL A st (epsA n)).getD i 0) ∧
      (∀ i, h.R (4 * i + 2) = 0) ∧
      (∀ i < ell m n, h.R (4 * i + 403) = (inputL A st (epsA n)).getD i 0) ∧
      h.R 3 = m ∧ h.R 7 = n) (10 * (m + n) + 30 + (m + n + 4)) by
    have h' := H_hi (S := prepS) (by rfl) h
    refine h'.mono (fun x ⟨⟨a, b, c, d, e, f⟩, g⟩ => ⟨a, b, c, d, e, f, fun y hy => ?_⟩) le_rfl
    rw [g y hy]
  unfold prepS
  have s1 := decode_spec m n (by omega) m00 g0 g1'
  refine (H.seq (r2 := 0 + (0 + (m + (n + 4)))) s1 (fun m1 ⟨z1, o1, a1, b1, F1⟩ => ?_)).mono
    (fun _ h => h) (by omega)
  have s2 := lenS_spec (m := m) (n := n) m1 z1 o1 a1 b1
  refine H.seq s2 (fun m2 ⟨hn2, e7, e8, R2, _⟩ => ?_)
  have s3 := copyS_spec (ell m n) hL m2 hn2.i0 hn2.i1 e7 e8
  refine H.seq s3 (fun m3 ⟨c3, F3, N3⟩ => ?_)
  have hn3 : HN m n m3.N := hn2.congr (fun x hx => N3 x (by omega))
  have s4 := mS_spec (m := m) m3 hn3.i0 hn3.i1 hn3.i2
  refine H.seq s4 (fun m4 ⟨d4, d8, d1, d3, d403, d2, F4, N4⟩ => ?_)
  have hn4 : HN m n m4.N := hn3.congr (fun x hx => N4 x (by omega))
  have s5 := nS_spec (n := n) m4 hn4.i0 hn4.i1 hn4.i3 d4 d8
  refine H.seq s5 (fun m5 ⟨e8', e5, e7', e407, e6, F5, N5⟩ => ?_)
  have hn5 : HN m n m5.N := hn4.congr (fun x hx => N5 x (by omega))
  have s6 := epsS_spec (n := n) m5 (ell m n) hn5.i1 hn5.i6 e8'
  refine s6.mono (fun m6 ⟨f1, F6, N6⟩ => ?_) le_rfl
  have hn6 : HN m n m6.N := hn5.congr (fun x hx => N6 x (by omega))
  have R20 : ∀ a, a ≠ 0 → a ≠ 1 → m2.R a = (stateLayout A st).getD a 0 := fun a x y => by
    rw [R2, F1 a x y]
  have late : ∀ a, a ≠ 1 → a ≠ 2 → a ≠ 3 → a ≠ 4 → a ≠ 5 → a ≠ 6 → a ≠ 7 → a ≠ 8 → a ≠ 12 →
      a ≠ 0 → a ≠ 403 → a ≠ 407 → a ≠ 4 * ell m n + 1 → m6.R a = m3.R a := by
    intro a p1 p2 p3 p4 p5 p6 p7 p8 p12 p0 p403 p407 pL
    rw [F6 a p12 pL, F5 a p5 p6 p7 p8 p12 p407, F4 a p0 p1 p2 p3 p4 p8 p403]
  have eps_eq : (1 / 17592186044416 / n / n / n / n : ℝ) = epsA n := by
    rw [(eps_facts hn).2.2.2.2]
    field_simp
  have c1 : m6.R 1 = m := by
    rw [F6 1 (by omega) (by omega), F5 1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), d1]
  have c2 : m6.R 2 = 0 := by
    rw [F6 2 (by omega) (by omega), F5 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), d2]
  have c3' : m6.R 3 = m := by
    rw [F6 3 (by omega) (by omega), F5 3 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), d3]
  have c403 : m6.R 403 = m := by
    rw [F6 403 (by omega) (by omega), F5 403 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), d403]
  have c5 : m6.R 5 = n := by rw [F6 5 (by omega) (by omega), e5]
  have c6 : m6.R 6 = 0 := by rw [F6 6 (by omega) (by omega), e6]
  have c7 : m6.R 7 = n := by rw [F6 7 (by omega) (by omega), e7']
  have c407 : m6.R 407 = n := by rw [F6 407 (by omega) (by omega), e407]
  refine ⟨hn6, fun i => ?_, fun i => ?_, fun i hi => ?_, c3', c7⟩
  · rcases Nat.lt_or_ge i 2 with h2 | h2
    · interval_cases i
      · rw [show 4 * 0 + 1 = 1 from rfl, c1, in_m]
      · rw [show 4 * 1 + 1 = 5 from rfl, c5, in_n]
    · rcases lt_trichotomy i (ell m n) with h | h | h
      · rw [late _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), (c3 i h2 h).1,
          R20 i (by omega) (by omega), gA i h]
      · subst h
        rw [f1, gE, eps_eq]
      · rw [late _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          F3 _ (by omega) (fun i' _ h' => by unfold Dst; omega), R20 _ (by omega) (by omega),
          gB _ (by omega), gF i h]
  · rcases Nat.lt_or_ge i 2 with h2 | h2
    · interval_cases i
      · exact c2
      · exact c6
    · rw [late _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      rcases Nat.lt_or_ge i (ell m n) with h | h
      · exact (c3 i h2 h).2.1
      · rw [F3 _ (by omega) (fun i' _ h' => by unfold Dst; omega), R20 _ (by omega) (by omega),
          gB _ (by omega)]
  · rcases Nat.lt_or_ge i 2 with h2 | h2
    · interval_cases i
      · rw [show 4 * 0 + 403 = 403 from rfl, c403, in_m]
      · rw [show 4 * 1 + 403 = 407 from rfl, c407, in_n]
    · rw [late _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), (c3 i h2 hi).2.2,
        R20 i (by omega) (by omega), gA i hi]

lemma bg_eq (m n : ℕ) : bg m n = 101 + ell m n := by
  unfold bg br bc bT bV bx ell; omega

/-! ### Phase B: the black box `D.1` -/

def bOps : List Op :=
  [.nadd 31 6 30, .nadd 31 31 1, .nadd 31 31 31, .nadd 31 31 31, .nadd 32 31 1, .nconst 33 403,
    .nadd 33 31 33]

noncomputable def fragB (P1 : Program) : Frag :=
  Frag.guard 0 2 ((reloc 1 1000 P1).seq (Frag.ofStmt (copyL 16 bOps)))

/-- The state of the host after phase B. -/
structure Mid (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (h : Mem) : Prop where
  hn : HN m n h.N
  z2 : ∀ i, h.N (3 * i + 1001) = 0
  z3 : ∀ i, h.N (3 * i + 1002) = 0
  r2 : ∀ i, h.R (4 * i + 2) = 0
  r3 : ∀ i < ell m n, h.R (4 * i + 403) = (inputL A st (epsA n)).getD i 0
  h3 : h.R 3 = m
  h7 : h.R 7 = n
  hD : m ≠ 0 → Approx A st (fun j => h.R (4 * (bg m n + j) + 3))
    (Matrix.of fun j k : Fin n => h.R (4 * (bH m n + j * n + k) + 3))

/-- What `D.1` delivers for this state. -/
def D1Run (P1 : Program) (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (B1 : ℕ) : Prop :=
  1 ≤ m → ∃ t : ℕ,
    HaltsAt P1 (inputL A st (epsA n)) (fun _ => (0, 0)) t ∧
    realOps P1 (inputL A st (epsA n)) (fun _ => (0, 0)) t ≤ B1 ∧
    Approx A st (outputAt P1 (inputL A st (epsA n)) (fun _ => (0, 0)) t n)
      (outputMatAt P1 (inputL A st (epsA n)) (fun _ => (0, 0)) t n n n)

lemma fragB_spec {P1 : Program} (hP1 : Admissible P1) (A : Matrix (Fin m) (Fin n) ℝ)
    (st : St m n) {B1 : ℕ} (h1 : D1Run P1 A st B1) (h : Mem) (hp : Pre A st h) :
    FH (fragB P1) h (Mid A st) B1 := by
  have z : h.N 0 = 0 := hp.hn.i0
  have o : h.N 1 = 1 := hp.hn.i1
  refine FH.guard (fun hm => ?_) (fun hm => ?_)
  swap
  · rw [hp.hn.i0, hp.hn.i2] at hm
    refine ⟨⟨hp.hn, fun i => hp.hi _ (by omega), fun i => hp.hi _ (by omega), hp.r2, hp.r3,
      hp.h3, hp.h7, fun h' => absurd (Nat.pos_of_ne_zero h') hm⟩, by omega⟩
  rw [hp.hn.i0, hp.hn.i2] at hm
  obtain ⟨t, ht, hr, happ⟩ := h1 hm
  have bb := FH_reloc_halts (br := 1) (cr := 1000) (by decide) (by decide) hP1 ht hr h hp.r1
    (fun i => hp.hi _ (by omega)) z o
  refine (FH.seq (r2 := 0) bb (fun h' ⟨R1, F⟩ => ?_)).mono (fun _ h => h) (by omega)
  set S := (stateAt P1 (inputL A st (epsA n)) (fun _ => (0, 0)) t).R with hS
  have fN : ∀ x < 900, h'.N x = h.N x := fun x hx =>
    F.N x (by omega) (by omega) (fun i => by omega)
  have hn' : HN m n h'.N := hp.hn.congr (fun x hx => fN x (by omega))
  have bge := bg_eq m n
  have s := copy_spec 16 (n + n * n) (by decide) bOps (by decide)
    (fun k => 4 * (ell m n + 1 + k) + 1) (fun k => 4 * (bg m n + k) + 3) h' hn'.i0 hn'.i1 hn'.i16
    (fun k hk m1 hN hc => by
      have a6 : m1.N 6 = ell m n := by rw [hN 6 (by omega), hn'.i6]
      have a1 : m1.N 1 = 1 := by rw [hN 1 (by omega), hn'.i1]
      have ag : Agrees [(1, 1), (6, ell m n), (30, k)] m1.N :=
        (((Agrees.nil _).cons hc).cons a6).cons a1
      obtain ⟨hR, hv, hf⟩ := nev_spec bOps _ _ m1 rfl ag
      have v32 := hv 32 _ rfl
      have v33 := hv 33 _ rfl
      refine ⟨hR, by rw [v32]; omega, by rw [v33]; omega, fun x hx => hf x (fun o ho => ?_)⟩
      simp only [bOps, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h | h | h | h | h | h <;> subst h <;> simp only [dstN] <;> omega)
    (fun i _ j _ e => by omega) (fun k _ => by omega) (fun k _ i _ => by omega)
  refine FH_ofH ((H_hi (by rfl) s).mono (fun h'' ⟨⟨c1, c2, c3⟩, c4⟩ => ?_) le_rfl)
  have keep : ∀ a, a % 4 ≠ 1 → a ≠ 0 → (∀ k, a ≠ 4 * (bg m n + k) + 3) → h''.R a = h.R a :=
    fun a x y w => by rw [c2 a y (fun k _ => w k), F.R a x]
  have eG : ∀ k < n + n * n, h''.R (4 * (bg m n + k) + 3) = S (ell m n + 1 + k) := fun k hk => by
    rw [c1 k hk, R1]
  have len : (inputL A st (epsA n)).length = ell m n + 1 := by
    rw [length_inputL]; unfold ell; omega
  refine ⟨hn'.congr (fun x hx => c3 x (by omega)), fun i => ?_, fun i => ?_, fun i => ?_,
    fun i hi => ?_, ?_, ?_, fun _ => ?_⟩
  · rw [c4 _ (by omega), F.N _ (by omega) (by omega) (fun j => by omega), hp.hi _ (by omega)]
  · rw [c4 _ (by omega), F.N _ (by omega) (by omega) (fun j => by omega), hp.hi _ (by omega)]
  · rw [keep _ (by omega) (by omega) (fun k => by omega), hp.r2]
  · rw [keep _ (by omega) (by omega) (fun k => by omega), hp.r3 i hi]
  · rw [keep _ (by omega) (by omega) (fun k => by omega), hp.h3]
  · rw [keep _ (by omega) (by omega) (fun k => by omega), hp.h7]
  · have eg : (fun j : Fin n => h''.R (4 * (bg m n + j) + 3))
        = outputAt P1 (inputL A st (epsA n)) (fun _ => (0, 0)) t n := by
      funext j
      have hj := j.isLt
      rw [eG j (by omega)]
      unfold outputAt
      rw [len, hS]
    have eH : (Matrix.of fun j k : Fin n => h''.R (4 * (bH m n + j * n + k) + 3))
        = outputMatAt P1 (inputL A st (epsA n)) (fun _ => (0, 0)) t n n n := by
      funext j k
      have hjk := cell_lt'' j.isLt k.isLt
      have e : bH m n + j * n + k = bg m n + (n + (j * n + k)) := by
        unfold bH; omega
      show h''.R _ = _
      rw [e, eG _ (by omega)]
      unfold outputMatAt
      rw [len, hS]
      congr 1
      omega
    rw [eg, eH]
    exact happ

/-! ### Phase D: the projector and `Q` -/

/-- The state of the host after phase D. -/
structure GM (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (h : Mem) (v : Mem)
    (g : Fin n → ℝ) (Hm : Matrix (Fin n) (Fin n) ℝ) : Prop where
  hn : HN m n h.N
  z2 : ∀ i, h.N (3 * i + 1001) = 0
  r2 : ∀ i, h.R (4 * i + 2) = 0
  sim : Sim 3 1002 h v.R v.N
  idx : Idx m n v.N
  c10 : v.R 10 = 0
  c11 : v.R 11 = 1
  c17 : v.R 17 = 2
  app : Approx A st g Hm
  hP : ∀ j l : Fin n, v.R (bP m n + j * n + l) = Pmat A st g j l
  hQ : ∀ j l : Fin n, v.R (bQ m n + j * n + l) = Qm A st g Hm j l

lemma fragD_spec (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hn : 17 ≤ n) (h : Mem)
    (hm : Mid A st h) :
    FH (reloc 3 1002 (RAM.prog g1)) h (fun h' => ∃ v g Hm, GM A st h' v g Hm) (g1Cost m n) := by
  set v : Mem := ⟨fun i => h.R (4 * i + 3), fun i => h.N (3 * i + 1002)⟩ with hv
  have hL : 2 ≤ ell m n := by unfold ell; omega
  have inp : ∀ k, k < ell m n → v.R (100 + k) = (inputL A st (epsA n)).getD k 0 := by
    intro k hk
    show h.R (4 * (100 + k) + 3) = _
    rw [← hm.r3 k hk]
    congr 1
    omega
  have bx_e : bx m n = 102 + m * n := rfl
  have bV_e : bV m n = bx m n + n := rfl
  have bT_e : bT m n = bV m n + n := rfl
  have bc_e : bc m n = bT m n + m * n := rfl
  have br_e : br m n = bc m n + m := rfl
  have ell_e : ell m n = 2 + 2 * (m * n) + 2 * n + 2 * m := rfl
  have v101 : v.R 101 = n := by
    have := inp 1 (by omega)
    rw [in_n] at this
    exact this
  have hinp : Inp3 A st v.R := by
    refine ⟨fun i j => ?_, fun j => ?_, fun j => ?_, fun i j => ?_, fun i => ?_, fun i => ?_⟩
    · have hij := cell_lt'' i.isLt j.isLt
      rw [show 102 + (i : ℕ) * n + j = 100 + (2 + (i * n + j)) by omega, inp _ (by omega)]
      exact in_A A st _ i j
    · have := j.isLt
      rw [show bx m n + (j : ℕ) = 100 + (2 + m * n + j) by omega, inp _ (by omega)]
      exact in_x A st _ j
    · have := j.isLt
      rw [show bV m n + (j : ℕ) = 100 + (2 + m * n + n + j) by omega, inp _ (by omega)]
      exact in_V A st _ j
    · have hij := cell_lt'' i.isLt j.isLt
      rw [show bT m n + (i : ℕ) * n + j = 100 + (2 + m * n + n + n + (i * n + j)) by omega,
        inp _ (by omega)]
      exact in_T A st _ i j
    · have := i.isLt
      rw [show bc m n + (i : ℕ) = 100 + (2 + m * n + n + n + m * n + i) by omega,
        inp _ (by omega)]
      exact in_c A st _ i
    · have := i.isLt
      rw [show br m n + (i : ℕ) = 100 + (2 + m * n + n + n + m * n + m + i) by omega,
        inp _ (by omega)]
      exact in_r A st _ i
  have s := g1_spec (A := A) (st := st) hn v hm.h3 hm.h7 v101 hinp hm.hD
  have bb := FH_sub (br := 3) (cr := 1002) (by decide) (by decide) s h
    ⟨fun _ => rfl, fun _ => rfl⟩ hm.hn.i0 hm.hn.i1
  refine bb.mono (fun h' ⟨v', ⟨hI, c10, c11, c17, g, Hm, app, hP, hQ⟩, sim, F⟩ => ?_) le_rfl
  refine ⟨v', g, Hm, hm.hn.congr (fun x hx => F.N x (by omega) (by omega) (fun i => by omega)),
    fun i => ?_, fun i => ?_, sim, hI, c10, c11, c17, app, hP, hQ⟩
  · rw [F.N _ (by omega) (by omega) (fun j => by omega), hm.z2]
  · rw [F.R _ (by omega), hm.r2]

/-! ### Phase E: the input of `D.2` -/

def eOps : List Op :=
  [.nadd 31 15 30, .nadd 31 31 31, .nadd 31 31 31, .nconst 32 3, .nadd 32 31 32, .nadd 31 30 30,
    .nadd 31 31 31, .nconst 33 6, .nadd 33 31 33]

def phaseE : Stmt :=
  .seq (RAM.block [.rconst 0 0, .rconst 4 1])
    (.seq (forN 30 3 (.op (.radd 0 0 4)))
      (.seq (RAM.block [.nconst 31 2, .rstore 31 0]) (copyL 5 eOps)))

lemma getD_mat_oob {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (k : ℕ) (hk : a * b ≤ k) :
    (matToList M).getD k 0 = 0 :=
  List.getD_eq_default _ _ (by rw [length_matToList]; exact hk)

lemma phaseE_spec (Q : Matrix (Fin n) (Fin n) ℝ) (h : Mem) (hN : HN m n h.N)
    (hn : 1 ≤ n) (r2 : ∀ i, h.R (4 * i + 2) = 0)
    (hQ : ∀ j l : Fin n, h.R (4 * (bQ m n + j * n + l) + 3) = Q j l) :
    H phaseE h (fun h' => (∀ i, h'.R (4 * i + 2) = ([(n : ℝ)] ++ matToList Q).getD i 0) ∧
      (∀ i, h'.R (4 * i + 3) = h.R (4 * i + 3)) ∧ HN m n h'.N ∧
      ∀ x, 900 ≤ x → h'.N x = h.N x) n := by
  suffices s : H phaseE h (fun h' =>
      (∀ i, h'.R (4 * i + 2) = ([(n : ℝ)] ++ matToList Q).getD i 0) ∧
      (∀ i, h'.R (4 * i + 3) = h.R (4 * i + 3)) ∧ HN m n h'.N) n by
    exact (H_hi (by rfl) s).mono (fun _ ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩) le_rfl
  unfold phaseE
  have s1 : H (RAM.block [.rconst 0 0, .rconst 4 1]) h (fun m1 => m1.R 4 = 1 ∧ m1.R 0 = 0 ∧
      (∀ a, a ≠ 0 → a ≠ 4 → m1.R a = h.R a) ∧ m1.N = h.N) 0 := by
    refine (H.block (Q := fun m1 => m1.R 4 = 1 ∧ m1.R 0 = 0 ∧
      (∀ a, a ≠ 0 → a ≠ 4 → m1.R a = h.R a) ∧ m1.N = h.N) ?_).mono (fun _ h => h)
      (by simp [costs, Op.cost])
    simp only [effs, List.foldl, Op.eff]
    refine ⟨?_, ?_, fun a a0 a4 => ?_, trivial⟩
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp (disch := omega) only [Function.update_of_ne]
  refine (H.seq (r2 := n + (0 + 0)) s1 (fun m1 ⟨a4, a0, F1, N1⟩ => ?_)).mono (fun _ h => h)
    (by omega)
  have s2 := count_spec 0 3 n (by decide) (by decide) m1 (by rw [N1, hN.i0])
    (by rw [N1, hN.i1]) (by rw [N1, hN.i3]) a4 a0
  refine H.seq s2 (fun m2 ⟨b0, F2, N2⟩ => ?_)
  have hn2 : HN m n m2.N := hN.congr (fun x hx => by rw [N2 x (by omega), N1])
  have s3 : H (RAM.block [.nconst 31 2, .rstore 31 0]) m2 (fun m3 => m3.R 2 = n ∧
      (∀ a, a ≠ 2 → m3.R a = m2.R a) ∧ ∀ x < 30, m3.N x = m2.N x) 0 := by
    refine (H.block (Q := fun m3 => m3.R 2 = n ∧
      (∀ a, a ≠ 2 → m3.R a = m2.R a) ∧ ∀ x < 30, m3.N x = m2.N x) ?_).mono (fun _ h => h)
      (by simp [costs, Op.cost])
    simp only [effs, List.foldl, Op.eff]
    refine ⟨?_, fun a a2 => ?_, fun x hx => ?_⟩
    · simp [Function.update_apply, b0]
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    · simp (disch := omega) only [Function.update_of_ne]
  refine H.seq s3 (fun m3 ⟨c2, F3, N3⟩ => ?_)
  have hn3 : HN m n m3.N := hn2.congr (fun x hx => N3 x (by omega))
  have keep3 : ∀ a, a ≠ 0 → a ≠ 4 → a ≠ 2 → m3.R a = h.R a := fun a x y w => by
    rw [F3 a w, F2 a x, F1 a x y]
  have s4 := copy_spec 5 (n * n) (by decide) eOps (by decide)
    (fun k => 4 * (bQ m n + k) + 3) (fun k => 4 * (1 + k) + 2) m3 hn3.i0 hn3.i1 hn3.i5
    (fun k hk x hx hc => by
      have a15 : x.N 15 = bQ m n := by
        rw [hx 15 (by omega), hn3.i15]
        unfold bQ bH; rw [bg_eq]; omega
      have a3 : x.N 3 = n := by rw [hx 3 (by omega), hn3.i3]
      have ag : Agrees [(15, bQ m n), (30, k)] x.N := ((Agrees.nil _).cons hc).cons a15
      obtain ⟨hR, hv, hf⟩ := nev_spec eOps _ _ x rfl ag
      have v32 := hv 32 _ rfl
      have v33 := hv 33 _ rfl
      refine ⟨hR, by rw [v32]; omega, by rw [v33]; omega, fun y hy => hf y (fun o ho => ?_)⟩
      simp only [eOps, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [dstN] <;> omega)
    (fun i _ j _ e => by omega) (fun k _ => by omega) (fun k _ i _ => by omega)
  refine s4.mono (fun m4 ⟨d1, d2, N4⟩ => ?_) le_rfl
  refine ⟨fun i => ?_, fun i => ?_, hn3.congr (fun x hx => N4 x (by omega))⟩
  · rcases i with _ | k
    · rw [show 4 * 0 + 2 = 2 from rfl, d2 2 (by omega) (fun k _ => by omega), c2]
      simp
    · have e : ([(n : ℝ)] ++ matToList Q).getD (k + 1) 0 = (matToList Q).getD k 0 := by simp
      rw [e]
      rcases Nat.lt_or_ge k (n * n) with hk | hk
      · have eq1 : 4 * (k + 1) + 2 = 4 * (1 + k) + 2 := by omega
        rw [eq1, d1 k hk, keep3 _ (by omega) (by omega) (by omega)]
        have hdiv : k / n < n := Nat.div_lt_of_lt_mul hk
        have hmod : k % n < n := Nat.mod_lt _ (by omega)
        have ek : k = k / n * n + k % n := by
          rw [Nat.mul_comm]; exact (Nat.div_add_mod k n).symm
        have q := hQ ⟨k / n, hdiv⟩ ⟨k % n, hmod⟩
        have g := get_mat Q ⟨k / n, hdiv⟩ ⟨k % n, hmod⟩
        simp only [Fin.val_mk] at q g
        rw [← ek] at g
        rw [add_assoc, ← ek] at q
        rw [q, g]
      · rw [getD_mat_oob Q k hk, d2 _ (by omega) (fun j hj => by omega),
          keep3 _ (by omega) (by omega) (by omega), r2]
  · rw [d2 _ (by omega) (fun k _ => by omega), keep3 _ (by omega) (by omega) (by omega)]

/-! ### Phases G and I -/

def gOps : List Op :=
  [.nadd 31 5 30, .nadd 31 31 1, .nadd 31 31 31, .nadd 31 31 31, .nconst 32 2, .nadd 32 31 32,
    .nadd 31 15 5, .nadd 31 31 30, .nadd 31 31 31, .nadd 31 31 31, .nconst 33 3, .nadd 33 31 33]

def iOps : List Op :=
  [.nadd 31 15 5, .nadd 31 31 3, .nadd 31 31 30, .nadd 31 31 31, .nadd 31 31 31, .nconst 32 3,
    .nadd 32 31 32, .nadd 33 6 30]

lemma phaseG_spec (h : Mem) (hN : HN m n h.N) :
    H (copyL 3 gOps) h (fun h' =>
      (∀ l < n, h'.R (4 * (bz m n + l) + 3) = h.R (4 * (1 + n * n + l) + 2)) ∧
      (∀ i, (∀ l < n, i ≠ bz m n + l) → h'.R (4 * i + 3) = h.R (4 * i + 3)) ∧
      HN m n h'.N ∧ ∀ x, 900 ≤ x → h'.N x = h.N x) 0 := by
  have bze : bz m n = 101 + ell m n + (n + n * n) + n * n := by
    unfold bz bQ bH; rw [bg_eq]; omega
  have s := copy_spec 3 n (by decide) gOps (by decide)
    (fun k => 4 * (1 + n * n + k) + 2) (fun k => 4 * (bz m n + k) + 3) h hN.i0 hN.i1 hN.i3
    (fun k hk x hx hc => by
      have a15 : x.N 15 = 101 + ell m n + (n + n * n) := by rw [hx 15 (by omega), hN.i15]
      have a5 : x.N 5 = n * n := by rw [hx 5 (by omega), hN.i5]
      have a1 : x.N 1 = 1 := by rw [hx 1 (by omega), hN.i1]
      have ag : Agrees [(1, 1), (5, n * n), (15, 101 + ell m n + (n + n * n)), (30, k)] x.N :=
        ((((Agrees.nil _).cons hc).cons a15).cons a5).cons a1
      obtain ⟨hR, hv, hf⟩ := nev_spec gOps _ _ x rfl ag
      have v32 := hv 32 _ rfl
      have v33 := hv 33 _ rfl
      refine ⟨hR, by rw [v32]; omega, by rw [v33]; omega, fun y hy => hf y (fun o ho => ?_)⟩
      simp only [gOps, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
        simp only [dstN] <;> omega)
    (fun i _ j _ e => by omega) (fun k _ => by omega) (fun k _ i _ => by omega)
  refine (H_hi (by rfl) s).mono (fun h' ⟨⟨c1, c2, c3⟩, c4⟩ => ?_) le_rfl
  refine ⟨c1, fun i hi => ?_, hN.congr (fun x hx => c3 x (by omega)), c4⟩
  exact c2 _ (by omega) (fun k hk => by have := hi k hk; omega)

lemma phaseI_spec (h : Mem) (hN : HN m n h.N) :
    H (copyL 3 iOps) h (fun h' => ∀ l < n, h'.R (ell m n + l) = h.R (4 * (bh m n + l) + 3)) 0 := by
  have bhe : bh m n = 101 + ell m n + (n + n * n) + n * n + n := by
    unfold bh bz bQ bH; rw [bg_eq]; omega
  have hL : 2 ≤ ell m n := by unfold ell; omega
  have hLn : n ≤ ell m n := by unfold ell; omega
  have s := copy_spec 3 n (by decide) iOps (by decide)
    (fun k => 4 * (bh m n + k) + 3) (fun k => ell m n + k) h hN.i0 hN.i1 hN.i3
    (fun k hk x hx hc => by
      have a15 : x.N 15 = 101 + ell m n + (n + n * n) := by rw [hx 15 (by omega), hN.i15]
      have a5 : x.N 5 = n * n := by rw [hx 5 (by omega), hN.i5]
      have a3 : x.N 3 = n := by rw [hx 3 (by omega), hN.i3]
      have a6 : x.N 6 = ell m n := by rw [hx 6 (by omega), hN.i6]
      have ag : Agrees [(3, n), (5, n * n), (6, ell m n), (15, 101 + ell m n + (n + n * n)),
          (30, k)] x.N := (((((Agrees.nil _).cons hc).cons a15).cons a6).cons a5).cons a3
      obtain ⟨hR, hv, hf⟩ := nev_spec iOps _ _ x rfl ag
      have v32 := hv 32 _ rfl
      have v33 := hv 33 _ rfl
      refine ⟨hR, by rw [v32]; omega, by rw [v33], fun y hy => hf y (fun o ho => ?_)⟩
      simp only [iOps, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h | h | h | h | h | h | h <;> subst h <;> simp only [dstN] <;> omega)
    (fun i _ j _ e => by omega) (fun k _ => by omega) (fun k _ i _ => by omega)
  exact s.mono (fun h' ⟨c1, _, _⟩ => c1) le_rfl

/-! ### The whole program -/

/-- What `D.2` delivers. -/
def D2Run (P2 : Program) (n R2 : ℕ) : Prop :=
  ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.IsSymm →
    (∃ μ : ℝ, μ < 0 ∧ Module.End.HasEigenvalue (Matrix.toLin' Q) μ) →
    ∃ t : ℕ, HaltsAt P2 ([(n : ℝ)] ++ matToList Q) (fun _ => (0, 0)) t ∧
      realOps P2 ([(n : ℝ)] ++ matToList Q) (fun _ => (0, 0)) t ≤ R2 ∧
      outputAt P2 ([(n : ℝ)] ++ matToList Q) (fun _ => (0, 0)) t n ⬝ᵥ
        (Q *ᵥ outputAt P2 ([(n : ℝ)] ++ matToList Q) (fun _ => (0, 0)) t n) < 0

noncomputable def frag (P1 P2 : Program) : Frag :=
  (Frag.ofStmt prepS).seq ((fragB P1).seq ((reloc 3 1002 (RAM.prog g1)).seq
    ((Frag.ofStmt phaseE).seq ((reloc 2 1001 P2).seq ((Frag.ofStmt (copyL 3 gOps)).seq
      ((reloc 3 1002 (RAM.prog g2)).seq (Frag.ofStmt (copyL 3 iOps))))))))

def total (m n B1 R2 : ℕ) : ℕ :=
  (10 * (m + n) + 30 + (m + n + 4)) + (B1 + (g1Cost m n + (n + (R2 + (0 + (g2Cost n + 0))))))

lemma frag_spec {P1 P2 : Program} (hP1 : Admissible P1) (hP2 : Admissible P2)
    (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hcl : IsClean A st)
    (hcard : K < (st.V.card : ℝ)) (hL : L A st ≤ 2) (hn : 17 ≤ n) {B1 R2 : ℕ}
    (h1 : D1Run P1 A st B1) (h2 : D2Run P2 n R2) :
    FH (frag P1 P2) ⟨fun i => (stateLayout A st).getD i 0, fun _ => 0⟩
      (fun h' => GoodDir A st (fun j => h'.R (ell m n + j))) (total m n B1 R2) := by
  unfold frag total
  refine FH.seq (FH_ofH (prep_spec A st hn)) (fun a hp => ?_)
  refine FH.seq (fragB_spec hP1 A st h1 a hp) (fun b hb => ?_)
  refine FH.seq (fragD_spec A st hn b hb) (fun c hc => ?_)
  obtain ⟨v, g, Hm, G⟩ := hc
  obtain ⟨hsym, heig, hneg⟩ := good_dir A st g Hm hn hcl hcard hL G.app
  have hQc : ∀ j l : Fin n, c.R (4 * (bQ m n + j * n + l) + 3) = Qm A st g Hm j l :=
    fun j l => by rw [G.sim.R, G.hQ]
  refine FH.seq (FH_ofH (phaseE_spec (m := m) (Qm A st g Hm) c G.hn (by omega) G.r2 hQc))
    (fun d ⟨d2, d3, dn, dhi⟩ => ?_)
  obtain ⟨t2, ht2, hr2, hz⟩ := h2 _ hsym heig
  have dz : ∀ i, d.N (3 * i + 1001) = 0 := fun i => by rw [dhi _ (by omega), G.z2]
  have bb := FH_reloc_halts (br := 2) (cr := 1001) (by decide) (by decide) hP2 ht2 hr2 d d2 dz
    dn.i0 dn.i1
  refine FH.seq bb (fun e ⟨e2, F⟩ => ?_)
  have en : HN m n e.N :=
    dn.congr (fun x hx => F.N x (by omega) (by omega) (fun i => by omega))
  refine FH.seq (FH_ofH (phaseG_spec e en)) (fun f ⟨f1, f2, fn, fhi⟩ => ?_)
  set z := outputAt P2 ([(n : ℝ)] ++ matToList (Qm A st g Hm)) (fun _ => (0, 0)) t2 n with hzdef
  have h0 := (hneg z hz).1
  have vN : ∀ i, f.N (3 * i + 1002) = v.N i := fun i => by
    rw [fhi _ (by omega), F.N _ (by omega) (by omega) (fun j => by omega), dhi _ (by omega),
      G.sim.N]
  set w : Mem := ⟨fun i => f.R (4 * i + 3), v.N⟩ with hw
  have bs := bases m n
  have bzh : bh m n = bz m n + n := rfl
  have same : ∀ i, (∀ l < n, i ≠ bz m n + l) → w.R i = v.R i := fun i hi => by
    show f.R (4 * i + 3) = _
    rw [f2 i hi, F.R _ (by omega), d3, G.sim.R]
  have low : ∀ i, i < 100 → w.R i = v.R i := fun i hi =>
    same i (fun l _ => by omega)
  have wP : ∀ j l : Fin n, w.R (bP m n + j * n + l) = Pmat A st g j l := fun j l => by
    rw [same _ (fun x hx => by omega), G.hP]
  have wz : ∀ l : Fin n, w.R (bz m n + l) = z l := fun l => by
    have hl := l.isLt
    show f.R (4 * (bz m n + l) + 3) = _
    rw [f1 l hl, e2, hzdef]
    unfold outputAt
    have len : ([(n : ℝ)] ++ matToList (Qm A st g Hm)).length = 1 + n * n := by
      rw [List.length_append, length_matToList]; simp
    rw [len]
  have s := g2_spec (m := m) (n := n) w G.idx (by rw [low 10 (by omega), G.c10])
    (by rw [low 11 (by omega), G.c11]) (by rw [low 17 (by omega), G.c17]) (Pmat A st g) z wP wz h0
  have bb2 := FH_sub (br := 3) (cr := 1002) (by decide) (by decide) s f
    ⟨fun _ => rfl, vN⟩ fn.i0 fn.i1
  refine FH.seq bb2 (fun k ⟨w', ⟨hv, cst, hc0, heq, hlo, hhi, hcells⟩, sim, F2⟩ => ?_)
  have kn : HN m n k.N :=
    fn.congr (fun x hx => F2.N x (by omega) (by omega) (fun i => by omega))
  refine FH_ofH ((phaseI_spec k kn).mono (fun p hp => ?_) le_rfl)
  have good := (hneg z hz).2 hv cst hc0 heq hlo hhi
  have e : (fun j : Fin n => p.R (ell m n + j)) = hv := by
    funext j
    rw [hp j j.isLt, sim.R, hcells]
  rw [e]
  exact good

/-! ### Cost bounds -/

lemma g1Cost_le (m n : ℕ) : g1Cost m n ≤ 600 * (m + n + 2) ^ 3 := by
  obtain ⟨N, hN⟩ : ∃ N, N = m + n + 2 := ⟨_, rfl⟩
  have hm : m ≤ N := by omega
  have hn : n ≤ N := by omega
  have h1 : 1 ≤ N := by omega
  have hr : rows m n ≤ 3 * N := by unfold rows; omega
  have p1 : N ≤ N ^ 3 := Nat.le_self_pow (by decide) N
  have p2 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right h1 (by decide)
  have p0 : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ h1
  have a : rowsCost m n ≤ N * (6 * N) + (N * (30 * N) + (N * (30 * N) + (N + N))) := by
    unfold rowsCost
    have x1 : m * (n * 3 + (1 + n * 2)) ≤ N * (6 * N) := Nat.mul_le_mul hm (by omega)
    have x2 : m * (n * 9 + (8 + (3 + n * 9))) ≤ N * (30 * N) := Nat.mul_le_mul hm (by omega)
    omega
  have b : gsCost m n ≤ (3 * N) * ((3 * N) * (5 * N) + 2 * N) := by
    unfold gsCost
    exact Nat.mul_le_mul hr (Nat.add_le_add (Nat.mul_le_mul hr (by omega)) (by omega))
  have c : pqCost m n ≤ N * (N * (10 * N)) + (N + (N * (N * (6 * N)) + (N * (N * (4 * N)) + N))) := by
    unfold pqCost
    have x1 : n * (n * (rows m n * 3 + 1)) ≤ N * (N * (10 * N)) :=
      Nat.mul_le_mul hn (Nat.mul_le_mul hn (by omega))
    have x2 : n * (n * (n * 4 + 2)) ≤ N * (N * (6 * N)) :=
      Nat.mul_le_mul hn (Nat.mul_le_mul hn (by omega))
    have x3 : n * (n * (n * 2 + 1)) ≤ N * (N * (4 * N)) :=
      Nat.mul_le_mul hn (Nat.mul_le_mul hn (by omega))
    omega
  have a' : rowsCost m n ≤ 68 * N ^ 3 := by
    refine a.trans ?_
    have e : N * (6 * N) + (N * (30 * N) + (N * (30 * N) + (N + N)))
        = 66 * N ^ 2 + 2 * N := by ring
    omega
  have b' : gsCost m n ≤ 63 * N ^ 3 := by
    refine b.trans ?_
    have e : (3 * N) * ((3 * N) * (5 * N) + 2 * N) = 45 * N ^ 3 + 6 * N ^ 2 := by ring
    omega
  have c' : pqCost m n ≤ 22 * N ^ 3 := by
    refine c.trans ?_
    have e : N * (N * (10 * N)) + (N + (N * (N * (6 * N)) + (N * (N * (4 * N)) + N)))
        = 20 * N ^ 3 + 2 * N := by ring
    omega
  unfold g1Cost
  rw [← hN]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one]
  omega

lemma g2Cost_le (n N : ℕ) (hn : n ≤ N) (h2 : 2 ≤ N) : g2Cost n ≤ 40 * N ^ 3 := by
  have h1 : 1 ≤ N := by omega
  have p1 : N ≤ N ^ 3 := Nat.le_self_pow (by decide) N
  have p2 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right h1 (by decide)
  have p0 : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ h1
  have x1 : n * (n * 2) ≤ N * (N * 2) := Nat.mul_le_mul hn (Nat.mul_le_mul hn le_rfl)
  have x2 : n * (n * 1 + n * 2 + 1) ≤ N * (N * 4) := Nat.mul_le_mul hn (by omega)
  have a : g2Cost n ≤ N * (N * 2) + (N * 4 + (N * 1 + (0 + (N * 2 + (N * (N * 4) + 1))))) := by
    unfold g2Cost hCost
    omega
  have e : N * (N * 2) + (N * 4 + (N * 1 + (0 + (N * 2 + (N * (N * 4) + 1)))))
      = 6 * N ^ 2 + 7 * N + 1 := by ring
  omega

lemma total_le (m n c1 c2 : ℕ) :
    total m n (c1 * (140737488355328 * (m + n + 2) ^ 9)) (c2 * n ^ 3)
      ≤ (1000 + c1 * 140737488355328 + c2) * (m + n + 2) ^ 9 := by
  have a := g1Cost_le m n
  have b := g2Cost_le n (m + n + 2) (by omega) (by omega)
  unfold total
  obtain ⟨N, hN⟩ : ∃ N, N = m + n + 2 := ⟨_, rfl⟩
  rw [← hN] at a b ⊢
  have h1 : 1 ≤ N := by omega
  have p1 : N ≤ N ^ 9 := Nat.le_self_pow (by decide) N
  have p3 : N ^ 3 ≤ N ^ 9 := Nat.pow_le_pow_right h1 (by decide)
  have p0 : 1 ≤ N ^ 9 := Nat.one_le_pow _ _ h1
  have q : c2 * n ^ 3 ≤ c2 * N ^ 9 :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) 3).trans p3)
  have e : (1000 + c1 * 140737488355328 + c2) * N ^ 9
      = 1000 * N ^ 9 + c1 * (140737488355328 * N ^ 9) + c2 * N ^ 9 := by ring
  rw [e]
  omega

/-- The bound of `D.1` with `ε = epsA n`, as a natural number. -/
lemma d1_bound (m n : ℕ) (hm : 1 ≤ m) (hn : 17 ≤ n) (C1 : ℝ) (r : ℕ)
    (hr : (r : ℝ) ≤ C1 * ((m : ℝ) * (n : ℝ) ^ 2 +
      ((n : ℝ) ^ 3 + m) * Real.log (2 * m * n / epsA n))) :
    r ≤ ⌈|C1|⌉₊ * (140737488355328 * (m + n + 2) ^ 9) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (17 : ℝ) ≤ n := by exact_mod_cast hn
  set N : ℝ := (m : ℝ) + n + 2 with hN
  have mN : (m : ℝ) ≤ N := by linarith
  have nN : (n : ℝ) ≤ N := by linarith
  have N1 : (1 : ℝ) ≤ N := by linarith
  have N0 : (0 : ℝ) ≤ N := by linarith
  have earg : 2 * (m : ℝ) * n / epsA n = 35184372088832 * (m : ℝ) * (n : ℝ) ^ 5 := by
    rw [(eps_facts hn).2.2.2.2]
    field_simp
    ring
  have hx0 : (0 : ℝ) ≤ 35184372088832 * (m : ℝ) * (n : ℝ) ^ 5 := by positivity
  have hlog : Real.log (2 * m * n / epsA n) ≤ 35184372088832 * N ^ 6 := by
    rw [earg]
    refine (Real.log_le_self hx0).trans ?_
    have e : 35184372088832 * N ^ 6 = 35184372088832 * N * N ^ 5 := by ring
    rw [e]
    gcongr
  have hlog0 : 0 ≤ Real.log (2 * m * n / epsA n) := by
    rw [earg]
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ (by linarith)
    nlinarith
  have t1 : (m : ℝ) * (n : ℝ) ^ 2 ≤ N ^ 9 := by
    have : (m : ℝ) * (n : ℝ) ^ 2 ≤ N * N ^ 2 := by gcongr
    refine this.trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ N1 (by norm_num)
  have t2 : (n : ℝ) ^ 3 + m ≤ 2 * N ^ 3 := by
    have a : (n : ℝ) ^ 3 ≤ N ^ 3 := by gcongr
    have b : (m : ℝ) ≤ N ^ 3 := mN.trans (le_self_pow₀ N1 (by norm_num))
    linarith
  have t3 : ((n : ℝ) ^ 3 + m) * Real.log (2 * m * n / epsA n) ≤ 70368744177664 * N ^ 9 := by
    have := mul_le_mul t2 hlog hlog0 (by positivity)
    refine this.trans (le_of_eq ?_)
    ring
  set E := (m : ℝ) * (n : ℝ) ^ 2 + ((n : ℝ) ^ 3 + m) * Real.log (2 * m * n / epsA n) with hE
  have E0 : 0 ≤ E := by
    have : 0 ≤ ((n : ℝ) ^ 3 + m) * Real.log (2 * m * n / epsA n) :=
      mul_nonneg (by positivity) hlog0
    positivity
  have E1 : E ≤ 140737488355328 * N ^ 9 := by
    have : 0 ≤ N ^ 9 := by positivity
    linarith
  have fin : (r : ℝ) ≤ (⌈|C1|⌉₊ : ℝ) * (140737488355328 * N ^ 9) := by
    refine hr.trans (mul_le_mul ?_ E1 E0 (Nat.cast_nonneg _))
    exact (le_abs_self _).trans (Nat.le_ceil _)
  have cast : (((⌈|C1|⌉₊ * (140737488355328 * (m + n + 2) ^ 9)) : ℕ) : ℝ)
      = (⌈|C1|⌉₊ : ℝ) * (140737488355328 * N ^ 9) := by
    rw [hN]; push_cast; ring
  rw [← cast] at fin
  exact_mod_cast fin

end VecBalPoly.Dev.L21

namespace VecBalPoly

theorem chk_lemma_2_1 :
    ∃ P : MatMulTimeLP.Program, Admissible P ∧ ∃ C k : ℕ,
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n), IsClean A st →
        K < (st.V.card : ℝ) → L A st ≤ 2 →
        (∀ i σ, IsMedium A st i → u A st i σ ≤ 0) →
        ∀ ω : MatMulTimeLP.Tape, ∃ t : ℕ, MatMulTimeLP.HaltsAt P (stateLayout A st) ω t ∧
          realOps P (stateLayout A st) ω t ≤ C * (m + n + 2) ^ k ∧
          GoodDir A st (MatMulTimeLP.outputAt P (stateLayout A st) ω t n) := by
  obtain ⟨P1, hP1, C1, h1⟩ := lemma_D_1
  obtain ⟨P2, hP2, C2, h2⟩ := lemma_D_2
  refine ⟨(Dev.L21.frag P1 P2).prog, Dev.Reloc.Frag.prog_admissible _,
    1000 + ⌈|C1|⌉₊ * 140737488355328 + ⌈|C2|⌉₊, 9, ?_⟩
  intro m n A st hcl hcard hL hmed ω
  have hn : 17 ≤ n := by
    have h16 : (16 : ℝ) < st.V.card := by
      unfold K at hcard; exact hcard
    have h16' : 16 < st.V.card := by exact_mod_cast h16
    have := st.V.card_le_univ
    rw [Fintype.card_fin] at this
    omega
  have d1 : Dev.L21.D1Run P1 A st (⌈|C1|⌉₊ * (140737488355328 * (m + n + 2) ^ 9)) := by
    intro hm
    obtain ⟨e1, e2, _⟩ := Dev.L21.eps_facts hn
    obtain ⟨t, ht, hr, hsym, hg, hH⟩ :=
      h1 m n hm A st (epsA n) hcl hcard hL hmed e1 e2 (fun _ => (0, 0))
    exact ⟨t, ht, Dev.L21.d1_bound m n hm hn C1 _ hr, ⟨hsym, hg, hH⟩⟩
  have d2 : Dev.L21.D2Run P2 n (⌈|C2|⌉₊ * n ^ 3) := by
    intro Q hs he
    obtain ⟨t, ht, hr, hz⟩ := h2 n Q hs he (fun _ => (0, 0))
    refine ⟨t, ht, ?_, hz⟩
    have : (realOps P2 ([(n : ℝ)] ++ MatMulTimeLP.matToList Q) (fun _ => (0, 0)) t : ℝ)
        ≤ (⌈|C2|⌉₊ : ℝ) * (n : ℝ) ^ 3 :=
      hr.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Nat.le_ceil _))
        (by positivity))
    exact_mod_cast this
  have main := Dev.L21.frag_spec hP1 hP2 A st hcl hcard hL hn d1 d2
  obtain ⟨t, m', ht, hr, hR, hq⟩ := Dev.Reloc.FH.run_prog main ω
  refine ⟨t, ht, hr.trans (Dev.L21.total_le m n _ _), ?_⟩
  have len : (stateLayout A st).length = Dev.L21.ell m n :=
    (Dev.L21.getD_state A st 0).1
  have e : MatMulTimeLP.outputAt (Dev.L21.frag P1 P2).prog (stateLayout A st) ω t n
      = fun j : Fin n => m'.R (Dev.L21.ell m n + j) := by
    funext j
    unfold MatMulTimeLP.outputAt
    rw [len, hR]
  rw [e]
  exact hq

end VecBalPoly
end

theorem solution : type_of% @VecBalPoly.chk_lemma_2_1 := @VecBalPoly.chk_lemma_2_1
