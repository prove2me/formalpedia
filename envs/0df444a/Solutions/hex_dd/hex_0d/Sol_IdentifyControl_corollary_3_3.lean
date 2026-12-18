-- Prove2me | solution 1 for IdentifyControl.corollary_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:25:09.536693+00:00
-- url     : https://prove2.me/submissions/14467d37-561c-4acb-8224-08a39f6cd7bd

import Definitions.hex_8e.hex_d5.Def_IdentifyControl_RealRAM
import Mathlib
import Definitions.hex_d1.hex_7e.Def_IdentifyControl_AffineMatroid
import Theorems.hex_24.hex_e0.Thm_CombOpt_MatroidPolytope_greedy_maxWeight
import Definitions.hex_03.hex_f8.Def_IdentifyControl_RAMInputs
import Theorems.hex_bb.hex_f2.Thm_IdentifyControl_theorem_3_2

set_option autoImplicit false

-- ===== Solutions/ICRAM0.lean =====
section

set_option autoImplicit false

/-! # Structured programs for the real RAM, with a verified compiler -/

namespace ICRAM
open IdentifyControl

/-- data part of a machine state -/
structure Mem where
  R : ℕ → ℝ
  N : ℕ → ℕ

/-- straight-line instructions (no jump, no halt) -/
def Plain : Instr → Prop
  | .rblt .. => False
  | .nblt .. => False
  | .halt => False
  | _ => True

/-- effect of a straight-line instruction on the data -/
noncomputable def eff (O : Oracle) : Instr → Mem → Mem
  | .rconst i c, s => ⟨Function.update s.R i (c : ℝ), s.N⟩
  | .radd i j k, s => ⟨Function.update s.R i (s.R j + s.R k), s.N⟩
  | .rsub i j k, s => ⟨Function.update s.R i (s.R j - s.R k), s.N⟩
  | .rmul i j k, s => ⟨Function.update s.R i (s.R j * s.R k), s.N⟩
  | .rdiv i j k, s => ⟨Function.update s.R i (s.R j / s.R k), s.N⟩
  | .rload i j, s => ⟨Function.update s.R i (s.R (s.N j)), s.N⟩
  | .rstore i j, s => ⟨Function.update s.R (s.N i) (s.R j), s.N⟩
  | .nconst i m, s => ⟨s.R, Function.update s.N i m⟩
  | .nadd i j k, s => ⟨s.R, Function.update s.N i (s.N j + s.N k)⟩
  | .nsub i j k, s => ⟨s.R, Function.update s.N i (s.N j - s.N k)⟩
  | .nload i j, s => ⟨s.R, Function.update s.N i (s.N (s.N j))⟩
  | .nstore i j, s => ⟨s.R, Function.update s.N (s.N i) (s.N j)⟩
  | .oracle i j k, s =>
      ⟨Function.update s.R i (O (List.ofFn fun t : Fin (s.N k) => s.N (s.N j + t))), s.N⟩
  | _, s => s

lemma step_plain (P : Program) (O : Oracle) (pc : ℕ) (s : Mem) (x : Instr) (hx : P[pc]? = some x)
    (hp : Plain x) : step P O ⟨pc, s.R, s.N⟩ = ⟨pc + 1, (eff O x s).R, (eff O x s).N⟩ := by
  cases x <;> simp_all [step, eff, Plain]

lemma step_nblt (P : Program) (O : Oracle) (pc : ℕ) (s : Mem) (i j l : ℕ)
    (hx : P[pc]? = some (Instr.nblt i j l)) :
    step P O ⟨pc, s.R, s.N⟩ = if s.N i < s.N j then ⟨l, s.R, s.N⟩ else ⟨pc + 1, s.R, s.N⟩ := by
  simp [step, hx]

lemma step_rblt (P : Program) (O : Oracle) (pc : ℕ) (s : Mem) (i j l : ℕ)
    (hx : P[pc]? = some (Instr.rblt i j l)) :
    step P O ⟨pc, s.R, s.N⟩ = if s.R i < s.R j then ⟨l, s.R, s.N⟩ else ⟨pc + 1, s.R, s.N⟩ := by
  simp [step, hx]

/-- structured code; conditions compare two index cells (`N i < N j`) or two real cells -/
inductive Code
  | skip
  | ins (x : Instr)
  | seq (c d : Code)
  | iteN (i j : ℕ) (c d : Code)
  | iteR (i j : ℕ) (c d : Code)
  | whileN (i j : ℕ) (c : Code)

namespace Code

def size : Code → ℕ
  | skip => 0
  | ins _ => 1
  | seq c d => c.size + d.size
  | iteN _ _ c d => c.size + d.size + 2
  | iteR _ _ c d => c.size + d.size + 2
  | whileN _ _ c => c.size + 3

/-- compile at address `p`; unconditional jumps are `nblt a b`, valid while `N a < N b` -/
def compile (a b : ℕ) : ℕ → Code → List Instr
  | _, skip => []
  | _, ins x => [x]
  | p, seq c d => compile a b p c ++ compile a b (p + c.size) d
  | p, iteN i j c d => [Instr.nblt i j (p + 2 + d.size)] ++ compile a b (p + 1) d ++
      [Instr.nblt a b (p + 2 + d.size + c.size)] ++ compile a b (p + 2 + d.size) c
  | p, iteR i j c d => [Instr.rblt i j (p + 2 + d.size)] ++ compile a b (p + 1) d ++
      [Instr.nblt a b (p + 2 + d.size + c.size)] ++ compile a b (p + 2 + d.size) c
  | p, whileN i j c => [Instr.nblt i j (p + 2), Instr.nblt a b (p + 3 + c.size)] ++
      compile a b (p + 2) c ++ [Instr.nblt a b p]

lemma length_compile (a b : ℕ) : ∀ (c : Code) (p : ℕ), (compile a b p c).length = c.size
  | skip, _ => rfl
  | ins _, _ => rfl
  | seq c d, p => by simp [compile, size, length_compile a b c, length_compile a b d]
  | iteN _ _ c d, p => by simp [compile, size, length_compile a b c, length_compile a b d]; try omega
  | iteR _ _ c d, p => by simp [compile, size, length_compile a b c, length_compile a b d]; try omega
  | whileN _ _ c, p => by simp [compile, size, length_compile a b c]; try omega

end Code

open Code

/-- big-step semantics with exact step count -/
inductive Exec (O : Oracle) (a b : ℕ) : Code → Mem → Mem → ℕ → Prop
  | skip (s : Mem) : Exec O a b skip s s 0
  | ins (x : Instr) (s : Mem) : Plain x → Exec O a b (ins x) s (eff O x s) 1
  | seq (c d : Code) (s s1 s2 : Mem) (t1 t2 : ℕ) :
      Exec O a b c s s1 t1 → Exec O a b d s1 s2 t2 → Exec O a b (seq c d) s s2 (t1 + t2)
  | iteN_t (i j : ℕ) (c d : Code) (s s' : Mem) (t : ℕ) :
      s.N i < s.N j → Exec O a b c s s' t → Exec O a b (iteN i j c d) s s' (t + 1)
  | iteN_f (i j : ℕ) (c d : Code) (s s' : Mem) (t : ℕ) :
      ¬ s.N i < s.N j → Exec O a b d s s' t → s'.N a < s'.N b →
        Exec O a b (iteN i j c d) s s' (t + 2)
  | iteR_t (i j : ℕ) (c d : Code) (s s' : Mem) (t : ℕ) :
      s.R i < s.R j → Exec O a b c s s' t → Exec O a b (iteR i j c d) s s' (t + 1)
  | iteR_f (i j : ℕ) (c d : Code) (s s' : Mem) (t : ℕ) :
      ¬ s.R i < s.R j → Exec O a b d s s' t → s'.N a < s'.N b →
        Exec O a b (iteR i j c d) s s' (t + 2)
  | wh_x (i j : ℕ) (c : Code) (s : Mem) :
      ¬ s.N i < s.N j → s.N a < s.N b → Exec O a b (whileN i j c) s s 2
  | wh_s (i j : ℕ) (c : Code) (s s1 s2 : Mem) (t1 t2 : ℕ) :
      s.N i < s.N j → Exec O a b c s s1 t1 → s1.N a < s1.N b →
        Exec O a b (whileN i j c) s1 s2 t2 → Exec O a b (whileN i j c) s s2 (t1 + 2 + t2)

/-- the code `l` sits at address `p` of `P` -/
def CodeAt (P : Program) (p : ℕ) (l : List Instr) : Prop := ∀ k < l.length, P[p + k]? = l[k]?

lemma CodeAt.left {P : Program} {p : ℕ} {l l' : List Instr} (h : CodeAt P p (l ++ l')) :
    CodeAt P p l := by
  intro k hk
  have := h k (by simp; omega)
  rw [this, List.getElem?_append_left hk]

lemma CodeAt.right {P : Program} {p : ℕ} {l l' : List Instr} (h : CodeAt P p (l ++ l')) :
    CodeAt P (p + l.length) l' := by
  intro k hk
  have := h (l.length + k) (by simp; omega)
  rw [show p + l.length + k = p + (l.length + k) by omega, this,
    List.getElem?_append_right (by omega)]
  simp

lemma CodeAt.get {P : Program} {p : ℕ} {l : List Instr} (h : CodeAt P p l) (k : ℕ) (x : Instr)
    (hk : l[k]? = some x) : P[p + k]? = some x := by
  have hlt : k < l.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hk; simp at hk
  rw [h k hlt, hk]

/-- **compiler correctness** -/
theorem exec_compile (O : Oracle) (a b : ℕ) (c : Code) (s s' : Mem) (t : ℕ)
    (h : Exec O a b c s s' t) :
    ∀ (P : Program) (p : ℕ), CodeAt P p (compile a b p c) →
      (step P O)^[t] ⟨p, s.R, s.N⟩ = ⟨p + c.size, s'.R, s'.N⟩ := by
  induction h with
  | skip s => intro P p _; simp [size]
  | ins x s hx =>
    intro P p hP
    have := hP.get 0 x (by simp [compile])
    simp only [add_zero] at this
    simp [step_plain P O p s x this hx, size]
  | seq c d s s1 s2 t1 t2 _ _ ih1 ih2 =>
    intro P p hP
    simp only [compile] at hP
    rw [add_comm, Function.iterate_add_apply, ih1 P p hP.left]
    have := ih2 P (p + c.size) (by have := hP.right; rwa [length_compile] at this)
    rw [this, size]; congr 1; omega
  | iteN_t i j c d s s' t hc _ ih =>
    intro P p hP
    simp only [compile] at hP
    have h0 := hP.left.left.left 0 (by simp)
    simp only [add_zero, List.getElem?_cons_zero] at h0
    rw [Function.iterate_succ_apply, step_nblt P O p s i j _ h0, if_pos hc]
    have hc' := hP.right
    simp only [List.length_append, List.length_cons, List.length_nil, length_compile] at hc'
    rw [show p + (0 + 1 + d.size + 1) = p + 2 + d.size by omega] at hc'
    rw [ih P _ hc', size]; congr 1; omega
  | iteN_f i j c d s s' t hc _ ha ih =>
    intro P p hP
    simp only [compile] at hP
    have h0 := hP.left.left.left 0 (by simp)
    simp only [add_zero, List.getElem?_cons_zero] at h0
    have hd := hP.left.left.right
    simp only [List.length_cons, List.length_nil, zero_add] at hd
    have hj := hP.left.right 0 (by simp)
    simp only [List.length_append, List.length_cons, List.length_nil, length_compile,
      add_zero, List.getElem?_cons_zero] at hj
    rw [show t + 2 = (t + 1) + 1 by rfl, Function.iterate_succ_apply', Function.iterate_succ_apply,
      step_nblt P O p s i j _ h0, if_neg hc, ih P (p + 1) hd]
    rw [show p + 1 + d.size = p + (0 + 1 + d.size) by omega]
    rw [step_nblt P O _ s' a b _ hj, if_pos ha, size]; congr 1; omega
  | iteR_t i j c d s s' t hc _ ih =>
    intro P p hP
    simp only [compile] at hP
    have h0 := hP.left.left.left 0 (by simp)
    simp only [add_zero, List.getElem?_cons_zero] at h0
    rw [Function.iterate_succ_apply, step_rblt P O p s i j _ h0, if_pos hc]
    have hc' := hP.right
    simp only [List.length_append, List.length_cons, List.length_nil, length_compile] at hc'
    rw [show p + (0 + 1 + d.size + 1) = p + 2 + d.size by omega] at hc'
    rw [ih P _ hc', size]; congr 1; omega
  | iteR_f i j c d s s' t hc _ ha ih =>
    intro P p hP
    simp only [compile] at hP
    have h0 := hP.left.left.left 0 (by simp)
    simp only [add_zero, List.getElem?_cons_zero] at h0
    have hd := hP.left.left.right
    simp only [List.length_cons, List.length_nil, zero_add] at hd
    have hj := hP.left.right 0 (by simp)
    simp only [List.length_append, List.length_cons, List.length_nil, length_compile,
      add_zero, List.getElem?_cons_zero] at hj
    rw [show t + 2 = (t + 1) + 1 by rfl, Function.iterate_succ_apply', Function.iterate_succ_apply,
      step_rblt P O p s i j _ h0, if_neg hc, ih P (p + 1) hd]
    rw [show p + 1 + d.size = p + (0 + 1 + d.size) by omega]
    rw [step_nblt P O _ s' a b _ hj, if_pos ha, size]; congr 1; omega
  | wh_x i j c s hc ha =>
    intro P p hP
    simp only [compile] at hP
    have h0 := hP.left.left 0 (by simp)
    have h1 := hP.left.left 1 (by simp)
    simp only [add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1
    rw [show (2 : ℕ) = 1 + 1 by rfl, Function.iterate_succ_apply', Function.iterate_succ_apply,
      Function.iterate_zero_apply, step_nblt P O p s i j _ h0, if_neg hc,
      step_nblt P O _ s a b _ h1, if_pos ha, size]
    congr 1; omega
  | wh_s i j c s s1 s2 t1 t2 hc _ ha _ ih1 ih2 =>
    intro P p hP
    have hP' := hP
    simp only [compile] at hP
    have h0 := hP.left.left 0 (by simp)
    simp only [add_zero, List.getElem?_cons_zero] at h0
    have hb := hP.left.right
    simp only [List.length_cons, List.length_nil] at hb
    have hj := hP.right 0 (by simp)
    simp only [List.length_append, List.length_cons, List.length_nil, length_compile,
      add_zero, List.getElem?_cons_zero] at hj
    rw [show t1 + 2 + t2 = t2 + ((t1 + 1) + 1) by omega, Function.iterate_add_apply,
      Function.iterate_succ_apply', Function.iterate_succ_apply, step_nblt P O p s i j _ h0,
      if_pos hc, ih1 P (p + (0 + 1 + 1)) hb]
    rw [show p + (0 + 1 + 1) + c.size = p + (0 + 1 + 1 + c.size) by omega,
      step_nblt P O _ s1 a b _ hj, if_pos ha]
    exact ih2 P p hP'

/-- a state past the end of the program is fixed by `step` -/
lemma step_end (P : Program) (O : Oracle) (st : RAMState) (h : P.length ≤ st.pc) :
    step P O st = st := by
  simp [step, List.getElem?_eq_none h]

lemma iterate_end (P : Program) (O : Oracle) (st : RAMState) (h : P.length ≤ st.pc) (n : ℕ) :
    (step P O)^[n] st = st := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, step_end P O st h]

/-- **running a whole compiled program** -/
theorem run_program (O : Oracle) (a b : ℕ) (c : Code) (nIn : List ℕ) (rIn : List ℝ) (s' : Mem)
    (t T : ℕ) (h : Exec O a b c ⟨fun i => rIn.getD i 0, fun i => nIn.getD i 0⟩ s' t) (hT : t ≤ T) :
    HaltsWithin (compile a b 0 c) O nIn rIn T ∧
      (stateAt (compile a b 0 c) O nIn rIn T).N = s'.N := by
  have hrun := exec_compile O a b c _ s' t h (compile a b 0 c) 0 (by intro k hk; simp)
  have hst : stateAt (compile a b 0 c) O nIn rIn T = ⟨c.size, s'.R, s'.N⟩ := by
    unfold stateAt initState
    rw [show T = (T - t) + t by omega, Function.iterate_add_apply]
    simp only at hrun
    rw [show (⟨0, fun i => rIn.getD i 0, fun i => nIn.getD i 0⟩ : RAMState) =
      ⟨0, (⟨fun i => rIn.getD i 0, fun i => nIn.getD i 0⟩ : Mem).R,
        (⟨fun i => rIn.getD i 0, fun i => nIn.getD i 0⟩ : Mem).N⟩ from rfl, hrun, zero_add]
    exact iterate_end _ O _ (by simp [length_compile]) _
  refine ⟨?_, by rw [hst]⟩
  unfold HaltsWithin IsHalted
  left; rw [hst]; simp [length_compile]

end ICRAM

end

-- ===== Solutions/ICRAM1.lean =====
section

set_option autoImplicit false

namespace ICRAM
open IdentifyControl Code

/-- a straight-line block -/
def block : List Instr → Code
  | [] => skip
  | x :: l => seq (ins x) (block l)

/-- effect of a straight-line block -/
noncomputable def runB (O : Oracle) : List Instr → Mem → Mem
  | [], s => s
  | x :: l, s => runB O l (eff O x s)

lemma exec_block (O : Oracle) (a b : ℕ) : ∀ (l : List Instr), (∀ x ∈ l, Plain x) → ∀ s : Mem,
    Exec O a b (block l) s (runB O l s) l.length
  | [], _, s => Exec.skip s
  | x :: l, h, s => by
    have := Exec.seq (ins x) (block l) s (eff O x s) (runB O l (eff O x s)) 1 l.length
      (Exec.ins x s (h x (List.mem_cons_self ..)))
      (exec_block O a b l (fun y hy => h y (List.mem_cons_of_mem _ hy)) (eff O x s))
    simpa [block, runB, add_comm] using this

/-- sequence of codes -/
def seqs : List Code → Code
  | [] => skip
  | c :: l => seq c (seqs l)

lemma exec_seq' {O : Oracle} {a b : ℕ} {c d : Code} {s s1 s2 : Mem} {t1 t2 : ℕ}
    (h1 : Exec O a b c s s1 t1) (h2 : Exec O a b d s1 s2 t2) : Exec O a b (seq c d) s s2 (t1 + t2) :=
  Exec.seq c d s s1 s2 t1 t2 h1 h2

/-- **counting loop rule**: the loop counter `N i` runs from `o + k` up to `o + n` -/
theorem for_rule (O : Oracle) (a b i j : ℕ) (c : Code) (o n B : ℕ) (Inv : ℕ → Mem → Prop)
    (hab : ∀ k s, Inv k s → s.N a < s.N b)
    (hi : ∀ k s, Inv k s → s.N i = o + k) (hj : ∀ k s, Inv k s → s.N j = o + n)
    (hbody : ∀ k s, k < n → Inv k s → ∃ s1 t1, Exec O a b c s s1 t1 ∧ Inv (k + 1) s1 ∧ t1 ≤ B) :
    ∀ k s, k ≤ n → Inv k s → ∃ s' t, Exec O a b (whileN i j c) s s' t ∧ Inv n s' ∧
      t ≤ (n - k) * (B + 2) + 2 := by
  intro k
  induction h : n - k generalizing k with
  | zero =>
    intro s hk hI
    have hkn : k = n := by omega
    subst hkn
    refine ⟨s, 2, Exec.wh_x i j c s ?_ (hab k s hI), hI, by omega⟩
    rw [hi k s hI, hj k s hI]; omega
  | succ d ih =>
    intro s hk hI
    have hkn : k < n := by omega
    obtain ⟨s1, t1, he1, hI1, ht1⟩ := hbody k s hkn hI
    obtain ⟨s', t', he', hI', ht'⟩ := ih (k + 1) (by omega) s1 (by omega) hI1
    refine ⟨s', t1 + 2 + t', Exec.wh_s i j c s s1 s' t1 t' ?_ he1 (hab _ s1 hI1) he', hI', ?_⟩
    · rw [hi k s hI, hj k s hI]; omega
    · have : (d + 1) * (B + 2) = d * (B + 2) + (B + 2) := by ring
      rw [this]; omega

/-- **measure loop rule** -/
theorem while_rule (O : Oracle) (a b i j : ℕ) (c : Code) (B : ℕ) (Inv : Mem → Prop) (μ : Mem → ℕ)
    (hab : ∀ s, Inv s → s.N a < s.N b)
    (hbody : ∀ s, Inv s → s.N i < s.N j →
      ∃ s1 t1, Exec O a b c s s1 t1 ∧ Inv s1 ∧ μ s1 < μ s ∧ t1 ≤ B) :
    ∀ s, Inv s → ∃ s' t, Exec O a b (whileN i j c) s s' t ∧ Inv s' ∧ ¬ s'.N i < s'.N j ∧
      t ≤ μ s * (B + 2) + 2 := by
  intro s
  induction h : μ s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro hI
    by_cases hc : s.N i < s.N j
    · obtain ⟨s1, t1, he1, hI1, hμ, ht1⟩ := hbody s hI hc
      obtain ⟨s', t', he', hI', hn', ht'⟩ := ih (μ s1) (by omega) s1 rfl hI1
      refine ⟨s', t1 + 2 + t', Exec.wh_s i j c s s1 s' t1 t' hc he1 (hab s1 hI1) he', hI', hn', ?_⟩
      have : μ s1 * (B + 2) + (B + 2) ≤ n * (B + 2) := by
        have := Nat.mul_le_mul_right (B + 2) (show μ s1 + 1 ≤ n by omega)
        linarith
      omega
    · exact ⟨s, 2, Exec.wh_x i j c s hc (hab s hI), hI, hc, by omega⟩


end ICRAM

end

-- ===== Solutions/IC61Prog.lean =====
section

set_option autoImplicit false

/-! # The greedy program for Theorem 6.1

Index registers (cells): 2 `Z0`(=0), 3 `Z1`(=1), 4 `m`, 5 `L`, 6 `XB` (bit region), 7 `FB`
(first-occurrence flags), 8 `CB` (chosen flags), 9 `CVB` (uncovered-pair flags), 10 `RB`
(weights), 11 `I`, 12 `J`, 13 `E`, 14 `PI`, 15 `PJ`, 16 `Q`, 17–19 temporaries, 20 `V1`,
21 `V2`, 22 `FL`, 23 `DF`, 24 `GO`, 25 `HB`, 26 `BEST`, 27 `KK`, 28 `PK`.
Real registers: 0 (=0), 1 (=1), 2 `CNT`, 3 `CBEST`, 4 `WBEST`, 5 `WE`, 6, 7 temporaries. -/

namespace IC61P
open IdentifyControl ICRAM Code

abbrev nc (i v : ℕ) : Code := ins (.nconst i v)
abbrev na (i j k : ℕ) : Code := ins (.nadd i j k)
abbrev nsb (i j k : ℕ) : Code := ins (.nsub i j k)
abbrev nl (i j : ℕ) : Code := ins (.nload i j)
abbrev nst (i j : ℕ) : Code := ins (.nstore i j)

/-- fold the bits of cells `cs` into cell 1 -/
def foldI (cs : List ℕ) : List Instr := cs.flatMap (fun c => [.nadd 1 1 1, .nadd 1 1 c])

/-- the register cells -/
def regs : List ℕ := List.range' 2 27

/-- prologue, part 1: fold, constants, decode `L` -/
def pro1 : Code := seqs [
  block (foldI regs),
  block [.nconst 2 0, .nconst 3 1, .nadd 4 0 2, .nconst 5 0, .nconst 17 134217728,
    .nconst 18 134217727],
  whileN 18 1 (block [.nsub 1 1 17, .nadd 5 5 3])]

/-- prologue, part 2: `L * m`, bases -/
def pro2 : Code := seqs [
  block [.nconst 19 0, .nconst 11 0],
  whileN 11 5 (block [.nadd 19 19 4, .nadd 11 11 3]),
  block [.nconst 17 29, .nadd 6 19 17, .nadd 6 6 4, .nadd 6 6 5, .nadd 7 6 19, .nadd 8 7 5,
    .nadd 9 8 4, .nconst 17 8, .nadd 10 4 17]]

/-- prologue, part 3: copy the bits stored at cells `≥ 29` -/
def pro3 : Code := seqs [
  block [.nconst 17 2, .nadd 18 19 17, .nconst 11 29, .nconst 17 27, .nadd 12 6 17],
  whileN 11 18 (block [.nload 20 11, .nstore 12 20, .nadd 11 11 3, .nadd 12 12 3])]

/-- extraction of the bit of cell `c` (weight `2 ^ n`) -/
def ext1 (c n : ℕ) : Code := seqs [
  block [.nconst 17 (2 ^ n), .nconst 18 (2 ^ n - 1), .nconst 19 (c - 2), .nadd 19 19 6],
  iteN 18 1 (block [.nsub 1 1 17, .nstore 19 3]) (block [.nstore 19 2])]

/-- extraction of the folded bits, cell `c` has weight `2 ^ (28 - c)` -/
def pro4 : Code := seqs (regs.map (fun c => ext1 c (28 - c)))

/-- prologue, part 5: move the weights to `RB`, real constants -/
def pro5 : Code := seqs [
  block [.rstore 10 0, .nconst 11 1],
  whileN 11 4 (block [.rload 0 11, .nadd 17 10 11, .rstore 17 0, .nadd 11 11 3]),
  block [.rconst 0 0, .rconst 1 1]]

/-- the rows `PI` and `PK` differ at coordinate `E` → `DF := 1` -/
def cmpE : Code := seqs [
  block [.nadd 17 14 13, .nload 20 17, .nadd 17 28 13, .nload 21 17],
  iteN 20 21 (nc 23 1) (iteN 21 20 (nc 23 1) skip),
  na 13 13 3]

/-- first-occurrence flags -/
def firstP : Code := seqs [
  block [.nconst 11 0, .nadd 14 6 2],
  whileN 11 5 (seqs [
    block [.nconst 22 1, .nconst 27 0, .nadd 28 6 2],
    whileN 27 11 (seqs [
      block [.nconst 23 0, .nconst 13 0],
      whileN 13 4 cmpE,
      iteN 23 3 (nc 22 0) skip,
      block [.nadd 27 27 3, .nadd 28 28 4]]),
    block [.nadd 17 7 11, .nstore 17 22, .nadd 11 11 3, .nadd 14 14 4]])]

/-- initial uncovered pairs: `i < j`, both first occurrences -/
def uncP : Code := seqs [
  block [.nconst 11 0, .nadd 16 9 2],
  whileN 11 5 (seqs [
    block [.nconst 12 0, .nadd 17 7 11, .nload 20 17],
    whileN 12 5 (seqs [
      block [.nadd 17 7 12, .nload 21 17],
      iteN 11 12 (iteN 2 20 (iteN 2 21 (nst 16 3) (nst 16 2)) (nst 16 2)) (nst 16 2),
      block [.nadd 12 12 3, .nadd 16 16 3]]),
    na 11 11 3]),
  block [.nconst 13 0],
  whileN 13 4 (block [.nadd 17 8 13, .nstore 17 2, .nadd 13 13 3])]

/-- a pass over all pairs; `act` runs when the pair is uncovered and rows `I`, `J` differ at
column `N[col]` -/
def pairPass (col : ℕ) (act : Code) : Code := seqs [
  block [.nconst 11 0, .nadd 14 6 2, .nadd 16 9 2],
  whileN 11 5 (seqs [
    block [.nconst 12 0, .nadd 15 6 2],
    whileN 12 5 (seqs [
      nl 20 16,
      iteN 2 20 (seqs [
        block [.nadd 17 14 col, .nload 20 17, .nadd 17 15 col, .nload 21 17],
        iteN 20 21 act (iteN 21 20 act skip)]) skip,
      block [.nadd 12 12 3, .nadd 15 15 4, .nadd 16 16 3]]),
    block [.nadd 11 11 3, .nadd 14 14 4]])]

/-- record `E` as the best element so far -/
def takeBest : Code := block [.nadd 26 13 2, .radd 3 2 0, .radd 4 5 0]

/-- one scan over the elements -/
def scan : Code := seqs [
  block [.nconst 25 0, .nconst 13 0],
  whileN 13 4 (seqs [
    ins (.rconst 2 0),
    pairPass 13 (ins (.radd 2 2 1)),
    iteR 0 2 (seqs [
      block [.nadd 17 10 13, .rload 5 17],
      iteN 25 3 (seqs [takeBest, nc 25 1])
        (seqs [block [.rmul 6 5 3, .rmul 7 4 2], iteR 6 7 takeBest skip])]) skip,
    na 13 13 3])]

/-- the greedy loop -/
def greedy : Code := seqs [
  nc 24 0,
  whileN 24 3 (seqs [
    scan,
    iteN 25 3 (nc 24 1) (seqs [block [.nadd 17 8 26, .nstore 17 3], pairPass 26 (nst 16 2)])])]

/-- the epilogue: write the chosen flags to cells `0, …, m - 1` -/
def epi : Code := seqs [
  nc 13 29,
  whileN 13 4 (block [.nadd 17 8 13, .nload 20 17, .nstore 13 20, .nadd 13 13 3]),
  block [.nadd 17 8 3, .nadd 18 17 17, .nload 20 8, .nstore 18 20, .nadd 1 8 3],
  block ((List.range' 2 27).reverse.flatMap (fun c => [.nconst c (c - 1), .nadd c c 1, .nload c c])),
  block [.nadd 0 1 1, .nload 0 0, .nload 1 1]]

def prog : Code := seqs [pro1, pro2, pro3, pro4, pro5, firstP, uncP, greedy, epi]

/-- the program -/
def P : Program := compile 2 3 0 prog

end IC61P

end

-- ===== Solutions/IC33E.lean =====
section

set_option autoImplicit false

/-! # Sequencing helpers and the output epilogue (copied from the Corollary 5.4 development) -/

namespace IC33P
open IdentifyControl ICRAM Code IC61P

lemma runB_append (O : Oracle) (l l' : List Instr) (s : Mem) :
    runB O (l ++ l') s = runB O l' (runB O l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => simp [runB, ih]

lemma exec_seqs2 {O : Oracle} {a b : ℕ} {c1 c2 : Code} {s s1 s2 : Mem} {t1 t2 : ℕ}
    (h1 : Exec O a b c1 s s1 t1) (h2 : Exec O a b c2 s1 s2 t2) :
    Exec O a b (seqs [c1, c2]) s s2 (t1 + (t2 + 0)) :=
  exec_seq' h1 (exec_seq' h2 (Exec.skip _))

lemma exec_seqs3 {O : Oracle} {a b : ℕ} {c1 c2 c3 : Code} {s s1 s2 s3 : Mem} {t1 t2 t3 : ℕ}
    (h1 : Exec O a b c1 s s1 t1) (h2 : Exec O a b c2 s1 s2 t2) (h3 : Exec O a b c3 s2 s3 t3) :
    Exec O a b (seqs [c1, c2, c3]) s s3 (t1 + (t2 + (t3 + 0))) :=
  exec_seq' h1 (exec_seq' h2 (exec_seq' h3 (Exec.skip _)))

lemma exec_seqs5 {O : Oracle} {a b : ℕ} {c1 c2 c3 c4 c5 : Code} {s s1 s2 s3 s4 s5 : Mem}
    {t1 t2 t3 t4 t5 : ℕ} (h1 : Exec O a b c1 s s1 t1) (h2 : Exec O a b c2 s1 s2 t2)
    (h3 : Exec O a b c3 s2 s3 t3) (h4 : Exec O a b c4 s3 s4 t4) (h5 : Exec O a b c5 s4 s5 t5) :
    Exec O a b (seqs [c1, c2, c3, c4, c5]) s s5 (t1 + (t2 + (t3 + (t4 + (t5 + 0))))) :=
  exec_seq' h1 (exec_seq' h2 (exec_seq' h3 (exec_seq' h4 (exec_seq' h5 (Exec.skip _)))))

lemma rev1 (O : Oracle) (B c : ℕ) (hc : 2 ≤ c) (hB : c < B) (s : Mem) (h1 : s.N 1 = B + 1) :
    (runB O [.nconst c (c - 1), .nadd c c 1, .nload c c] s).N c = s.N (B + c) ∧
    ∀ x, x ≠ c → (runB O [.nconst c (c - 1), .nadd c c 1, .nload c c] s).N x = s.N x := by
  have c1 : (1 : ℕ) ≠ c := by omega
  have e1 : c - 1 + (B + 1) = B + c := by omega
  have e2 : B + c ≠ c := by omega
  constructor
  have e3 : B ≠ 0 := by omega
  · simp [runB, eff, Function.update_apply, c1, h1, e1, e3]
  · intro x hx; simp [runB, eff, Function.update_apply, hx]

lemma rev_spec (O : Oracle) (B : ℕ) (hB : 29 ≤ B) : ∀ n ≤ 27, ∀ s : Mem, s.N 1 = B + 1 →
    (∀ c, 2 ≤ c → c < 2 + n → (runB O ((List.range' 2 n).reverse.flatMap
      (fun c => [.nconst c (c - 1), .nadd c c 1, .nload c c])) s).N c = s.N (B + c)) ∧
    (∀ x, (x < 2 ∨ 2 + n ≤ x) → (runB O ((List.range' 2 n).reverse.flatMap
      (fun c => [.nconst c (c - 1), .nadd c c 1, .nload c c])) s).N x = s.N x) := by
  intro n
  induction n with
  | zero => intro _ s _; exact ⟨fun c a b => by omega, fun x _ => by simp [runB]⟩
  | succ n ih =>
    intro hn s h1
    rw [List.range'_concat, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons, runB_append]
    obtain ⟨a1, a2⟩ := rev1 O B (2 + 1 * n) (by omega) (by omega) s h1
    set s1 := runB O [.nconst (2 + 1 * n) (2 + 1 * n - 1), .nadd (2 + 1 * n) (2 + 1 * n) 1,
      .nload (2 + 1 * n) (2 + 1 * n)] s with hs1
    obtain ⟨b1, b2⟩ := ih (by omega) s1 (by rw [a2 1 (by omega), h1])
    refine ⟨fun c hc hc' => ?_, fun x hx => ?_⟩
    · rcases Nat.lt_or_ge c (2 + n) with h | h
      · rw [b1 c hc h, a2 _ (by omega)]
      · have : c = 2 + 1 * n := by omega
        rw [b2 c (Or.inr (by omega)), this, a1]
    · rw [b2 x (by omega), a2 x (by omega)]

lemma epiLoop_g (O : Oracle) (m C : ℕ) (s : Mem) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h4 : s.N 4 = m)
    (h8 : s.N 8 = C) (hCB : C ≥ 29 + m) (h13 : s.N 13 = 29) :
    ∃ s' t, Exec O 2 3 (whileN 13 4 (block [.nadd 17 8 13, .nload 20 17, .nstore 13 20, .nadd 13 13 3]))
      s s' t ∧ (∀ e, 29 ≤ e → e < m → s'.N e = s.N (C + e)) ∧
      (∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → (x < 29 ∨ m ≤ x) → s'.N x = s.N x) ∧ t ≤ m * 6 + 2 := by
  have hz : s.N 2 < s.N 3 := by rw [h2, h3]; omega
  by_cases hm : m ≤ 29
  · exact ⟨s, 2, Exec.wh_x _ _ _ _ (by rw [h13, h4]; omega) hz, fun e a b => by omega,
      fun _ _ _ _ _ => rfl, by omega⟩
  let Inv : ℕ → Mem → Prop := fun k s' => s'.N 13 = 29 + k ∧
    (∀ e, 29 ≤ e → e < 29 + k → s'.N e = s.N (C + e)) ∧
    (∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → (x < 29 ∨ 29 + k ≤ x) → s'.N x = s.N x)
  have hI0 : Inv 0 s := ⟨h13, fun e a b => by omega, fun _ _ _ _ _ => rfl⟩
  obtain ⟨s', t, ex, ⟨_, hv, hfr⟩, ht⟩ := for_rule O 2 3 13 4 _ 29 (m - 29) 4 Inv
    (fun k s' h => by
      rw [h.2.2 2 (by omega) (by omega) (by omega) (Or.inl (by omega)),
        h.2.2 3 (by omega) (by omega) (by omega) (Or.inl (by omega))]; exact hz)
    (fun k s' h => h.1)
    (fun k s' h => by rw [h.2.2 4 (by omega) (by omega) (by omega) (Or.inl (by omega)), h4]; omega)
    (fun k s' hk ⟨a, b, c⟩ => by
      have ex := exec_block O 2 3 [.nadd 17 8 13, .nload 20 17, .nstore 13 20, .nadd 13 13 3]
        (by simp [Plain]) s'
      have g8 : s'.N 8 = C := by rw [c 8 (by omega) (by omega) (by omega) (Or.inl (by omega)), h8]
      have g3 : s'.N 3 = 1 := by rw [c 3 (by omega) (by omega) (by omega) (Or.inl (by omega)), h3]
      have gv : s'.N (C + (29 + k)) = s.N (C + (29 + k)) :=
        c _ (by omega) (by omega) (by omega) (Or.inr (by omega))
      have q1 : 29 + k ≠ 13 := by omega
      have q2 : 29 + k ≠ 17 := by omega
      have q3 : 29 + k ≠ 20 := by omega
      have q4 : (3 : ℕ) ≠ 29 + k := by omega
      have q5 : C + (29 + k) ≠ 17 := by omega
      have q6 : (13 : ℕ) ≠ 29 + k := by omega
      have hN : ∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → x ≠ 29 + k →
          (runB O [.nadd 17 8 13, .nload 20 17, .nstore 13 20, .nadd 13 13 3] s').N x = s'.N x := by
        intro x d1 d2 d3 d4; simp [runB, eff, Function.update_apply, d1, d2, d3, a, d4]
      refine ⟨_, _, ex, ⟨?_, fun e d1 d2 => ?_, fun x d1 d2 d3 d4 => ?_⟩, by simp⟩
      · simp [runB, eff, Function.update_apply, a, q4, q6, g3]; omega
      · rcases Nat.lt_or_ge e (29 + k) with h | h
        · rw [hN e (by omega) (by omega) (by omega) (by omega), b e d1 h]
        · have : e = 29 + k := by omega
          subst this
          simp [runB, eff, Function.update_apply, a, q1, q2, q3, q5, g8]
          rw [← gv]
      · rw [hN x d1 d2 d3 (by omega), c x d1 d2 d3 (by omega)]) 0 s (by omega) hI0
  refine ⟨s', t, ex, fun e d1 d2 => hv e d1 (by omega), fun x d1 d2 d3 d4 => hfr x d1 d2 d3 (by omega), ?_⟩
  have : (m - 29 - 0) * (4 + 2) + 2 ≤ m * 6 + 2 := by omega
  omega


theorem epi_g (O : Oracle) (m C : ℕ) (s : Mem) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h4 : s.N 4 = m)
    (h8 : s.N 8 = C) (hCB : C ≥ 29 + m) :
    ∃ s' t, Exec O 2 3 epi s s' t ∧ (∀ e < m, s'.N e = s.N (C + e)) ∧ t ≤ m * 6 + 92 := by
  have e0 := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 13 29) s trivial
  set s0 := eff O (.nconst 13 29) s with hs0
  have hN0 : ∀ x, x ≠ 13 → s0.N x = s.N x := fun x hx => by simp [hs0, eff, Function.update_apply, hx]
  obtain ⟨s1, t1, e1, hv1, hfr1, ht1⟩ := epiLoop_g O m C s0 (by rw [hN0 2 (by omega), h2])
    (by rw [hN0 3 (by omega), h3]) (by rw [hN0 4 (by omega), h4]) (by rw [hN0 8 (by omega), h8]) hCB
    (by simp [hs0, eff])
  have g : ∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → (x < 29 ∨ m ≤ x) → s1.N x = s.N x := fun x a b c d => by
    rw [hfr1 x a b c d, hN0 x a]
  have g8 : s1.N 8 = C := by rw [g 8 (by omega) (by omega) (by omega) (Or.inl (by omega)), h8]
  have g3 : s1.N 3 = 1 := by rw [g 3 (by omega) (by omega) (by omega) (Or.inl (by omega)), h3]
  have e2 := exec_block O 2 3 [.nadd 17 8 3, .nadd 18 17 17, .nload 20 8, .nstore 18 20, .nadd 1 8 3]
    (by simp [Plain]) s1
  set s2 := runB O [.nadd 17 8 3, .nadd 18 17 17, .nload 20 8, .nstore 18 20, .nadd 1 8 3] s1 with hs2
  have q1 : C + 1 + (C + 1) ≠ 1 := by omega
  have q2 : C + 1 + (C + 1) ≠ 17 := by omega
  have q3 : C + 1 + (C + 1) ≠ 18 := by omega
  have q4 : C + 1 + (C + 1) ≠ 20 := by omega
  have q5 : C ≠ 17 := by omega
  have q6 : (8 : ℕ) ≠ C + 1 + (C + 1) := by omega
  have q7 : (3 : ℕ) ≠ C + 1 + (C + 1) := by omega
  have a1 : s2.N 1 = C + 1 := by simp [hs2, runB, eff, Function.update_apply, q1.symm, q6, q7, g8, g3]
  have q8 : C ≠ 18 := by omega
  have a2 : s2.N (C + 1 + (C + 1)) = s1.N C := by
    simp [hs2, runB, eff, Function.update_apply, q1, q2, q3, q4, q5, q8, g8, g3]
  have a3 : ∀ x, x ≠ 1 → x ≠ 17 → x ≠ 18 → x ≠ 20 → x ≠ C + 1 + (C + 1) → s2.N x = s1.N x := by
    intro x d1 d2 d3 d4 d5
    simp [hs2, runB, eff, Function.update_apply, d1, d2, d3, d4, g8, g3]; intro h; exact absurd h d5
  have e3 := exec_block O 2 3 ((List.range' 2 27).reverse.flatMap
    (fun c => [.nconst c (c - 1), .nadd c c 1, .nload c c]))
    (by simp [Plain]; intro x c _ _ h; rcases h with rfl | rfl | rfl <;> trivial) s2
  obtain ⟨b1, b2⟩ := rev_spec O C (by omega) 27 (le_refl _) s2 a1
  set s3 := runB O ((List.range' 2 27).reverse.flatMap
    (fun c => [.nconst c (c - 1), .nadd c c 1, .nload c c])) s2 with hs3
  have e4 := exec_block O 2 3 [.nadd 0 1 1, .nload 0 0, .nload 1 1] (by simp [Plain]) s3
  set s4 := runB O [.nadd 0 1 1, .nload 0 0, .nload 1 1] s3 with hs4
  have c1 : s3.N 1 = C + 1 := by rw [b2 1 (Or.inl (by omega)), a1]
  have r1 : C + 1 ≠ 0 := by omega
  have r2 : C + 1 + (C + 1) ≠ 0 := by omega
  have f0 : s4.N 0 = s3.N (C + 1 + (C + 1)) := by simp [hs4, runB, eff, Function.update_apply, c1]
  have f1 : s4.N 1 = s3.N (C + 1) := by simp [hs4, runB, eff, Function.update_apply, c1, r1]
  have f2 : ∀ x, 2 ≤ x → s4.N x = s3.N x := by
    intro x hx; simp [hs4, runB, eff, Function.update_apply, show x ≠ 0 by omega, show x ≠ 1 by omega]
  have hlen : ((List.range' 2 27).reverse.flatMap
      (fun c => [Instr.nconst c (c - 1), .nadd c c 1, .nload c c])).length = 81 := by rfl
  refine ⟨s4, _, exec_seqs5 e0 e1 e2 e3 e4, fun e he => ?_, ?_⟩
  · rcases Nat.lt_or_ge e 2 with h | h
    · rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
      · rw [f0, b2 _ (Or.inr (by omega)), a2, g C (by omega) (by omega) (by omega) (Or.inr (by omega))]
        simp
      · rw [f1, b2 _ (Or.inr (by omega)), a3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          g _ (by omega) (by omega) (by omega) (Or.inr (by omega))]
    · rcases Nat.lt_or_ge e 29 with h' | h'
      · rw [f2 e h, b1 e h (by omega), a3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          g _ (by omega) (by omega) (by omega) (Or.inr (by omega))]
      · rw [f2 e h, b2 e (Or.inr (by omega)), a3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hv1 e h' he, hN0 _ (by omega)]
  · rw [hlen]; simp; omega

end IC33P

end

-- ===== Solutions/IC33P.lean =====
section

set_option autoImplicit false

/-! # The program for Corollary 3.3

Index cells: 0 `m`, 1 `k` (input), 2 `Z0`, 3 `Z1`, 4 `m`, 5 `k`, 6 `B` (copy of the real input),
7 `UB` (orthogonal vectors), 8 `OB = 40 + 2m` (output flags), 9 `RR` (residual), 10 `cnt`,
11 `UB + cnt·m`, 12 `X0 = B + m`, 13 `Xi`, 14 loop counter, 16 `j`, 17 `UB + j·m`, 18 `t`,
19, 20 addresses, 21, 22 vector operands, 23 nonzero flag, 24 `JB = 40`, 25 `PB = 40 + m`,
26 round, 27 best, 28 found, 29 scan index, 30, 31 temporaries, 32 `T = m + (k+1)m`, 33 `k + 1`.
Real cells: 0 (=0), 1 (=1), 2 dot accumulator, 3, 4, 5 (coefficient), 6, 7 temporaries,
8 best weight, 9 candidate weight; weights at `R[B + e]`, `xᵢ` at `R[B + m + i·m]`. -/

namespace IC33P
open IdentifyControl ICRAM Code IC61P

/-- `R[2] := Σ_t R[N21 + t] · R[N22 + t]` -/
def dotC : Code := seqs [block [.rconst 2 0, .nconst 18 0],
  whileN 18 4 (block [.nadd 19 21 18, .nadd 20 22 18, .rload 6 19, .rload 7 20, .rmul 6 6 7,
    .radd 2 2 6, .nadd 18 18 3])]

/-- `R[N21 + t] := R[N21 + t] - R[5] · R[N22 + t]` -/
def axpyC : Code := seqs [nc 18 0,
  whileN 18 4 (block [.nadd 19 21 18, .nadd 20 22 18, .rload 6 19, .rload 7 20, .rmul 7 5 7,
    .rsub 6 6 7, .rstore 19 6, .nadd 18 18 3])]

/-- `R[N21 + t] := R[N22 + t] - R[N12 + t]` -/
def diffC : Code := seqs [nc 18 0,
  whileN 18 4 (block [.nadd 19 22 18, .nadd 20 12 18, .rload 6 19, .rload 7 20, .rsub 6 6 7,
    .nadd 19 21 18, .rstore 19 6, .nadd 18 18 3])]

/-- `R[N21 + t] := 0` -/
def zeroC : Code := seqs [nc 18 0,
  whileN 18 4 (block [.nadd 19 21 18, .rstore 19 0, .nadd 18 18 3])]

/-- `R[N21 + t] := R[N22 + t]` -/
def copyC : Code := seqs [nc 18 0,
  whileN 18 4 (block [.nadd 19 21 18, .nadd 20 22 18, .rload 6 20, .rstore 19 6, .nadd 18 18 3])]

/-- `N23 := 1` iff some `R[N9 + t] ≠ 0` -/
def testC : Code := seqs [block [.nconst 23 0, .nconst 18 0],
  whileN 18 4 (seqs [block [.nadd 19 9 18, .rload 6 19],
    iteR 6 0 (nc 23 1) (iteR 0 6 (nc 23 1) skip), na 18 18 3])]

/-- one Gram–Schmidt reduction of the residual `RR` against `U_j` -/
def redBody : Code := seqs [
  block [.nadd 21 9 2, .nadd 22 17 2], dotC, block [.radd 3 2 0, .nadd 21 17 2], dotC,
  block [.rdiv 5 3 2, .nadd 21 9 2], axpyC, block [.nadd 16 16 3, .nadd 17 17 4]]

/-- reduce the residual against `U_0, …, U_{cnt-1}` -/
def reduceC : Code := seqs [block [.nconst 16 0, .nadd 17 7 2], whileN 16 10 redBody]

/-- append the residual as `U_cnt` -/
def appendC : Code := seqs [block [.nadd 21 11 2, .nadd 22 9 2], copyC,
  block [.nadd 10 10 3, .nadd 11 11 4]]

def dBody : Code := seqs [block [.nadd 21 9 2, .nadd 22 13 2], diffC, reduceC, testC,
  iteN 2 23 appendC skip, block [.nadd 13 13 4, .nadd 14 14 3]]

/-- scan for the unprocessed element of maximum weight -/
def scanBody : Code := seqs [block [.nadd 30 25 29, .nload 31 30],
  iteN 31 3 (seqs [block [.nadd 30 6 29, .rload 9 30],
    iteN 28 3 (block [.nadd 27 29 2, .radd 8 9 0, .nconst 28 1])
      (iteR 8 9 (block [.nadd 27 29 2, .radd 8 9 0]) skip)]) skip,
  na 29 29 3]

def gBody : Code := seqs [
  block [.nconst 28 0, .nconst 29 0], whileN 29 4 scanBody,
  block [.nadd 30 25 27, .nstore 30 3],
  iteR 0 8 (seqs [block [.nadd 21 9 2], zeroC, block [.nadd 19 9 27, .rstore 19 1],
    reduceC, testC, iteN 2 23 (seqs [appendC, block [.nadd 30 24 27, .nstore 30 3]]) skip]) skip,
  na 26 26 3]

def outBody : Code := seqs [block [.nadd 30 24 14, .nload 31 30],
  iteN 31 3 (block [.nadd 30 8 14, .nstore 30 3]) skip, na 14 14 3]

def pro : Code := seqs [
  block [.nconst 3 1, .nadd 4 0 2, .nadd 5 1 2, .nadd 32 4 2, .nadd 33 5 3, .nconst 14 0],
  whileN 14 33 (block [.nadd 32 32 4, .nadd 14 14 3]),
  block [.nconst 20 16, .nadd 6 32 20, .nconst 14 0],
  whileN 14 32 (block [.nadd 19 6 14, .rload 0 14, .rstore 19 0, .nadd 14 14 3]),
  block [.rconst 0 0, .rconst 1 1, .nadd 7 6 32, .nadd 9 7 2, .nadd 33 4 5, .nconst 14 0],
  whileN 14 33 (block [.nadd 9 9 4, .nadd 14 14 3]),
  block [.nconst 8 40, .nadd 8 8 4, .nadd 8 8 4, .nconst 24 40, .nadd 25 24 4, .nadd 12 6 4,
    .nconst 10 0, .nadd 11 7 2, .nadd 13 12 4, .nconst 14 0]]

def prog : Code := seqs [pro, whileN 14 5 dBody,
  block [.nconst 26 0], whileN 26 4 gBody,
  block [.nconst 14 0], whileN 14 4 outBody, epi]

def P : Program := compile 2 3 0 prog

end IC33P

end

-- ===== Solutions/IC33V2.lean =====
section

set_option autoImplicit false

namespace IC33P
open IdentifyControl ICRAM Code IC61P Matrix

def vec (m : ℕ) (s : Mem) (a : ℕ) : Fin m → ℝ := fun t => s.R (a + t.val)

variable {m : ℕ}

lemma sum_range_dot (f g : ℕ → ℝ) :
    ∑ t ∈ Finset.range m, f t * g t = (fun t : Fin m => f t) ⬝ᵥ (fun t : Fin m => g t) := by
  simp only [dotProduct]
  exact (Fin.sum_univ_eq_sum_range (fun t => f t * g t) m).symm

theorem dot_spec (O : Oracle) (s : Mem) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h4 : s.N 4 = m)
    (A B : ℕ) (h21 : s.N 21 = A) (h22 : s.N 22 = B) (hA : 8 ≤ A) (hB : 8 ≤ B) :
    ∃ s' t, Exec O 2 3 dotC s s' t ∧ s'.R 2 = vec m s A ⬝ᵥ vec m s B ∧
      (∀ y, y ≠ 2 → y ≠ 6 → y ≠ 7 → s'.R y = s.R y) ∧
      (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → s'.N x = s.N x) ∧ t ≤ m * 9 + 4 := by
  have e0 := exec_block O 2 3 [.rconst 2 0, .nconst 18 0] (by simp [Plain]) s
  set s0 := runB O [.rconst 2 0, .nconst 18 0] s with hs0
  have hN0 : ∀ x, x ≠ 18 → s0.N x = s.N x := fun x hx => by
    simp [hs0, runB, eff, Function.update_apply, hx]
  have hR0 : ∀ y, y ≠ 2 → s0.R y = s.R y := fun y hy => by
    simp [hs0, runB, eff, Function.update_apply, hy]
  let Inv : ℕ → Mem → Prop := fun j u => u.N 18 = j ∧
    u.R 2 = ∑ t ∈ Finset.range j, s.R (A + t) * s.R (B + t) ∧
    (∀ y, y ≠ 2 → y ≠ 6 → y ≠ 7 → u.R y = s.R y) ∧ (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → u.N x = s.N x)
  have hI0 : Inv 0 s0 := ⟨by simp [hs0, runB, eff], by simp [hs0, runB, eff],
    fun y a _ _ => hR0 y a, fun x a _ _ => hN0 x a⟩
  obtain ⟨s1, t1, e1, ⟨_, hR2, hRf, hNf⟩, ht1⟩ := for_rule O 2 3 18 4
    (block [.nadd 19 21 18, .nadd 20 22 18, .rload 6 19, .rload 7 20, .rmul 6 6 7, .radd 2 2 6,
      .nadd 18 18 3]) 0 m 7 Inv
    (fun j u h => by rw [h.2.2.2 2 (by omega) (by omega) (by omega), h.2.2.2 3 (by omega) (by omega)
      (by omega), h2, h3]; omega)
    (fun j u h => by rw [h.1]; simp)
    (fun j u h => by rw [h.2.2.2 4 (by omega) (by omega) (by omega), h4]; simp)
    (fun j u hj ⟨h18, hacc, hRu, hNu⟩ => by
      have ex := exec_block O 2 3 [.nadd 19 21 18, .nadd 20 22 18, .rload 6 19, .rload 7 20,
        .rmul 6 6 7, .radd 2 2 6, .nadd 18 18 3] (by simp [Plain]) u
      have u21 : u.N 21 = A := by rw [hNu 21 (by omega) (by omega) (by omega), h21]
      have u22 : u.N 22 = B := by rw [hNu 22 (by omega) (by omega) (by omega), h22]
      have u3 : u.N 3 = 1 := by rw [hNu 3 (by omega) (by omega) (by omega), h3]
      have uA : u.R (A + j) = s.R (A + j) := hRu _ (by omega) (by omega) (by omega)
      have uB : u.R (B + j) = s.R (B + j) := hRu _ (by omega) (by omega) (by omega)
      have q1 : A + j ≠ 6 := by omega
      have q2 : B + j ≠ 6 := by omega
      refine ⟨_, _, ex, ⟨?_, ?_, fun y a b c => ?_, fun x a b c => ?_⟩, by simp⟩
      · simp [runB, eff, Function.update_apply, h18, u3]
      · simp [runB, eff, Function.update_apply, h18, u21, u22, q1, q2, uA, uB, hacc,
          Finset.sum_range_succ]
      · simp [runB, eff, Function.update_apply, a, b, c, hRu y a b c]
      · simp [runB, eff, Function.update_apply, a, b, c, hNu x a b c]) 0 s0 (by omega) hI0
  refine ⟨s1, _, exec_seqs2 e0 e1, ?_, hRf, hNf, by simp at ht1 ⊢; omega⟩
  rw [hR2, sum_range_dot]; rfl

theorem axpy_spec (O : Oracle) (s : Mem) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h4 : s.N 4 = m)
    (A B : ℕ) (h21 : s.N 21 = A) (h22 : s.N 22 = B) (hA : 8 ≤ A) (hB : 8 ≤ B)
    (hd : A + m ≤ B ∨ B + m ≤ A) :
    ∃ s' t, Exec O 2 3 axpyC s s' t ∧
      (∀ t < m, s'.R (A + t) = s.R (A + t) - s.R 5 * s.R (B + t)) ∧
      (∀ y, y ≠ 6 → y ≠ 7 → (y < A ∨ A + m ≤ y) → s'.R y = s.R y) ∧
      (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → s'.N x = s.N x) ∧ t ≤ m * 10 + 3 := by
  have e0 := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 18 0) s trivial
  set s0 := eff O (.nconst 18 0) s with hs0
  have hN0 : ∀ x, x ≠ 18 → s0.N x = s.N x := fun x hx => by
    simp [hs0, eff, Function.update_apply, hx]
  let Inv : ℕ → Mem → Prop := fun j u => u.N 18 = j ∧
    (∀ t < j, u.R (A + t) = s.R (A + t) - s.R 5 * s.R (B + t)) ∧
    (∀ y, y ≠ 6 → y ≠ 7 → (y < A ∨ A + j ≤ y) → u.R y = s.R y) ∧
    (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → u.N x = s.N x)
  have hI0 : Inv 0 s0 := ⟨by simp [hs0, eff], fun t ht => absurd ht (by omega),
    fun y _ _ _ => by simp [hs0, eff], fun x a _ _ => hN0 x a⟩
  obtain ⟨s1, t1, e1, ⟨_, hv, hRf, hNf⟩, ht1⟩ := for_rule O 2 3 18 4
    (block [.nadd 19 21 18, .nadd 20 22 18, .rload 6 19, .rload 7 20, .rmul 7 5 7,
      .rsub 6 6 7, .rstore 19 6, .nadd 18 18 3]) 0 m 8 Inv
    (fun j u h => by rw [h.2.2.2 2 (by omega) (by omega) (by omega), h.2.2.2 3 (by omega) (by omega)
      (by omega), h2, h3]; omega)
    (fun j u h => by rw [h.1]; simp)
    (fun j u h => by rw [h.2.2.2 4 (by omega) (by omega) (by omega), h4]; simp)
    (fun j u hj ⟨h18, hdone, hRu, hNu⟩ => by
      have ex := exec_block O 2 3 [.nadd 19 21 18, .nadd 20 22 18, .rload 6 19, .rload 7 20,
        .rmul 7 5 7, .rsub 6 6 7, .rstore 19 6, .nadd 18 18 3] (by simp [Plain]) u
      have u21 : u.N 21 = A := by rw [hNu 21 (by omega) (by omega) (by omega), h21]
      have u22 : u.N 22 = B := by rw [hNu 22 (by omega) (by omega) (by omega), h22]
      have u3 : u.N 3 = 1 := by rw [hNu 3 (by omega) (by omega) (by omega), h3]
      have uA : u.R (A + j) = s.R (A + j) := hRu _ (by omega) (by omega) (Or.inr (by omega))
      have uB : u.R (B + j) = s.R (B + j) := hRu _ (by omega) (by omega) (by omega)
      have u5 : u.R 5 = s.R 5 := hRu _ (by omega) (by omega) (Or.inl (by omega))
      have q1 : A + j ≠ 6 := by omega
      have q2 : B + j ≠ 6 := by omega
      have q3 : B + j ≠ 7 := by omega
      have q4 : A + j ≠ 7 := by omega
      have q5 : (5 : ℕ) ≠ 7 := by omega
      refine ⟨_, _, ex, ⟨?_, fun t ht => ?_, fun y a b c => ?_, fun x a b c => ?_⟩, by simp⟩
      · simp [runB, eff, Function.update_apply, h18, u3]
      · rcases Nat.lt_or_ge t j with htj | htj
        · have : A + t ≠ A + j := by omega
          have htj' : t ≠ j := by omega
          have q6 : A + t ≠ 6 := by omega
          have q7 : A + t ≠ 7 := by omega
          simp [runB, eff, Function.update_apply, h18, u21, this, Ne.symm this, q1, q4, q6, q7, hdone t htj, htj']
        · have : t = j := by omega
          subst this
          simp [runB, eff, Function.update_apply, h18, u21, u22, q1, q2, q3, uA, uB, u5]
      · have hy : y ≠ A + j := by omega
        simp [runB, eff, Function.update_apply, a, b, h18, u21, hy, Ne.symm hy]
        exact hRu y a b (by omega)
      · simp [runB, eff, Function.update_apply, a, b, c, hNu x a b c]) 0 s0 (by omega) hI0
  exact ⟨s1, _, exec_seqs2 e0 e1, hv, hRf, hNf, by simp at ht1 ⊢; omega⟩


theorem diff_spec (O : Oracle) (s : Mem) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h4 : s.N 4 = m)
    (A B C : ℕ) (h21 : s.N 21 = A) (h22 : s.N 22 = B) (h12 : s.N 12 = C) (hA : 8 ≤ A) (hB : 8 ≤ B)
    (hC : 8 ≤ C) (hdB : A + m ≤ B ∨ B + m ≤ A) (hdC : A + m ≤ C ∨ C + m ≤ A) :
    ∃ s' t, Exec O 2 3 diffC s s' t ∧
      (∀ t < m, s'.R (A + t) = s.R (B + t) - s.R (C + t)) ∧
      (∀ y, y ≠ 6 → y ≠ 7 → (y < A ∨ A + m ≤ y) → s'.R y = s.R y) ∧
      (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → s'.N x = s.N x) ∧ t ≤ m * 10 + 3 := by
  have e0 := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 18 0) s trivial
  set s0 := eff O (.nconst 18 0) s with hs0
  have hN0 : ∀ x, x ≠ 18 → s0.N x = s.N x := fun x hx => by
    simp [hs0, eff, Function.update_apply, hx]
  let Inv : ℕ → Mem → Prop := fun j u => u.N 18 = j ∧
    (∀ t < j, u.R (A + t) = s.R (B + t) - s.R (C + t)) ∧
    (∀ y, y ≠ 6 → y ≠ 7 → (y < A ∨ A + j ≤ y) → u.R y = s.R y) ∧
    (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → u.N x = s.N x)
  have hI0 : Inv 0 s0 := ⟨by simp [hs0, eff], fun t ht => absurd ht (by omega),
    fun y _ _ _ => by simp [hs0, eff], fun x a _ _ => hN0 x a⟩
  obtain ⟨s1, t1, e1, ⟨_, hv, hRf, hNf⟩, ht1⟩ := for_rule O 2 3 18 4
    (block [.nadd 19 22 18, .nadd 20 12 18, .rload 6 19, .rload 7 20, .rsub 6 6 7,
      .nadd 19 21 18, .rstore 19 6, .nadd 18 18 3]) 0 m 8 Inv
    (fun j u h => by rw [h.2.2.2 2 (by omega) (by omega) (by omega), h.2.2.2 3 (by omega) (by omega)
      (by omega), h2, h3]; omega)
    (fun j u h => by rw [h.1]; simp)
    (fun j u h => by rw [h.2.2.2 4 (by omega) (by omega) (by omega), h4]; simp)
    (fun j u hj ⟨h18, hdone, hRu, hNu⟩ => by
      have ex := exec_block O 2 3 [.nadd 19 22 18, .nadd 20 12 18, .rload 6 19, .rload 7 20,
        .rsub 6 6 7, .nadd 19 21 18, .rstore 19 6, .nadd 18 18 3] (by simp [Plain]) u
      have u21 : u.N 21 = A := by rw [hNu 21 (by omega) (by omega) (by omega), h21]
      have u22 : u.N 22 = B := by rw [hNu 22 (by omega) (by omega) (by omega), h22]
      have u12 : u.N 12 = C := by rw [hNu 12 (by omega) (by omega) (by omega), h12]
      have u3 : u.N 3 = 1 := by rw [hNu 3 (by omega) (by omega) (by omega), h3]
      have uB : u.R (B + j) = s.R (B + j) := hRu _ (by omega) (by omega) (by omega)
      have uC : u.R (C + j) = s.R (C + j) := hRu _ (by omega) (by omega) (by omega)
      have q2 : B + j ≠ 6 := by omega
      have q3 : C + j ≠ 6 := by omega
      have q4 : A + j ≠ 7 := by omega
      have q5 : A + j ≠ 6 := by omega
      refine ⟨_, _, ex, ⟨?_, fun t ht => ?_, fun y a b c => ?_, fun x a b c => ?_⟩, by simp⟩
      · simp [runB, eff, Function.update_apply, h18, u3]
      · rcases Nat.lt_or_ge t j with htj | htj
        · have htj' : t ≠ j := by omega
          have q6 : A + t ≠ 6 := by omega
          have q7 : A + t ≠ 7 := by omega
          simp [runB, eff, Function.update_apply, h18, u21, htj', q6, q7, hdone t htj]
        · have : t = j := by omega
          subst this
          simp [runB, eff, Function.update_apply, h18, u21, u22, u12, q2, q3, uB, uC]
      · have hy : y ≠ A + j := by omega
        simp [runB, eff, Function.update_apply, a, b, h18, u21, hy, Ne.symm hy]
        exact hRu y a b (by omega)
      · simp [runB, eff, Function.update_apply, a, b, c, hNu x a b c]) 0 s0 (by omega) hI0
  exact ⟨s1, _, exec_seqs2 e0 e1, hv, hRf, hNf, by simp at ht1 ⊢; omega⟩

theorem zero_spec (O : Oracle) (s : Mem) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h4 : s.N 4 = m)
    (hr0 : s.R 0 = 0) (A : ℕ) (h21 : s.N 21 = A) (hA : 8 ≤ A) :
    ∃ s' t, Exec O 2 3 zeroC s s' t ∧ (∀ t < m, s'.R (A + t) = 0) ∧
      (∀ y, (y < A ∨ A + m ≤ y) → s'.R y = s.R y) ∧
      (∀ x, x ≠ 18 → x ≠ 19 → s'.N x = s.N x) ∧ t ≤ m * 5 + 3 := by
  have e0 := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 18 0) s trivial
  set s0 := eff O (.nconst 18 0) s with hs0
  have hN0 : ∀ x, x ≠ 18 → s0.N x = s.N x := fun x hx => by
    simp [hs0, eff, Function.update_apply, hx]
  let Inv : ℕ → Mem → Prop := fun j u => u.N 18 = j ∧ (∀ t < j, u.R (A + t) = 0) ∧
    (∀ y, (y < A ∨ A + j ≤ y) → u.R y = s.R y) ∧ (∀ x, x ≠ 18 → x ≠ 19 → u.N x = s.N x)
  have hI0 : Inv 0 s0 := ⟨by simp [hs0, eff], fun t ht => absurd ht (by omega),
    fun y _ => by simp [hs0, eff], fun x a _ => hN0 x a⟩
  obtain ⟨s1, t1, e1, ⟨_, hv, hRf, hNf⟩, ht1⟩ := for_rule O 2 3 18 4
    (block [.nadd 19 21 18, .rstore 19 0, .nadd 18 18 3]) 0 m 3 Inv
    (fun j u h => by rw [h.2.2.2 2 (by omega) (by omega), h.2.2.2 3 (by omega) (by omega), h2, h3]; omega)
    (fun j u h => by rw [h.1]; simp)
    (fun j u h => by rw [h.2.2.2 4 (by omega) (by omega), h4]; simp)
    (fun j u hj ⟨h18, hdone, hRu, hNu⟩ => by
      have ex := exec_block O 2 3 [.nadd 19 21 18, .rstore 19 0, .nadd 18 18 3] (by simp [Plain]) u
      have u21 : u.N 21 = A := by rw [hNu 21 (by omega) (by omega), h21]
      have u3 : u.N 3 = 1 := by rw [hNu 3 (by omega) (by omega), h3]
      have u0 : u.R 0 = 0 := by rw [hRu 0 (Or.inl (by omega)), hr0]
      refine ⟨_, _, ex, ⟨?_, fun t ht => ?_, fun y a => ?_, fun x a b => ?_⟩, by simp⟩
      · simp [runB, eff, Function.update_apply, h18, u3]
      · rcases Nat.lt_or_ge t j with htj | htj
        · have htj' : t ≠ j := by omega
          simp [runB, eff, Function.update_apply, h18, u21, htj', hdone t htj]
        · have : t = j := by omega
          subst this
          simp [runB, eff, Function.update_apply, h18, u21, u0]
      · have hy : y ≠ A + j := by omega
        simp [runB, eff, Function.update_apply, h18, u21, hy]
        exact hRu y (by omega)
      · simp [runB, eff, Function.update_apply, a, b, hNu x a b]) 0 s0 (by omega) hI0
  exact ⟨s1, _, exec_seqs2 e0 e1, hv, hRf, hNf, by simp at ht1 ⊢; omega⟩

theorem copy_spec (O : Oracle) (s : Mem) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h4 : s.N 4 = m)
    (A B : ℕ) (h21 : s.N 21 = A) (h22 : s.N 22 = B) (hA : 8 ≤ A) (hB : 8 ≤ B)
    (hd : A + m ≤ B ∨ B + m ≤ A) :
    ∃ s' t, Exec O 2 3 copyC s s' t ∧ (∀ t < m, s'.R (A + t) = s.R (B + t)) ∧
      (∀ y, y ≠ 6 → (y < A ∨ A + m ≤ y) → s'.R y = s.R y) ∧
      (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → s'.N x = s.N x) ∧ t ≤ m * 7 + 3 := by
  have e0 := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 18 0) s trivial
  set s0 := eff O (.nconst 18 0) s with hs0
  have hN0 : ∀ x, x ≠ 18 → s0.N x = s.N x := fun x hx => by
    simp [hs0, eff, Function.update_apply, hx]
  let Inv : ℕ → Mem → Prop := fun j u => u.N 18 = j ∧ (∀ t < j, u.R (A + t) = s.R (B + t)) ∧
    (∀ y, y ≠ 6 → (y < A ∨ A + j ≤ y) → u.R y = s.R y) ∧
    (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → u.N x = s.N x)
  have hI0 : Inv 0 s0 := ⟨by simp [hs0, eff], fun t ht => absurd ht (by omega),
    fun y _ _ => by simp [hs0, eff], fun x a _ _ => hN0 x a⟩
  obtain ⟨s1, t1, e1, ⟨_, hv, hRf, hNf⟩, ht1⟩ := for_rule O 2 3 18 4
    (block [.nadd 19 21 18, .nadd 20 22 18, .rload 6 20, .rstore 19 6, .nadd 18 18 3]) 0 m 5 Inv
    (fun j u h => by rw [h.2.2.2 2 (by omega) (by omega) (by omega), h.2.2.2 3 (by omega) (by omega)
      (by omega), h2, h3]; omega)
    (fun j u h => by rw [h.1]; simp)
    (fun j u h => by rw [h.2.2.2 4 (by omega) (by omega) (by omega), h4]; simp)
    (fun j u hj ⟨h18, hdone, hRu, hNu⟩ => by
      have ex := exec_block O 2 3 [.nadd 19 21 18, .nadd 20 22 18, .rload 6 20, .rstore 19 6,
        .nadd 18 18 3] (by simp [Plain]) u
      have u21 : u.N 21 = A := by rw [hNu 21 (by omega) (by omega) (by omega), h21]
      have u22 : u.N 22 = B := by rw [hNu 22 (by omega) (by omega) (by omega), h22]
      have u3 : u.N 3 = 1 := by rw [hNu 3 (by omega) (by omega) (by omega), h3]
      have uB : u.R (B + j) = s.R (B + j) := hRu _ (by omega) (by omega)
      refine ⟨_, _, ex, ⟨?_, fun t ht => ?_, fun y a b => ?_, fun x a b c => ?_⟩, by simp⟩
      · simp [runB, eff, Function.update_apply, h18, u3]
      · rcases Nat.lt_or_ge t j with htj | htj
        · have htj' : t ≠ j := by omega
          have q6 : A + t ≠ 6 := by omega
          simp [runB, eff, Function.update_apply, h18, u21, htj', q6, hdone t htj]
        · have : t = j := by omega
          subst this
          have q6 : A + t ≠ 6 := by omega
          simp [runB, eff, Function.update_apply, h18, u21, u22, uB, q6]
      · have hy : y ≠ A + j := by omega
        simp [runB, eff, Function.update_apply, a, h18, u21, hy]
        exact hRu y a (by omega)
      · simp [runB, eff, Function.update_apply, a, b, c, hNu x a b c]) 0 s0 (by omega) hI0
  exact ⟨s1, _, exec_seqs2 e0 e1, hv, hRf, hNf, by simp at ht1 ⊢; omega⟩

theorem test_spec (O : Oracle) (s : Mem) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h4 : s.N 4 = m)
    (hr0 : s.R 0 = 0) (A : ℕ) (h9 : s.N 9 = A) (hA : 8 ≤ A) :
    ∃ s' t, Exec O 2 3 testC s s' t ∧ (s'.N 23 = 0 ∨ s'.N 23 = 1) ∧
      (s'.N 23 = 0 ↔ vec m s A = 0) ∧ (∀ y, y ≠ 6 → s'.R y = s.R y) ∧
      (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 23 → s'.N x = s.N x) ∧ t ≤ m * 10 + 4 := by
  have e0 := exec_block O 2 3 [.nconst 23 0, .nconst 18 0] (by simp [Plain]) s
  set s0 := runB O [.nconst 23 0, .nconst 18 0] s with hs0
  have hN0 : ∀ x, x ≠ 18 → x ≠ 23 → s0.N x = s.N x := fun x a b => by
    simp [hs0, runB, eff, Function.update_apply, a, b]
  let Inv : ℕ → Mem → Prop := fun j u => u.N 18 = j ∧ (u.N 23 = 0 ∨ u.N 23 = 1) ∧
    (u.N 23 = 0 ↔ ∀ t < j, s.R (A + t) = 0) ∧ (∀ y, y ≠ 6 → u.R y = s.R y) ∧
    (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 23 → u.N x = s.N x)
  have hI0 : Inv 0 s0 := ⟨by simp [hs0, runB, eff], Or.inl (by simp [hs0, runB, eff]),
    by simp [hs0, runB, eff], fun y _ => by simp [hs0, runB, eff], fun x a _ b => hN0 x a b⟩
  obtain ⟨s1, t1, e1, ⟨_, h01, hiff, hRf, hNf⟩, ht1⟩ := for_rule O 2 3 18 4
    (seqs [block [.nadd 19 9 18, .rload 6 19], iteR 6 0 (nc 23 1) (iteR 0 6 (nc 23 1) skip),
      na 18 18 3]) 0 m 8 Inv
    (fun j u h => by rw [h.2.2.2.2 2 (by omega) (by omega) (by omega),
      h.2.2.2.2 3 (by omega) (by omega) (by omega), h2, h3]; omega)
    (fun j u h => by rw [h.1]; simp)
    (fun j u h => by rw [h.2.2.2.2 4 (by omega) (by omega) (by omega), h4]; simp)
    (fun j u hj ⟨h18, h01, hiff, hRu, hNu⟩ => by
      have ea := exec_block O 2 3 [.nadd 19 9 18, .rload 6 19] (by simp [Plain]) u
      set ua := runB O [.nadd 19 9 18, .rload 6 19] u with hua
      have u9 : u.N 9 = A := by rw [hNu 9 (by omega) (by omega) (by omega), h9]
      have q : A + j ≠ 6 := by omega
      have ha6 : ua.R 6 = s.R (A + j) := by
        simp [hua, runB, eff, Function.update_apply, u9, h18]; exact hRu _ q
      have ha0 : ua.R 0 = 0 := by simp [hua, runB, eff]; rw [hRu 0 (by omega), hr0]
      have haN : ∀ x, x ≠ 19 → ua.N x = u.N x := fun x hx => by
        simp [hua, runB, eff, Function.update_apply, hx]
      have haR : ∀ y, y ≠ 6 → ua.R y = u.R y := fun y hy => by
        simp [hua, runB, eff, Function.update_apply, hy]
      have hz : ua.N 2 < ua.N 3 := by
        rw [haN 2 (by omega), haN 3 (by omega), hNu 2 (by omega) (by omega) (by omega),
          hNu 3 (by omega) (by omega) (by omega), h2, h3]; omega
      -- the conditional
      have step : ∃ ub tb, Exec O 2 3 (iteR 6 0 (nc 23 1) (iteR 0 6 (nc 23 1) skip)) ua ub tb ∧
          (∀ x, x ≠ 23 → ub.N x = ua.N x) ∧ ub.R = ua.R ∧
          (ub.N 23 = 0 ∨ ub.N 23 = 1) ∧ (ub.N 23 = 0 ↔ ∀ t < j + 1, s.R (A + t) = 0) ∧ tb ≤ 5 := by
        have hset : ∀ x, x ≠ 23 → (eff O (.nconst 23 1) ua).N x = ua.N x := fun x hx => by
          simp [eff, Function.update_apply, hx]
        have hz' : (eff O (.nconst 23 1) ua).N 2 < (eff O (.nconst 23 1) ua).N 3 := by
          rw [hset 2 (by omega), hset 3 (by omega)]; exact hz
        have h23a : ua.N 23 = u.N 23 := haN 23 (by omega)
        by_cases c1 : s.R (A + j) < 0
        · refine ⟨_, _, Exec.iteR_t _ _ _ _ _ _ _ (by rw [ha6, ha0]; exact c1)
            (Exec.ins _ ua trivial), hset, by simp [eff], Or.inr (by simp [eff]), ?_, by omega⟩
          simp only [eff, Function.update_self]
          exact ⟨fun h => absurd h (by omega), fun h => absurd (h j (by omega)) (ne_of_lt c1)⟩
        by_cases c2 : 0 < s.R (A + j)
        · refine ⟨_, _, Exec.iteR_f _ _ _ _ _ _ _ (by rw [ha6, ha0]; exact c1)
            (Exec.iteR_t _ _ _ _ _ _ _ (by rw [ha6, ha0]; exact c2) (Exec.ins _ ua trivial)) hz',
            hset, by simp [eff], Or.inr (by simp [eff]), ?_, by omega⟩
          simp only [eff, Function.update_self]
          exact ⟨fun h => absurd h (by omega), fun h => absurd (h j (by omega)) (ne_of_gt c2)⟩
        · have h0 : s.R (A + j) = 0 := by linarith [not_lt.1 c1, not_lt.1 c2]
          refine ⟨ua, _, Exec.iteR_f _ _ _ _ _ _ _ (by rw [ha6, ha0]; exact c1)
            (Exec.iteR_f _ _ _ _ _ _ _ (by rw [ha6, ha0]; exact c2) (Exec.skip ua) hz) hz,
            fun _ _ => rfl, rfl, by rw [h23a]; exact h01, ?_, by omega⟩
          rw [h23a, hiff]
          constructor
          · intro h t ht
            rcases Nat.lt_or_ge t j with htj | htj
            · exact h t htj
            · have : t = j := by omega
              rw [this]; exact h0
          · intro h t ht; exact h t (by omega)
      obtain ⟨ub, tb, eb, hbN, hbR, hb01, hbiff, htb⟩ := step
      have ec := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 18 18 3) ub trivial
      have hcN : ∀ x, x ≠ 18 → (eff O (.nadd 18 18 3) ub).N x = ub.N x := fun x hx => by
        simp [eff, Function.update_apply, hx]
      refine ⟨_, _, exec_seqs3 ea eb ec, ⟨?_, by rw [hcN 23 (by omega)]; exact hb01,
        by rw [hcN 23 (by omega)]; exact hbiff, fun y hy => ?_, fun x a b c => ?_⟩, by simp; omega⟩
      · simp [eff, hbN 18 (by omega), haN 18 (by omega), h18, hbN 3 (by omega), haN 3 (by omega),
          hNu 3 (by omega) (by omega) (by omega), h3]
      · simp only [eff]; rw [hbR, haR y hy, hRu y hy]
      · by_cases hx : x = 23
        · omega
        · rw [hcN x a, hbN x hx, haN x b, hNu x a b c]) 0 s0 (by omega) hI0
  refine ⟨s1, _, exec_seqs2 e0 e1, h01, ?_, hRf, hNf, by simp at ht1 ⊢; omega⟩
  rw [hiff]
  constructor
  · intro h; funext t; exact h t.1 t.2
  · intro h t ht; have := congrFun h ⟨t, ht⟩; simpa [vec] using this

end IC33P

end

-- ===== Solutions/IC33G.lean =====
section

set_option autoImplicit false

namespace IC33
open Matrix

variable {m : ℕ}

def OrthoNZ (U : ℕ → Fin m → ℝ) (r : ℕ) : Prop :=
  (∀ i < r, U i ≠ 0) ∧ ∀ i < r, ∀ j < r, i ≠ j → U i ⬝ᵥ U j = 0

def spanU (U : ℕ → Fin m → ℝ) (r : ℕ) : Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ (U '' {i | i < r})

noncomputable def res (U : ℕ → Fin m → ℝ) (v : Fin m → ℝ) : ℕ → Fin m → ℝ
  | 0 => v
  | j + 1 => res U v j - ((res U v j ⬝ᵥ U j) / (U j ⬝ᵥ U j)) • U j

lemma spanU_mono (U : ℕ → Fin m → ℝ) {a b : ℕ} (h : a ≤ b) : spanU U a ≤ spanU U b :=
  Submodule.span_mono (Set.image_mono (fun i (hi : i < a) => (lt_of_lt_of_le hi h : i < b)))

lemma mem_spanU (U : ℕ → Fin m → ℝ) {i r : ℕ} (h : i < r) : U i ∈ spanU U r :=
  Submodule.subset_span ⟨i, h, rfl⟩

lemma res_props (U : ℕ → Fin m → ℝ) (r : ℕ) (hU : OrthoNZ U r) (v : Fin m → ℝ) :
    ∀ j ≤ r, (∀ i < j, res U v j ⬝ᵥ U i = 0) ∧ v - res U v j ∈ spanU U j := by
  intro j
  induction j with
  | zero => intro _; exact ⟨fun i hi => absurd hi (by omega), by simp [res]⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hnz : U j ⬝ᵥ U j ≠ 0 := fun h => hU.1 j (by omega) (dotProduct_self_eq_zero.1 h)
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [res, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      rcases Nat.lt_or_ge i j with hij | hij
      · rw [h1 i hij, hU.2 j (by omega) i (by omega) (by omega)]; simp
      · have : i = j := by omega
        subst this
        field_simp
        ring
    · have : v - res U v (j + 1) = (v - res U v j) + ((res U v j ⬝ᵥ U j) / (U j ⬝ᵥ U j)) • U j := by
        simp only [res]; abel
      rw [this]
      exact Submodule.add_mem _ (spanU_mono U (by omega) h2)
        (Submodule.smul_mem _ _ (mem_spanU U (by omega)))

lemma orth_span (U : ℕ → Fin m → ℝ) (r : ℕ) (x : Fin m → ℝ) (hx : ∀ i < r, x ⬝ᵥ U i = 0) :
    ∀ y ∈ spanU U r, x ⬝ᵥ y = 0 := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨i, hi, rfl⟩ := hy; exact hx i hi
  | zero => simp
  | add a b _ _ ha hb => rw [dotProduct_add, ha, hb]; simp
  | smul c a _ ha => rw [dotProduct_smul, ha]; simp

lemma res_zero_iff (U : ℕ → Fin m → ℝ) (r : ℕ) (hU : OrthoNZ U r) (v : Fin m → ℝ) :
    v ∈ spanU U r ↔ res U v r = 0 := by
  obtain ⟨h1, h2⟩ := res_props U r hU v r le_rfl
  constructor
  · intro hv
    have hm : res U v r ∈ spanU U r := by
      have := Submodule.sub_mem _ hv h2
      simpa using this
    exact dotProduct_self_eq_zero.1 (orth_span U r _ h1 _ hm)
  · intro h0
    rw [h0, sub_zero] at h2
    exact h2

/-- the family after appending `x` at slot `r` -/
def app (U : ℕ → Fin m → ℝ) (r : ℕ) (x : Fin m → ℝ) : ℕ → Fin m → ℝ :=
  fun i => if i = r then x else U i

lemma spanU_app (U : ℕ → Fin m → ℝ) (r : ℕ) (x : Fin m → ℝ) :
    spanU (app U r x) (r + 1) = spanU U r ⊔ Submodule.span ℝ {x} := by
  unfold spanU
  rw [← Submodule.span_union]
  congr 1
  ext y; constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i = r
    · right; simp [app, h]
    · left; exact ⟨i, by simp at hi ⊢; omega, by simp [app, h]⟩
  · rintro (⟨i, hi, rfl⟩ | h)
    · simp at hi
      exact ⟨i, by simp; omega, by simp [app, show i ≠ r by omega]⟩
    · rw [Set.mem_singleton_iff] at h
      exact ⟨r, by simp, by simp [app, h]⟩

lemma spanU_congr {U U' : ℕ → Fin m → ℝ} {r : ℕ} (h : ∀ i < r, U' i = U i) : spanU U' r = spanU U r := by
  unfold spanU; congr 1
  ext y; constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, (h i hi).symm⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, h i hi⟩

lemma ortho_congr {U U' : ℕ → Fin m → ℝ} {r : ℕ} (h : ∀ i < r, U' i = U i) (hU : OrthoNZ U r) :
    OrthoNZ U' r :=
  ⟨fun i hi => by rw [h i hi]; exact hU.1 i hi,
    fun i hi j hj hij => by rw [h i hi, h j hj]; exact hU.2 i hi j hj hij⟩

lemma res_congr {U U' : ℕ → Fin m → ℝ} (v : Fin m → ℝ) : ∀ r, (∀ i < r, U' i = U i) →
    res U' v r = res U v r := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro h
    simp only [res]
    rw [ih (fun i hi => h i (by omega)), h r (by omega)]

/-- one Gram–Schmidt step -/
lemma gs_step (U : ℕ → Fin m → ℝ) (r : ℕ) (hU : OrthoNZ U r) (v : Fin m → ℝ) :
    (res U v r = 0 → v ∈ spanU U r) ∧
    (res U v r ≠ 0 → OrthoNZ (app U r (res U v r)) (r + 1) ∧
      spanU (app U r (res U v r)) (r + 1) = spanU U r ⊔ Submodule.span ℝ {v}) := by
  obtain ⟨h1, h2⟩ := res_props U r hU v r le_rfl
  refine ⟨(res_zero_iff U r hU v).2, fun hne => ⟨⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩, ?_⟩⟩
  · by_cases h : i = r
    · simp [app, h, hne]
    · simp only [app, h, if_false]; exact hU.1 i (by omega)
  · simp only [app]
    by_cases hi' : i = r
    · have hj' : j ≠ r := by omega
      simp only [hi', hj', if_true, if_false]
      exact h1 j (by omega)
    · by_cases hj' : j = r
      · simp only [hi', hj', if_true, if_false]
        rw [dotProduct_comm]; exact h1 i (by omega)
      · simp only [hi', hj', if_false]; exact hU.2 i (by omega) j (by omega) hij
  · rw [spanU_app]
    apply le_antisymm
    · apply sup_le le_sup_left
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have hmem := Submodule.sub_mem _
        (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton v)) :
          v ∈ spanU U r ⊔ Submodule.span ℝ {v}) (Submodule.mem_sup_left h2)
      rwa [sub_sub_cancel] at hmem
    · apply sup_le le_sup_left
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have hmem := Submodule.add_mem _
        (Submodule.mem_sup_left h2 : v - res U v r ∈ spanU U r ⊔ Submodule.span ℝ {res U v r})
        (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
      rwa [sub_add_cancel] at hmem

end IC33

end

-- ===== Solutions/IC33V3.lean =====
section

set_option autoImplicit false

namespace IC33P
open IdentifyControl ICRAM Code IC61P Matrix IC33

section
variable (m k : ℕ)

abbrev Tn : ℕ := m + (k + 1) * m
abbrev Bb : ℕ := Tn m k + 16
abbrev UB : ℕ := Bb m k + Tn m k
abbrev RRa : ℕ := UB m k + (m + k) * m

end

variable {m k : ℕ} (w : Fin m → ℝ) (xs : Fin (k + 1) → Fin m → ℝ)

structure Lay (s : Mem) : Prop where
  z0 : s.N 2 = 0
  z1 : s.N 3 = 1
  hm : s.N 4 = m
  hk : s.N 5 = k
  b : s.N 6 = Bb m k
  ub : s.N 7 = UB m k
  ob : s.N 8 = 40 + m + m
  rr : s.N 9 = RRa m k
  x0 : s.N 12 = Bb m k + m
  jb : s.N 24 = 40
  pb : s.N 25 = 40 + m
  r0 : s.R 0 = 0
  r1 : s.R 1 = 1
  wt : ∀ e (h : e < m), s.R (Bb m k + e) = w ⟨e, h⟩
  xv : ∀ i (hi : i < k + 1) t (ht : t < m), s.R (Bb m k + m + i * m + t) = xs ⟨i, hi⟩ ⟨t, ht⟩

def LayN (x : ℕ) : Prop := (2 ≤ x ∧ x ≤ 9) ∨ x = 12 ∨ x = 24 ∨ x = 25

lemma lay_keep3 {s s' : Mem} (h : Lay w xs s) (hN : ∀ x, LayN x → s'.N x = s.N x)
    (hR : ∀ y, (y ≤ 1 ∨ (Bb m k ≤ y ∧ y < Bb m k + Tn m k)) → s'.R y = s.R y) : Lay w xs s' := by
  have n : ∀ x, LayN x → s'.N x = s.N x := hN
  refine ⟨by rw [n 2 (by simp [LayN]), h.z0], by rw [n 3 (by simp [LayN]), h.z1],
    by rw [n 4 (by simp [LayN]), h.hm], by rw [n 5 (by simp [LayN]), h.hk],
    by rw [n 6 (by simp [LayN]), h.b], by rw [n 7 (by simp [LayN]), h.ub],
    by rw [n 8 (by simp [LayN]), h.ob], by rw [n 9 (by simp [LayN]), h.rr],
    by rw [n 12 (by simp [LayN]), h.x0], by rw [n 24 (by simp [LayN]), h.jb],
    by rw [n 25 (by simp [LayN]), h.pb], by rw [hR 0 (Or.inl (by omega)), h.r0],
    by rw [hR 1 (Or.inl (by omega)), h.r1], fun e he => ?_, fun i hi t ht => ?_⟩
  · rw [hR _ (Or.inr ⟨by omega, by simp only [Tn]; nlinarith⟩), h.wt e he]
  · have : i * m + t < (k + 1) * m := by
      have := Nat.mul_le_mul_right m (show i + 1 ≤ k + 1 by omega); rw [Nat.add_mul, one_mul] at this; omega
    rw [hR _ (Or.inr ⟨by omega, by simp only [Tn]; omega⟩), h.xv i hi t ht]

/-- the stored orthogonal vectors -/
def Uf (m k : ℕ) (s : Mem) : ℕ → Fin m → ℝ := fun j => vec m s (UB m k + j * m)

lemma uf_congr {s s' : Mem} (n : ℕ) (hn : n ≤ m + k)
    (h : ∀ y, UB m k ≤ y → y < RRa m k → s'.R y = s.R y) :
    ∀ j < n, Uf m k s' j = Uf m k s j := by
  intro j hj
  funext t
  simp only [Uf, vec]
  have : j * m + t < (m + k) * m := by
    have := Nat.mul_le_mul_right m (show j + 1 ≤ m + k by omega); rw [Nat.add_mul, one_mul] at this
    have := t.2; omega
  exact h _ (by omega) (by simp only [RRa]; omega)

lemma slot_le {j : ℕ} (hj : j < m + k) : UB m k + j * m + m ≤ RRa m k := by
  have := Nat.mul_le_mul_right m (show j + 1 ≤ m + k by omega); rw [Nat.add_mul, one_mul] at this
  simp only [RRa]; omega


lemma exec_seqs7 {O : Oracle} {a b : ℕ} {c1 c2 c3 c4 c5 c6 c7 : Code} {s s1 s2 s3 s4 s5 s6 s7 : Mem}
    {t1 t2 t3 t4 t5 t6 t7 : ℕ} (h1 : Exec O a b c1 s s1 t1) (h2 : Exec O a b c2 s1 s2 t2)
    (h3 : Exec O a b c3 s2 s3 t3) (h4 : Exec O a b c4 s3 s4 t4) (h5 : Exec O a b c5 s4 s5 t5)
    (h6 : Exec O a b c6 s5 s6 t6) (h7 : Exec O a b c7 s6 s7 t7) :
    Exec O a b (seqs [c1, c2, c3, c4, c5, c6, c7]) s s7
      (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + 0))))))) :=
  exec_seq' h1 (exec_seq' h2 (exec_seq' h3 (exec_seq' h4 (exec_seq' h5 (exec_seq' h6
    (exec_seq' h7 (Exec.skip _)))))))

def RFr (m k : ℕ) (s s' : Mem) : Prop :=
  ∀ y, (y ≤ 1 ∨ 8 ≤ y) → (y < RRa m k ∨ RRa m k + m ≤ y) → s'.R y = s.R y

lemma lay_of_fr {s s' : Mem} (h : Lay w xs s) (hR : RFr m k s s')
    (hN : ∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → s'.N x = s.N x) :
    Lay w xs s' :=
  lay_keep3 w xs h (fun x hx => by
      unfold LayN at hx
      exact hN x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun y hy => by
      have h1 : 16 ≤ Bb m k := by simp only [Bb]; omega
      have h2 : Bb m k + Tn m k ≤ RRa m k := by simp only [RRa, UB]; omega
      exact hR y (by omega) (Or.inl (by omega)))

theorem reduce_spec (O : Oracle) (s : Mem) (hL : Lay w xs s) (cnt : ℕ) (h10 : s.N 10 = cnt)
    (hcnt : cnt ≤ m + k) :
    ∃ s' t, Exec O 2 3 reduceC s s' t ∧ Lay w xs s' ∧
      vec m s' (RRa m k) = res (Uf m k s) (vec m s (RRa m k)) cnt ∧ RFr m k s s' ∧
      (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → s'.N x = s.N x) ∧
      t ≤ cnt * (m * 28 + 21) + 4 := by
  set R0 := RRa m k with hR0
  have e0 := exec_block O 2 3 [.nconst 16 0, .nadd 17 7 2] (by simp [Plain]) s
  set s0 := runB O [.nconst 16 0, .nadd 17 7 2] s with hs0
  have hN0 : ∀ x, x ≠ 16 → x ≠ 17 → s0.N x = s.N x := fun x a b => by
    simp [hs0, runB, eff, Function.update_apply, a, b]
  let Inv : ℕ → Mem → Prop := fun j u => u.N 16 = j ∧ u.N 17 = UB m k + j * m ∧
    vec m u R0 = res (Uf m k s) (vec m s R0) j ∧ RFr m k s u ∧
    (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → u.N x = s.N x)
  have hI0 : Inv 0 s0 := ⟨by simp [hs0, runB, eff], by simp [hs0, runB, eff, hL.ub, hL.z0],
    by funext t; simp [hs0, runB, eff, vec, res], fun y _ _ => by simp [hs0, runB, eff],
    fun x a b _ _ _ _ _ => hN0 x a b⟩
  obtain ⟨s1, t1, e1, ⟨_, _, hv1, hR1, hN1⟩, ht1⟩ := for_rule O 2 3 16 10 redBody 0 cnt
    (m * 28 + 19) Inv
    (fun j u h => by rw [h.2.2.2.2 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), h.2.2.2.2 3 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), hL.z0, hL.z1]; omega)
    (fun j u h => by rw [h.1]; simp)
    (fun j u h => by rw [h.2.2.2.2 10 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), h10]; simp)
    (fun j u hj ⟨h16, h17, hvu, hRu, hNu⟩ => by
      have hLu : Lay w xs u := lay_of_fr w xs hL hRu hNu
      have hsl := slot_le (m := m) (k := k) (show j < m + k by omega)
      set Uj := UB m k + j * m with hUj
      have hUj8 : 8 ≤ Uj := by simp only [hUj, UB, Bb]; omega
      have hR8 : 8 ≤ R0 := by simp only [hR0, RRa, UB, Bb]; omega
      -- block 1
      have ea := exec_block O 2 3 [.nadd 21 9 2, .nadd 22 17 2] (by simp [Plain]) u
      set sa := runB O [.nadd 21 9 2, .nadd 22 17 2] u with hsa
      have aN : ∀ x, x ≠ 21 → x ≠ 22 → sa.N x = u.N x := fun x a b => by
        simp [hsa, runB, eff, Function.update_apply, a, b]
      have aR : sa.R = u.R := by simp [hsa, runB, eff]
      have a21 : sa.N 21 = R0 := by simp [hsa, runB, eff, hLu.rr, hLu.z0, hR0]
      have a22 : sa.N 22 = Uj := by simp [hsa, runB, eff, h17, hLu.z0]
      -- dot 1
      obtain ⟨sb, tb, eb, b2, bR, bN, htb⟩ := dot_spec O sa (by rw [aN 2 (by omega) (by omega), hLu.z0])
        (by rw [aN 3 (by omega) (by omega), hLu.z1]) (by rw [aN 4 (by omega) (by omega), hLu.hm])
        R0 Uj a21 a22 hR8 hUj8
      -- block 2
      have ec := exec_block O 2 3 [.radd 3 2 0, .nadd 21 17 2] (by simp [Plain]) sb
      set sc := runB O [.radd 3 2 0, .nadd 21 17 2] sb with hsc
      have cN : ∀ x, x ≠ 21 → sc.N x = sb.N x := fun x a => by
        simp [hsc, runB, eff, Function.update_apply, a]
      have cR : ∀ y, y ≠ 3 → sc.R y = sb.R y := fun y a => by
        simp [hsc, runB, eff, Function.update_apply, a]
      have c3 : sc.R 3 = sb.R 2 := by
        simp [hsc, runB, eff, bR 0 (by omega) (by omega) (by omega), aR, hLu.r0]
      have c21 : sc.N 21 = Uj := by
        simp [hsc, runB, eff, bN 17 (by omega) (by omega) (by omega), aN 17 (by omega) (by omega), h17,
          bN 2 (by omega) (by omega) (by omega), aN 2 (by omega) (by omega), hLu.z0]
      have c22 : sc.N 22 = Uj := by
        rw [cN 22 (by omega), bN 22 (by omega) (by omega) (by omega), a22]
      have cNu : ∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → sc.N x = u.N x := fun x a b c d f => by
        rw [cN x d, bN x a b c, aN x d f]
      -- dot 2
      obtain ⟨sd, td, ed, d2, dR, dN, htd⟩ := dot_spec O sc
        (by rw [cNu 2 (by omega) (by omega) (by omega) (by omega) (by omega), hLu.z0])
        (by rw [cNu 3 (by omega) (by omega) (by omega) (by omega) (by omega), hLu.z1])
        (by rw [cNu 4 (by omega) (by omega) (by omega) (by omega) (by omega), hLu.hm])
        Uj Uj c21 c22 hUj8 hUj8
      -- block 3
      have ee := exec_block O 2 3 [.rdiv 5 3 2, .nadd 21 9 2] (by simp [Plain]) sd
      set se := runB O [.rdiv 5 3 2, .nadd 21 9 2] sd with hse
      have eN : ∀ x, x ≠ 21 → se.N x = sd.N x := fun x a => by
        simp [hse, runB, eff, Function.update_apply, a]
      have eR : ∀ y, y ≠ 5 → se.R y = sd.R y := fun y a => by
        simp [hse, runB, eff, Function.update_apply, a]
      have e5 : se.R 5 = sd.R 3 / sd.R 2 := by simp [hse, runB, eff]
      have e21 : se.N 21 = R0 := by
        simp [hse, runB, eff, dN 9 (by omega) (by omega) (by omega), cNu 9 (by omega) (by omega)
          (by omega) (by omega) (by omega), hLu.rr, hR0, dN 2 (by omega) (by omega) (by omega),
          cNu 2 (by omega) (by omega) (by omega) (by omega) (by omega), hLu.z0]
      have e22 : se.N 22 = Uj := by rw [eN 22 (by omega), dN 22 (by omega) (by omega) (by omega), c22]
      have eNu : ∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → se.N x = u.N x := fun x a b c d f => by
        rw [eN x d, dN x a b c, cNu x a b c d f]
      -- axpy
      obtain ⟨sf, tf, ef, fv, fR, fN, htf⟩ := axpy_spec O se
        (by rw [eNu 2 (by omega) (by omega) (by omega) (by omega) (by omega), hLu.z0])
        (by rw [eNu 3 (by omega) (by omega) (by omega) (by omega) (by omega), hLu.z1])
        (by rw [eNu 4 (by omega) (by omega) (by omega) (by omega) (by omega), hLu.hm])
        R0 Uj e21 e22 hR8 hUj8 (Or.inr (by simp only [hR0]; omega))
      -- block 4
      have eg := exec_block O 2 3 [.nadd 16 16 3, .nadd 17 17 4] (by simp [Plain]) sf
      set sg := runB O [.nadd 16 16 3, .nadd 17 17 4] sf with hsg
      have gN : ∀ x, x ≠ 16 → x ≠ 17 → sg.N x = sf.N x := fun x a b => by
        simp [hsg, runB, eff, Function.update_apply, a, b]
      have gR : sg.R = sf.R := by simp [hsg, runB, eff]
      have fNu : ∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → sf.N x = u.N x :=
        fun x a b c d f => by rw [fN x a b c, eNu x a b c d f]
      -- real values in terms of u
      have hUu : ∀ t < m, se.R (Uj + t) = u.R (Uj + t) := fun t ht => by
        rw [eR _ (by omega), dR _ (by omega) (by omega) (by omega), cR _ (by omega),
          bR _ (by omega) (by omega) (by omega), aR]
      have hRRu : ∀ t < m, se.R (R0 + t) = u.R (R0 + t) := fun t ht => by
        rw [eR _ (by omega), dR _ (by omega) (by omega) (by omega), cR _ (by omega),
          bR _ (by omega) (by omega) (by omega), aR]
      have vU : vec m u Uj = Uf m k s j := by
        funext t; simp only [vec, Uf]
        exact hRu _ (by omega) (Or.inl (by have := t.2; omega))
      have hc : se.R 5 = (vec m u R0 ⬝ᵥ vec m u Uj) / (vec m u Uj ⬝ᵥ vec m u Uj) := by
        rw [e5, d2, dR 3 (by omega) (by omega) (by omega), c3, b2]
        have v1 : vec m sa R0 = vec m u R0 := by funext t; simp [vec, aR]
        have v2 : vec m sa Uj = vec m u Uj := by funext t; simp [vec, aR]
        have v3 : vec m sc Uj = vec m u Uj := by
          funext t; simp only [vec]
          rw [cR _ (by omega), bR _ (by omega) (by omega) (by omega), aR]
        rw [v1, v2, v3]
      refine ⟨sg, _, exec_seqs7 ea eb ec ed ee ef eg, ⟨?_, ?_, ?_, fun y hy1 hy2 => ?_,
        fun x a b c d f g h => ?_⟩, ?_⟩
      · simp [hsg, runB, eff, fNu 16 (by omega) (by omega) (by omega) (by omega) (by omega), h16,
          fNu 3 (by omega) (by omega) (by omega) (by omega) (by omega), hLu.z1]
      · simp [hsg, runB, eff, Function.update_apply,
          fNu 17 (by omega) (by omega) (by omega) (by omega) (by omega), h17,
          fNu 4 (by omega) (by omega) (by omega) (by omega) (by omega), hLu.hm, hUj]; ring
      · funext t
        simp only [vec, gR]
        rw [fv t t.2, hRRu t t.2, hUu t t.2, hc]
        have q1 : u.R (R0 + t) = vec m u R0 t := rfl
        have q2 : u.R (Uj + t) = vec m u Uj t := rfl
        rw [q1, q2, hvu, vU]
        simp [res]
      · rw [gR]
        have h5 : y ≠ 5 := by omega
        rw [fR y (by omega) (by omega) hy2, eR y h5, dR y (by omega) (by omega) (by omega),
          cR y (by omega), bR y (by omega) (by omega) (by omega), aR, hRu y hy1 hy2]
      · rw [gN x a b, fNu x c d f g h, hNu x a b c d f g h]
      · simp at htb htd htf ⊢; omega) 0 s0 (by omega) hI0
  refine ⟨s1, _, exec_seqs2 e0 e1, lay_of_fr w xs hL hR1 hN1, hv1, hR1, hN1, ?_⟩
  simp at ht1 ⊢; nlinarith

end IC33P

end

-- ===== Solutions/IC33V4.lean =====
section

set_option autoImplicit false

namespace IC33P
open IdentifyControl ICRAM Code IC61P Matrix IC33

variable {m k : ℕ} (w : Fin m → ℝ) (xs : Fin (k + 1) → Fin m → ℝ)

theorem append_spec (O : Oracle) (s : Mem) (hL : Lay w xs s) (cnt : ℕ) (h10 : s.N 10 = cnt)
    (h11 : s.N 11 = UB m k + cnt * m) (hcnt : cnt < m + k) :
    ∃ s' t, Exec O 2 3 appendC s s' t ∧ Lay w xs s' ∧ s'.N 10 = cnt + 1 ∧
      s'.N 11 = UB m k + (cnt + 1) * m ∧
      (∀ j < cnt, Uf m k s' j = Uf m k s j) ∧ Uf m k s' cnt = vec m s (RRa m k) ∧
      (∀ y, y ≠ 6 → (y < UB m k ∨ RRa m k ≤ y) → s'.R y = s.R y) ∧
      (∀ x, x ≠ 10 → x ≠ 11 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → s'.N x = s.N x) ∧
      t ≤ m * 7 + 7 := by
  set A := UB m k + cnt * m with hA
  have hsl := slot_le (m := m) (k := k) hcnt
  have e0 := exec_block O 2 3 [.nadd 21 11 2, .nadd 22 9 2] (by simp [Plain]) s
  set s0 := runB O [.nadd 21 11 2, .nadd 22 9 2] s with hs0
  have hN0 : ∀ x, x ≠ 21 → x ≠ 22 → s0.N x = s.N x := fun x a b => by
    simp [hs0, runB, eff, Function.update_apply, a, b]
  have hR0 : s0.R = s.R := by simp [hs0, runB, eff]
  have a21 : s0.N 21 = A := by simp [hs0, runB, eff, h11, hL.z0, hA]
  have a22 : s0.N 22 = RRa m k := by simp [hs0, runB, eff, hL.rr, hL.z0]
  have hA8 : 8 ≤ A := by simp only [hA, UB, Bb]; omega
  have hR8 : 8 ≤ RRa m k := by simp only [RRa, UB, Bb]; omega
  obtain ⟨s1, t1, e1, v1, R1, N1, ht1⟩ := copy_spec O s0 (by rw [hN0 2 (by omega) (by omega), hL.z0])
    (by rw [hN0 3 (by omega) (by omega), hL.z1]) (by rw [hN0 4 (by omega) (by omega), hL.hm])
    A (RRa m k) a21 a22 hA8 hR8 (Or.inl hsl)
  have e2 := exec_block O 2 3 [.nadd 10 10 3, .nadd 11 11 4] (by simp [Plain]) s1
  set s2 := runB O [.nadd 10 10 3, .nadd 11 11 4] s1 with hs2
  have hN2 : ∀ x, x ≠ 10 → x ≠ 11 → s2.N x = s1.N x := fun x a b => by
    simp [hs2, runB, eff, Function.update_apply, a, b]
  have hR2 : s2.R = s1.R := by simp [hs2, runB, eff]
  have N1s : ∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → s1.N x = s.N x :=
    fun x a b c d e => by rw [N1 x a b c, hN0 x d e]
  have Rs : ∀ y, y ≠ 6 → (y < A ∨ A + m ≤ y) → s2.R y = s.R y := fun y a b => by
    rw [hR2, R1 y a b, hR0]
  have hUA : UB m k ≤ A := by simp only [hA]; omega
  have q10 : s2.N 10 = s1.N 10 + s1.N 3 := by simp [hs2, runB, eff]
  have q11 : s2.N 11 = s1.N 11 + s1.N 4 := by simp [hs2, runB, eff, Function.update_apply]
  refine ⟨s2, _, exec_seqs3 e0 e1 e2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine lay_keep3 w xs hL (fun x hx => ?_) (fun y hy => ?_)
    · unfold LayN at hx
      rw [hN2 x (by omega) (by omega), N1s x (by omega) (by omega) (by omega) (by omega) (by omega)]
    · have h1 : 16 ≤ Bb m k := by simp only [Bb]; omega
      exact Rs y (by omega) (Or.inl (by simp only [UB] at hUA; omega))
  · rw [q10, N1s 10 (by omega) (by omega) (by omega) (by omega) (by omega), h10,
      N1s 3 (by omega) (by omega) (by omega) (by omega) (by omega), hL.z1]
  · rw [q11, N1s 11 (by omega) (by omega) (by omega) (by omega) (by omega), h11,
      N1s 4 (by omega) (by omega) (by omega) (by omega) (by omega), hL.hm]; ring
  · intro j hj
    funext t
    simp only [Uf, vec]
    have : j * m + t < cnt * m := by
      have := Nat.mul_le_mul_right m (show j + 1 ≤ cnt by omega); rw [Nat.add_mul, one_mul] at this
      have := t.2; omega
    exact Rs _ (by simp only [UB, Bb]; omega) (Or.inl (by simp only [hA]; omega))
  · funext t
    simp only [Uf, vec]
    rw [hR2, v1 t t.2, hR0]
  · intro y hy1 hy2
    exact Rs y hy1 (by omega)
  · intro x a b c d f g h
    rw [hN2 x a b, N1s x c d f g h]
  · simp at ht1 ⊢; omega

/-- the Gram–Schmidt state: `cnt` orthogonal nonzero vectors spanning `V` -/
structure GS (s : Mem) (cnt : ℕ) (V : Submodule ℝ (Fin m → ℝ)) : Prop where
  lay : Lay w xs s
  c10 : s.N 10 = cnt
  c11 : s.N 11 = UB m k + cnt * m
  orth : OrthoNZ (Uf m k s) cnt
  sp : spanU (Uf m k s) cnt = V

theorem rt_spec (O : Oracle) (s : Mem) (cnt : ℕ) (V : Submodule ℝ (Fin m → ℝ))
    (hG : GS w xs s cnt V) (hcnt : cnt ≤ m + k) :
    ∃ s1 t1 s2 t2, Exec O 2 3 reduceC s s1 t1 ∧ Exec O 2 3 testC s1 s2 t2 ∧
      GS w xs s2 cnt V ∧
      ((s2.N 23 = 0 ∧ vec m s (RRa m k) ∈ V) ∨
       (s2.N 23 = 1 ∧ vec m s (RRa m k) ∉ V ∧
        vec m s2 (RRa m k) = res (Uf m k s2) (vec m s (RRa m k)) cnt)) ∧
      RFr m k s s2 ∧
      (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 →
        s2.N x = s.N x) ∧
      t1 + t2 ≤ cnt * (m * 28 + 21) + m * 10 + 8 := by
  have hL := hG.lay
  obtain ⟨s1, t1, e1, hL1, hv1, hR1, hN1, ht1⟩ := reduce_spec w xs O s hL cnt hG.c10 hcnt
  have hR8 : 8 ≤ RRa m k := by simp only [RRa, UB, Bb]; omega
  obtain ⟨s2, t2, e2, f01, fiff, R2, N2, ht2⟩ := test_spec O s1 hL1.z0 hL1.z1 hL1.hm hL1.r0
    (RRa m k) hL1.rr hR8
  have hRF : RFr m k s s2 := fun y hy1 hy2 => by
    rw [R2 y (by omega), hR1 y hy1 hy2]
  have hNF : ∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 →
      s2.N x = s.N x := fun x a b c d f g h i => by
    rw [N2 x c d i, hN1 x a b c d f g h]
  have hUf : ∀ j < cnt, Uf m k s2 j = Uf m k s j :=
    uf_congr cnt hcnt (fun y hy1 hy2 => hRF y (Or.inr (by simp only [UB, Bb] at hy1; omega))
      (Or.inl hy2))
  have hL2 : Lay w xs s2 := lay_keep3 w xs hL (fun x hx => by
      unfold LayN at hx
      exact hNF x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega))
    (fun y hy => by
      have h1 : 16 ≤ Bb m k := by simp only [Bb]; omega
      have h2 : Bb m k + Tn m k ≤ RRa m k := by simp only [RRa, UB]; omega
      exact hRF y (by omega) (Or.inl (by omega)))
  have hG2 : GS w xs s2 cnt V := ⟨hL2,
    by rw [hNF 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), hG.c10],
    by rw [hNF 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), hG.c11],
    ortho_congr hUf hG.orth, by rw [spanU_congr hUf, hG.sp]⟩
  have hv2 : vec m s2 (RRa m k) = vec m s1 (RRa m k) := by
    funext t; simp only [vec]; exact R2 _ (by omega)
  have key : vec m s (RRa m k) ∈ V ↔ s2.N 23 = 0 := by
    rw [← hG.sp, res_zero_iff _ cnt hG.orth, fiff, ← hv1]
  refine ⟨s1, t1, s2, t2, e1, e2, hG2, ?_, hRF, hNF, by nlinarith⟩
  rcases f01 with h | h
  · exact Or.inl ⟨h, key.2 h⟩
  · exact Or.inr ⟨h, fun hm => by rw [key.1 hm] at h; exact absurd h (by omega),
    by rw [hv2, hv1, res_congr _ cnt hUf]⟩

theorem app_gs (O : Oracle) (s : Mem) (cnt : ℕ) (V : Submodule ℝ (Fin m → ℝ))
    (hG : GS w xs s cnt V) (hcnt : cnt < m + k) (v : Fin m → ℝ) (hv : v ∉ V)
    (hres : vec m s (RRa m k) = res (Uf m k s) v cnt) :
    ∃ s' t, Exec O 2 3 appendC s s' t ∧ GS w xs s' (cnt + 1) (V ⊔ Submodule.span ℝ {v}) ∧
      (∀ y, y ≠ 6 → (y < UB m k ∨ RRa m k ≤ y) → s'.R y = s.R y) ∧
      (∀ x, x ≠ 10 → x ≠ 11 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → s'.N x = s.N x) ∧
      t ≤ m * 7 + 7 := by
  obtain ⟨s', t, e, hL', h10, h11, hUf, hUc, hR, hN, ht⟩ :=
    append_spec w xs O s hG.lay cnt hG.c10 hG.c11 hcnt
  have hne : res (Uf m k s) v cnt ≠ 0 := by
    intro h0
    exact hv (hG.sp ▸ (res_zero_iff _ cnt hG.orth v).2 h0)
  obtain ⟨ho, hsp⟩ := (gs_step (Uf m k s) cnt hG.orth v).2 hne
  have hag : ∀ i < cnt + 1, Uf m k s' i = app (Uf m k s) cnt (res (Uf m k s) v cnt) i := by
    intro i hi
    by_cases h : i = cnt
    · subst h; simp [app, hUc, hres]
    · simp only [app, h, if_false]; exact hUf i (by omega)
  refine ⟨s', t, e, ⟨hL', h10, h11, ortho_congr (fun i hi => hag i hi) ho, ?_⟩, hR, hN, ht⟩
  rw [spanU_congr hag, hsp, hG.sp]

end IC33P

end

-- ===== Solutions/IC33M.lean =====
section

set_option autoImplicit false

namespace IC33
open IdentifyControl CombOpt.MatroidPolytope

/-! ### Greedy invariant (generic) -/

section Greedy
variable {α : Type} [Fintype α] [DecidableEq α] (I : Finset α → Prop) (c : α → ℝ)

structure GInvA (P J : Finset α) : Prop where
  reach : Relation.ReflTransGen (GreedyStep I c) ∅ J
  indep : I J
  sub : J ⊆ P
  rej : ∀ f ∈ P, f ∉ J → 0 < c f → ¬ I (insert f J)

lemma ginv_empty (h0 : I ∅) : GInvA I c ∅ ∅ :=
  ⟨Relation.ReflTransGen.refl, h0, le_refl _, fun f hf => absurd hf (by simp)⟩

lemma ginv_add (hdown : ∀ A B : Finset α, A ⊆ B → I B → I A) {P J : Finset α} (h : GInvA I c P J)
    {e : α} (heP : e ∉ P) (hmax : ∀ f, f ∉ P → c f ≤ c e) (hpos : 0 < c e) (hI : I (insert e J)) :
    GInvA I c (insert e P) (insert e J) := by
  have heJ : e ∉ J := fun h' => heP (h.sub h')
  refine ⟨h.reach.tail ⟨e, heJ, hpos, hI, fun f hfJ hfp hfI => ?_, rfl⟩, hI,
    Finset.insert_subset_insert e h.sub, fun f hf hfJ hfp hfI => ?_⟩
  · by_cases hfP : f ∈ P
    · exact absurd hfI (h.rej f hfP hfJ hfp)
    · exact hmax f hfP
  · rw [Finset.mem_insert] at hf hfJ
    push_neg at hfJ
    rcases hf with rfl | hf
    · exact hfJ.1 rfl
    · apply h.rej f hf hfJ.2 hfp
      exact hdown _ _ (Finset.insert_subset_insert f (Finset.subset_insert e J)) hfI

lemma ginv_skip (hdown : ∀ A B : Finset α, A ⊆ B → I B → I A) {P J : Finset α} (h : GInvA I c P J)
    {e : α} (heP : e ∉ P) (hrej : 0 < c e → ¬ I (insert e J)) : GInvA I c (insert e P) J := by
  refine ⟨h.reach, h.indep, h.sub.trans (Finset.subset_insert e P), fun f hf hfJ hfp => ?_⟩
  rw [Finset.mem_insert] at hf
  rcases hf with rfl | hf
  · exact hrej hfp
  · exact h.rej f hf hfJ hfp

lemma ginv_final {J : Finset α} (h : GInvA I c Finset.univ J) : IsGreedyOutput I c J :=
  ⟨h.reach, fun ⟨e, he, hp, hI⟩ => h.rej e (Finset.mem_univ e) he hp hI⟩

end Greedy

/-! ### The matroid `A_X` -/

section AX
variable {m k : ℕ} (xs : Fin (k + 1) → Fin m → ℝ)

def Dv : Fin k → Fin m → ℝ := fun i => xs i.succ - xs 0

noncomputable def nu : Fin k ⊕ Fin m → Fin m → ℝ := Sum.elim (Dv xs) (fun e => Pi.single e 1)

def Sj (J : Finset (Fin m)) : Set (Fin k ⊕ Fin m) := Set.range Sum.inl ∪ Sum.inr '' (J : Set (Fin m))

lemma inax_iff (J : Finset (Fin m)) : InAX xs J ↔ LinearIndepOn ℝ (nu xs) (Sj (k := k) J) := by
  unfold InAX
  set g : Fin k ⊕ J → Fin k ⊕ Fin m := Sum.map id Subtype.val with hg
  have ginj : Function.Injective g := Sum.map_injective.2 ⟨Function.injective_id, Subtype.val_injective⟩
  have hr : Set.range g = Sj J := by
    ext x; rcases x with i | e
    · simp [hg, Sj]
    · simp [hg, Sj]
  have e1 := linearIndependent_equiv' (R := ℝ) ((Equiv.ofInjective g ginj).trans (Equiv.setCongr hr))
    (f := fun x : Sj (k := k) J => nu xs x.1)
    (g := Sum.elim (fun i : Fin k => xs i.succ - xs 0) (fun e : J => (Pi.single (e : Fin m) (1 : ℝ))))
    (by funext x; rcases x with i | e <;> rfl)
  exact e1

lemma sj_insert (J : Finset (Fin m)) (e : Fin m) : Sj (k := k) (insert e J) = insert (Sum.inr e) (Sj J) := by
  ext x; rcases x with i | f
  · simp [Sj]
  · simp [Sj]

lemma inr_nmem (J : Finset (Fin m)) (e : Fin m) (he : e ∉ J) : (Sum.inr e : Fin k ⊕ Fin m) ∉ Sj J := by
  simp [Sj, he]

lemma inax_insert (J : Finset (Fin m)) (hJ : InAX xs J) (e : Fin m) (he : e ∉ J) :
    InAX xs (insert e J) ↔ (Pi.single e 1 : Fin m → ℝ) ∉ Submodule.span ℝ (nu xs '' Sj (k := k) J) := by
  rw [inax_iff] at hJ
  rw [inax_iff, sj_insert, linearIndepOn_insert (inr_nmem J e he)]
  exact ⟨fun h => h.2, fun h => ⟨hJ, h⟩⟩

lemma inax_mono {A B : Finset (Fin m)} (h : A ⊆ B) (hB : InAX xs B) : InAX xs A := by
  rw [inax_iff] at hB ⊢
  exact hB.mono (Set.union_subset_union_right _ (Set.image_mono (by exact_mod_cast h)))

lemma dv_indep (h : AffineIndependent ℝ xs) : LinearIndependent ℝ (Dv xs) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ xs 0] at h
  let e : Fin k ≃ {x : Fin (k + 1) // x ≠ 0} :=
    ⟨fun i => ⟨i.succ, Fin.succ_ne_zero i⟩, fun x => x.1.pred x.2, fun i => by simp,
      fun x => by simp⟩
  exact (linearIndependent_equiv' (R := ℝ) e (f := fun i : {x // x ≠ (0 : Fin (k + 1))} => xs i -ᵥ xs 0)
    (g := Dv xs) (by funext i; simp [e, Dv, vsub_eq_sub])).2 h

lemma inax_empty (h : AffineIndependent ℝ xs) : InAX xs ∅ := by
  rw [inax_iff]
  have : Sj (k := k) (∅ : Finset (Fin m)) = Set.range Sum.inl := by simp [Sj]
  rw [this]
  have hd := dv_indep xs h
  rw [← linearIndependent_comp_subtype_iff]
  have e1 := linearIndependent_equiv' (R := ℝ) (Equiv.ofInjective (Sum.inl : Fin k → Fin k ⊕ Fin m) Sum.inl_injective)
    (f := (nu xs) ∘ Subtype.val) (g := Dv xs) (by funext i; rfl)
  exact e1.1 hd

lemma range_fam (J : Finset (Fin m)) :
    Set.range (Sum.elim (fun i : Fin k => xs i.succ - xs 0) (fun e : J => (Pi.single (e : Fin m) (1 : ℝ)))) =
      nu xs '' Sj J := by
  ext v; constructor
  · rintro ⟨x, rfl⟩; rcases x with i | e
    · exact ⟨Sum.inl i, Or.inl ⟨i, rfl⟩, rfl⟩
    · exact ⟨Sum.inr e, Or.inr ⟨e, e.2, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rcases hx with ⟨i, rfl⟩ | ⟨e, he, rfl⟩
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr ⟨e, he⟩, rfl⟩

lemma finrank_J (J : Finset (Fin m)) (hJ : InAX xs J) :
    Module.finrank ℝ (Submodule.span ℝ (nu xs '' Sj (k := k) J)) = k + J.card := by
  rw [← range_fam, finrank_span_eq_card hJ]
  simp

theorem isMatroid_AX (h : AffineIndependent ℝ xs) : IsMatroid (InAX xs) := by
  refine ⟨⟨inax_empty xs h, fun A B hAB hB => inax_mono xs hAB hB⟩, fun A J₁ J₂ h1 h2 => ?_⟩
  have key : ∀ J, IsBasisOf (InAX xs) A J →
      Submodule.span ℝ (nu xs '' Sj (k := k) J) = Submodule.span ℝ (nu xs '' Sj (k := k) A) := by
    intro J ⟨hJA, hJ, hmax⟩
    apply le_antisymm
    · exact Submodule.span_mono (Set.image_mono (Set.union_subset_union_right _
        (Set.image_mono (by exact_mod_cast hJA))))
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rcases hx with ⟨i, rfl⟩ | ⟨e, he, rfl⟩
      · exact Submodule.subset_span ⟨Sum.inl i, Or.inl ⟨i, rfl⟩, rfl⟩
      · by_cases heJ : e ∈ J
        · exact Submodule.subset_span ⟨Sum.inr e, Or.inr ⟨e, heJ, rfl⟩, rfl⟩
        · have hn : ¬ InAX xs (insert e J) := by
            intro hi
            have := hmax (insert e J) (Finset.subset_insert e J)
              (Finset.insert_subset (by exact_mod_cast he) hJA) hi
            exact heJ (this ▸ Finset.mem_insert_self e J)
          rw [inax_insert xs J hJ e heJ, not_not] at hn
          exact hn
  have f1 := finrank_J xs J₁ h1.2.1
  have f2 := finrank_J xs J₂ h2.2.1
  rw [key J₁ h1] at f1
  rw [key J₂ h2] at f2
  omega

end AX

end IC33

end

-- ===== Solutions/IC33V5.lean =====
section

set_option autoImplicit false

namespace IC33P
open IdentifyControl ICRAM Code IC61P Matrix IC33

variable {m k : ℕ} (w : Fin m → ℝ) (xs : Fin (k + 1) → Fin m → ℝ)

lemma ex6 {O : Oracle} {a b : ℕ} {c1 c2 c3 c4 c5 c6 : Code} {s s1 s2 s3 s4 s5 s6 : Mem}
    {t1 t2 t3 t4 t5 t6 : ℕ} (h1 : Exec O a b c1 s s1 t1) (h2 : Exec O a b c2 s1 s2 t2)
    (h3 : Exec O a b c3 s2 s3 t3) (h4 : Exec O a b c4 s3 s4 t4) (h5 : Exec O a b c5 s4 s5 t5)
    (h6 : Exec O a b c6 s5 s6 t6) :
    Exec O a b (seqs [c1, c2, c3, c4, c5, c6]) s s6 (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + 0)))))) :=
  exec_seq' h1 (exec_seq' h2 (exec_seq' h3 (exec_seq' h4 (exec_seq' h5 (exec_seq' h6 (Exec.skip _))))))

lemma gs_keep {s s' : Mem} {cnt : ℕ} {V : Submodule ℝ (Fin m → ℝ)} (hG : GS w xs s cnt V)
    (hcnt : cnt ≤ m + k)
    (hN : ∀ x, (LayN x ∨ x = 10 ∨ x = 11) → s'.N x = s.N x)
    (hR : ∀ y, (y ≤ 1 ∨ (Bb m k ≤ y ∧ y < RRa m k)) → s'.R y = s.R y) : GS w xs s' cnt V := by
  have h1 : Bb m k ≤ UB m k := by simp only [UB]; omega
  have h2 : Bb m k + Tn m k ≤ RRa m k := by simp only [RRa, UB]; omega
  have hUf : ∀ j < cnt, Uf m k s' j = Uf m k s j :=
    uf_congr cnt hcnt (fun y hy1 hy2 => hR y (Or.inr ⟨by omega, hy2⟩))
  exact ⟨lay_keep3 w xs hG.lay (fun x hx => hN x (Or.inl hx)) (fun y hy => hR y (by omega)),
    by rw [hN 10 (by simp), hG.c10], by rw [hN 11 (by simp), hG.c11], ortho_congr hUf hG.orth,
    by rw [spanU_congr hUf, hG.sp]⟩

/-- the span of the first `j` difference vectors -/
noncomputable def Vd (j : ℕ) : Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ (Dv xs '' {i : Fin k | i.val < j})

lemma vd_succ (j : ℕ) (hj : j < k) :
    Vd xs (j + 1) = Vd xs j ⊔ Submodule.span ℝ {Dv xs ⟨j, hj⟩} := by
  have : {i : Fin k | i.val < j + 1} = insert ⟨j, hj⟩ {i : Fin k | i.val < j} := by
    ext i; simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Fin.ext_iff]; omega
  rw [Vd, Vd, this, Set.image_insert_eq, Submodule.span_insert, sup_comm]

lemma vd_k : Vd xs k = Submodule.span ℝ (Set.range (Dv xs)) := by
  rw [Vd]
  congr 1
  ext v; simp

structure DI (j : ℕ) (u : Mem) : Prop where
  n14 : u.N 14 = j
  n13 : u.N 13 = Bb m k + m + (j + 1) * m
  gs : ∃ cnt, cnt ≤ j ∧ GS w xs u cnt (Vd xs j)
  hi : ∀ x, 40 ≤ x → u.N x = 0

theorem dbody_spec (O : Oracle) (j : ℕ) (u : Mem) (hj : j < k) (hI : DI w xs j u) :
    ∃ u' t, Exec O 2 3 dBody u u' t ∧ DI w xs (j + 1) u' ∧
      t ≤ (m + k) * (m * 28 + 21) + m * 27 + 32 := by
  obtain ⟨cnt, hcj, hG⟩ := hI.gs
  have hL := hG.lay
  have hcnt : cnt ≤ m + k := by omega
  have hTR : Bb m k + Tn m k ≤ RRa m k := by simp only [RRa, UB]; omega
  have hB16 : 16 ≤ Bb m k := by simp only [Bb]; omega
  -- block 1
  have ea := exec_block O 2 3 [.nadd 21 9 2, .nadd 22 13 2] (by simp [Plain]) u
  set sa := runB O [.nadd 21 9 2, .nadd 22 13 2] u with hsa
  have aN : ∀ x, x ≠ 21 → x ≠ 22 → sa.N x = u.N x := fun x a b => by
    simp [hsa, runB, eff, Function.update_apply, a, b]
  have aR : sa.R = u.R := by simp [hsa, runB, eff]
  have a21 : sa.N 21 = RRa m k := by simp [hsa, runB, eff, hL.rr, hL.z0]
  set B := Bb m k + m + (j + 1) * m with hB
  have a22 : sa.N 22 = B := by simp [hsa, runB, eff, hI.n13, hL.z0, hB]
  have a12 : sa.N 12 = Bb m k + m := by rw [aN 12 (by omega) (by omega), hL.x0]
  have hBk : B + m ≤ Bb m k + Tn m k := by
    have := Nat.mul_le_mul_right m (show j + 2 ≤ k + 1 by omega)
    simp only [hB, Tn]; rw [show (j + 2) * m = (j + 1) * m + m by ring] at this; omega
  obtain ⟨sb, tb, eb, bv, bR, bN, htb⟩ := diff_spec O sa (by rw [aN 2 (by omega) (by omega), hL.z0])
    (by rw [aN 3 (by omega) (by omega), hL.z1]) (by rw [aN 4 (by omega) (by omega), hL.hm])
    (RRa m k) B (Bb m k + m) a21 a22 a12 (by omega) (by omega) (by omega) (Or.inr (by omega))
    (Or.inr (by omega))
  have hv : vec m sb (RRa m k) = Dv xs ⟨j, hj⟩ := by
    funext t
    simp only [vec, Dv, Pi.sub_apply]
    rw [bv t t.2, aR]
    have h1 := hL.xv (j + 1) (by omega) t t.2
    have h2 := hL.xv 0 (by omega) t t.2
    simp only [zero_mul, add_zero] at h2
    have e0 : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp)
    have e1 : (⟨j + 1, by omega⟩ : Fin (k + 1)) = Fin.succ ⟨j, hj⟩ := Fin.ext (by simp)
    rw [e0] at h2; rw [e1] at h1
    rw [hB, h1, h2]
  have bNu : ∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → sb.N x = u.N x :=
    fun x a b c d f => by rw [bN x a b c, aN x d f]
  have hGb : GS w xs sb cnt (Vd xs j) := gs_keep w xs hG hcnt
    (fun x hx => by unfold LayN at hx; exact bNu x (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun y hy => by rw [bR y (by omega) (by omega) (Or.inl (by omega)), aR])
  -- reduce and test
  obtain ⟨s1, t1, s2, t2, e1, e2, hG2, hfl, hRF2, hN2, ht12⟩ := rt_spec w xs O sb cnt _ hGb hcnt
  rw [hv] at hfl
  have hN2u : ∀ x, (x < 16 ∨ 23 < x) → s2.N x = u.N x := fun x hx => by
    rw [hN2 x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      bNu x (by omega) (by omega) (by omega) (by omega) (by omega)]
  -- conditional append
  have hcond : ∃ s3 t3 c', Exec O 2 3 (iteN 2 23 appendC skip) s2 s3 t3 ∧ c' ≤ cnt + 1 ∧
      GS w xs s3 c' (Vd xs (j + 1)) ∧
      (∀ x, (x < 10 ∨ (11 < x ∧ x < 16) ∨ 23 < x) → s3.N x = s2.N x) ∧ t3 ≤ m * 7 + 8 := by
    rw [vd_succ xs j hj]
    rcases hfl with ⟨h23, hmem⟩ | ⟨h23, hnm, hres⟩
    · refine ⟨s2, 2, cnt, Exec.iteN_f 2 23 appendC skip s2 s2 0
        (by rw [hG2.lay.z0, h23]; omega) (Exec.skip s2) (by rw [hG2.lay.z0, hG2.lay.z1]; omega),
        by omega, ?_, fun x _ => rfl, by omega⟩
      have : Vd xs j ⊔ Submodule.span ℝ {Dv xs ⟨j, hj⟩} = Vd xs j :=
        sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hmem)
      rw [this]; exact hG2
    · obtain ⟨s3, t3, e3, hG3, _, hN3, ht3⟩ := app_gs w xs O s2 cnt _ hG2 (by omega) _ hnm hres
      exact ⟨s3, t3 + 1, cnt + 1, Exec.iteN_t 2 23 appendC skip s2 s3 t3
        (by rw [hG2.lay.z0, h23]; omega) e3, le_rfl, hG3,
        fun x hx => hN3 x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        by omega⟩
  obtain ⟨s3, t3, c', e3, hc', hG3, hN3, ht3⟩ := hcond
  -- final block
  have ef := exec_block O 2 3 [.nadd 13 13 4, .nadd 14 14 3] (by simp [Plain]) s3
  set s4 := runB O [.nadd 13 13 4, .nadd 14 14 3] s3 with hs4
  have fN : ∀ x, x ≠ 13 → x ≠ 14 → s4.N x = s3.N x := fun x a b => by
    simp [hs4, runB, eff, Function.update_apply, a, b]
  have fR : s4.R = s3.R := by simp [hs4, runB, eff]
  have q13 : s4.N 13 = s3.N 13 + s3.N 4 := by simp [hs4, runB, eff, Function.update_apply]
  have q14 : s4.N 14 = s3.N 14 + s3.N 3 := by simp [hs4, runB, eff]
  have hN3u : ∀ x, (x < 10 ∨ (11 < x ∧ x < 16) ∨ 23 < x) → s3.N x = u.N x := fun x hx => by
    rw [hN3 x hx, hN2u x (by omega)]
  have hc'k : c' ≤ m + k := by omega
  refine ⟨s4, _, ex6 ea eb e1 e2 e3 ef, ⟨?_, ?_, ⟨c', by omega, ?_⟩, fun x hx => ?_⟩, ?_⟩
  · rw [q14, hN3u 14 (by omega), hN3u 3 (by omega), hI.n14, hL.z1]
  · rw [q13, hN3u 13 (by omega), hN3u 4 (by omega), hI.n13, hL.hm]; ring
  · exact gs_keep w xs hG3 hc'k (fun x hx => by
      rcases hx with hx | hx | hx
      · unfold LayN at hx; exact fN x (by omega) (by omega)
      · exact fN x (by omega) (by omega)
      · exact fN x (by omega) (by omega)) (fun y _ => by rw [fR])
  · rw [fN x (by omega) (by omega), hN3u x (by omega), hI.hi x hx]
  · simp at htb ht12 ht3 ⊢
    have : cnt * (m * 28 + 21) ≤ (m + k) * (m * 28 + 21) := Nat.mul_le_mul_right _ hcnt
    omega

end IC33P

end

-- ===== Solutions/IC33V6.lean =====
section

set_option autoImplicit false

namespace IC33P
open IdentifyControl ICRAM Code IC61P Matrix IC33

lemma flat_getD {m : ℕ} : ∀ (L : List (List ℝ)), (∀ l ∈ L, l.length = m) → ∀ i t, t < m →
    L.flatten.getD (i * m + t) 0 = (L.getD i []).getD t 0
  | [], _, i, t, _ => by simp
  | l :: L, h, i, t, ht => by
    have hl : l.length = m := h l (by simp)
    rcases i with _ | i
    · simp only [List.flatten_cons, zero_mul, zero_add]
      rw [List.getD_append _ _ _ _ (by omega)]
      simp
    · simp only [List.flatten_cons]
      rw [List.getD_append_right _ _ _ _ (by rw [hl]; nlinarith)]
      rw [show (i + 1) * m + t - l.length = i * m + t by rw [hl]; ring_nf; omega]
      rw [flat_getD L (fun l' hl' => h l' (by simp [hl'])) i t ht]
      simp

variable {m k : ℕ} (w : Fin m → ℝ) (xs : Fin (k + 1) → Fin m → ℝ)

/-- the initial memory -/
noncomputable def mem33 : Mem :=
  ⟨fun i => (basisInput w xs).2.getD i 0, fun i => (basisInput w xs).1.getD i 0⟩

lemma mem33_N0 : (mem33 w xs).N 0 = m := by simp [mem33, basisInput]
lemma mem33_N1 : (mem33 w xs).N 1 = k := by simp [mem33, basisInput]
lemma mem33_N (x : ℕ) (hx : 2 ≤ x) : (mem33 w xs).N x = 0 := by
  simp only [mem33, basisInput]
  rcases x with _ | _ | x
  · omega
  · omega
  · simp
lemma mem33_w (e : ℕ) (he : e < m) : (mem33 w xs).R e = w ⟨e, he⟩ := by
  simp only [mem33, basisInput, vecList]
  rw [List.getD_append _ _ _ _ (by simp [he])]
  simp [he]
lemma mem33_x (i : ℕ) (hi : i < k + 1) (t : ℕ) (ht : t < m) :
    (mem33 w xs).R (m + i * m + t) = xs ⟨i, hi⟩ ⟨t, ht⟩ := by
  simp only [mem33, basisInput]
  rw [List.getD_append_right _ _ _ _ (by simp [vecList]; omega), show m + i * m + t - (vecList w).length =
    i * m + t by simp [vecList]; omega]
  rw [flat_getD _ (fun l hl => by
    simp only [List.mem_ofFn] at hl; obtain ⟨j, rfl⟩ := hl; simp [vecList]) i t ht]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, vecList, hi, ht, dite_true,
    Option.getD_some]

lemma ex7' {O : Oracle} {a b : ℕ} {c1 c2 c3 c4 c5 c6 c7 : Code} {s s1 s2 s3 s4 s5 s6 s7 : Mem}
    {t1 t2 t3 t4 t5 t6 t7 : ℕ} (h1 : Exec O a b c1 s s1 t1) (h2 : Exec O a b c2 s1 s2 t2)
    (h3 : Exec O a b c3 s2 s3 t3) (h4 : Exec O a b c4 s3 s4 t4) (h5 : Exec O a b c5 s4 s5 t5)
    (h6 : Exec O a b c6 s5 s6 t6) (h7 : Exec O a b c7 s6 s7 t7) :
    Exec O a b (seqs [c1, c2, c3, c4, c5, c6, c7]) s s7
      (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + 0))))))) := exec_seqs7 h1 h2 h3 h4 h5 h6 h7

lemma body_c (O : Oracle) (s : Mem) :
    let s' := runB O [.nadd 19 6 14, .rload 0 14, .rstore 19 0, .nadd 14 14 3] s
    s'.N 14 = s.N 14 + s.N 3 ∧ (∀ x, x ≠ 14 → x ≠ 19 → s'.N x = s.N x) ∧
      s'.R (s.N 6 + s.N 14) = s.R (s.N 14) ∧
      (∀ y, y ≠ 0 → y ≠ s.N 6 + s.N 14 → s'.R y = s.R y) := by
  refine ⟨by simp [runB, eff, Function.update_apply], fun x a b => by
    simp [runB, eff, Function.update_apply, a, b], by simp [runB, eff, Function.update_apply], ?_⟩
  intro y a b
  simp [runB, eff, Function.update_apply, a, b]

theorem pro33_spec (O : Oracle) : ∃ s' t, Exec O 2 3 pro (mem33 w xs) s' t ∧ DI w xs 0 s' ∧
    t ≤ 6 * Tn m k + 8 * k + 4 * m + 50 := by
  set s0 := mem33 w xs with hs0
  have h0 : s0.N 0 = m := mem33_N0 w xs
  have h1 : s0.N 1 = k := mem33_N1 w xs
  have hz : ∀ x, 2 ≤ x → s0.N x = 0 := mem33_N w xs
  set l1 : List Instr := [.nconst 3 1, .nadd 4 0 2, .nadd 5 1 2, .nadd 32 4 2, .nadd 33 5 3,
    .nconst 14 0] with hl1
  have e1 := exec_block O 2 3 l1 (by simp [hl1, Plain]) s0
  set s1 := runB O l1 s0 with hs1
  have hN1 : ∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 32 → x ≠ 33 → x ≠ 14 → s1.N x = s0.N x := by
    intro x a b c d e f; simp [hs1, hl1, runB, eff, Function.update_apply, a, b, c, d, e, f]
  have hz2 := hz 2 (by omega)
  have v3 : s1.N 3 = 1 := by simp [hs1, hl1, runB, eff, Function.update_apply]
  have v4 : s1.N 4 = m := by simp [hs1, hl1, runB, eff, Function.update_apply, h0, hz2]
  have v5 : s1.N 5 = k := by simp [hs1, hl1, runB, eff, Function.update_apply, h1, hz2]
  have v32 : s1.N 32 = m := by simp [hs1, hl1, runB, eff, Function.update_apply, h0, hz2]
  have v33 : s1.N 33 = k + 1 := by simp [hs1, hl1, runB, eff, Function.update_apply, h1, hz2]
  have v14 : s1.N 14 = 0 := by simp [hs1, hl1, runB, eff, Function.update_apply]
  have v2 : s1.N 2 = 0 := by
    rw [hN1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hz2]
  have hR1 : s1.R = s0.R := by simp [hs1, hl1, runB, eff]
  -- loop 1: N32 := m + (k+1) m
  let Inv1 : ℕ → Mem → Prop := fun i u => u.N 14 = i ∧ u.N 32 = m + i * m ∧
    (∀ x, x ≠ 14 → x ≠ 32 → u.N x = s1.N x) ∧ u.R = s1.R
  obtain ⟨s2, t2, e2, ⟨_, h32, hfr2, hR2⟩, ht2⟩ := for_rule O 2 3 14 33 _ 0 (k + 1) 2 Inv1
    (fun i u h => by rw [h.2.2.1 2 (by omega) (by omega), h.2.2.1 3 (by omega) (by omega), v2, v3]; omega)
    (fun i u h => by rw [h.1]; simp) (fun i u h => by rw [h.2.2.1 33 (by omega) (by omega), v33]; simp)
    (fun i u hi ⟨a, b, c, d⟩ => by
      refine ⟨_, _, exec_block O 2 3 [.nadd 32 32 4, .nadd 14 14 3] (by simp [Plain]) u,
        ⟨?_, ?_, ?_, ?_⟩, by simp⟩
      · simp [runB, eff, Function.update_apply, a, c 3 (by omega) (by omega), v3]
      · simp [runB, eff, Function.update_apply, b, c 4 (by omega) (by omega), v4]; ring
      · intro x p q; simp [runB, eff, Function.update_apply, p, q, c x p q]
      · simp [runB, eff, d]) 0 s1 (by omega) ⟨v14, by simp [v32], fun _ _ _ => rfl, rfl⟩
  have g2 : ∀ x, x ≠ 14 → x ≠ 32 → s2.N x = s1.N x := hfr2
  -- block 3
  set l3 : List Instr := [.nconst 20 16, .nadd 6 32 20, .nconst 14 0] with hl3
  have e3 := exec_block O 2 3 l3 (by simp [hl3, Plain]) s2
  set s3 := runB O l3 s2 with hs3
  have hN3 : ∀ x, x ≠ 20 → x ≠ 6 → x ≠ 14 → s3.N x = s2.N x := by
    intro x a b c; simp [hs3, hl3, runB, eff, Function.update_apply, a, b, c]
  have w6 : s3.N 6 = Bb m k := by
    simp [hs3, hl3, runB, eff, Function.update_apply, h32, Bb, Tn]
  have w14 : s3.N 14 = 0 := by simp [hs3, hl3, runB, eff, Function.update_apply]
  have w32 : s3.N 32 = Tn m k := by rw [hN3 32 (by omega) (by omega) (by omega), h32]
  have hR3 : s3.R = s0.R := by simp [hs3, hl3, runB, eff, hR2, hR1]
  have w2 : s3.N 2 = 0 := by rw [hN3 2 (by omega) (by omega) (by omega), g2 2 (by omega) (by omega), v2]
  have w3 : s3.N 3 = 1 := by rw [hN3 3 (by omega) (by omega) (by omega), g2 3 (by omega) (by omega), v3]
  have hB16 : 16 ≤ Bb m k := by simp only [Bb]; omega
  have hTB : Tn m k < Bb m k := by simp only [Bb]; omega
  -- loop 2: copy R[0, T) to R[B, B + T)
  let Inv2 : ℕ → Mem → Prop := fun i u => u.N 14 = i ∧ (∀ x, x ≠ 14 → x ≠ 19 → u.N x = s3.N x) ∧
    (∀ t < i, u.R (Bb m k + t) = s0.R t) ∧ (∀ y, 1 ≤ y → y < Bb m k → u.R y = s0.R y) ∧
    (i = 0 → u.R 0 = s0.R 0)
  obtain ⟨s4, t4, e4, ⟨_, hfr4, hcp4, _, _⟩, ht4⟩ := for_rule O 2 3 14 32 _ 0 (Tn m k) 4 Inv2
    (fun i u h => by rw [h.2.1 2 (by omega) (by omega), h.2.1 3 (by omega) (by omega), w2, w3]; omega)
    (fun i u h => by rw [h.1]; simp) (fun i u h => by rw [h.2.1 32 (by omega) (by omega), w32]; simp)
    (fun i u hi ⟨a, b, c, d, f⟩ => by
      obtain ⟨b1, b2, b3, b4⟩ := body_c O u
      have u6 : u.N 6 = Bb m k := by rw [b 6 (by omega) (by omega), w6]
      have u3 : u.N 3 = 1 := by rw [b 3 (by omega) (by omega), w3]
      have src : u.R i = s0.R i := by
        rcases Nat.eq_zero_or_pos i with h | h
        · subst h; exact f rfl
        · exact d i h (by omega)
      refine ⟨_, 4, exec_block O 2 3 [.nadd 19 6 14, .rload 0 14, .rstore 19 0, .nadd 14 14 3]
        (by simp [Plain]) u, ⟨by rw [b1, a, u3], fun x p q => by
        rw [b2 x p q, b x p q], fun t ht => ?_, fun y hy1 hy2 => ?_, fun h => absurd h (by omega)⟩,
        le_refl _⟩
      · rcases Nat.lt_or_ge t i with hlt | hge
        · rw [b4 _ (by omega) (by rw [u6, a]; omega), c t hlt]
        · have : t = i := by omega
          subst this
          rw [show Bb m k + t = u.N 6 + u.N 14 by rw [u6, a], b3, a, src]
      · rw [b4 _ (by omega) (by rw [u6, a]; omega), d y hy1 hy2])
    0 s3 (by omega) ⟨w14, fun _ _ _ => rfl, fun t ht => absurd ht (by omega),
      fun y _ _ => by rw [hR3], fun _ => by rw [hR3]⟩
  have g4 : ∀ x, x ≠ 14 → x ≠ 19 → s4.N x = s3.N x := hfr4
  -- block 5
  set l5 : List Instr := [.rconst 0 0, .rconst 1 1, .nadd 7 6 32, .nadd 9 7 2, .nadd 33 4 5,
    .nconst 14 0] with hl5
  have e5 := exec_block O 2 3 l5 (by simp [hl5, Plain]) s4
  set s5 := runB O l5 s4 with hs5
  have x6 : s4.N 6 = Bb m k := by rw [g4 6 (by omega) (by omega), w6]
  have x32 : s4.N 32 = Tn m k := by rw [g4 32 (by omega) (by omega), w32]
  have x2 : s4.N 2 = 0 := by rw [g4 2 (by omega) (by omega), w2]
  have x4 : s4.N 4 = m := by
    rw [g4 4 (by omega) (by omega), hN3 4 (by omega) (by omega) (by omega), g2 4 (by omega) (by omega), v4]
  have x5 : s4.N 5 = k := by
    rw [g4 5 (by omega) (by omega), hN3 5 (by omega) (by omega) (by omega), g2 5 (by omega) (by omega), v5]
  have hN5 : ∀ x, x ≠ 7 → x ≠ 9 → x ≠ 33 → x ≠ 14 → s5.N x = s4.N x := by
    intro x a b c d; simp [hs5, hl5, runB, eff, Function.update_apply, a, b, c, d]
  have y7 : s5.N 7 = UB m k := by simp [hs5, hl5, runB, eff, Function.update_apply, x6, x32]
  have y9 : s5.N 9 = UB m k := by simp [hs5, hl5, runB, eff, Function.update_apply, x6, x32, x2]
  have y33 : s5.N 33 = m + k := by simp [hs5, hl5, runB, eff, Function.update_apply, x4, x5]
  have y14 : s5.N 14 = 0 := by simp [hs5, hl5, runB, eff, Function.update_apply]
  have hR5 : ∀ y, 2 ≤ y → s5.R y = s4.R y := by
    intro y hy; simp [hs5, hl5, runB, eff, Function.update_apply, show y ≠ 0 by omega, show y ≠ 1 by omega]
  have y0 : s5.R 0 = 0 := by simp [hs5, hl5, runB, eff, Function.update_apply]
  have y1 : s5.R 1 = 1 := by simp [hs5, hl5, runB, eff, Function.update_apply]
  have y2 : s5.N 2 = 0 := by rw [hN5 2 (by omega) (by omega) (by omega) (by omega), x2]
  have y3 : s5.N 3 = 1 := by
    rw [hN5 3 (by omega) (by omega) (by omega) (by omega), g4 3 (by omega) (by omega), w3]
  have y4 : s5.N 4 = m := by rw [hN5 4 (by omega) (by omega) (by omega) (by omega), x4]
  -- loop 3: N9 := UB + (m+k) m
  let Inv3 : ℕ → Mem → Prop := fun i u => u.N 14 = i ∧ u.N 9 = UB m k + i * m ∧
    (∀ x, x ≠ 14 → x ≠ 9 → u.N x = s5.N x) ∧ u.R = s5.R
  obtain ⟨s6, t6, e6, ⟨_, h9, hfr6, hR6⟩, ht6⟩ := for_rule O 2 3 14 33 _ 0 (m + k) 2 Inv3
    (fun i u h => by rw [h.2.2.1 2 (by omega) (by omega), h.2.2.1 3 (by omega) (by omega), y2, y3]; omega)
    (fun i u h => by rw [h.1]; simp) (fun i u h => by rw [h.2.2.1 33 (by omega) (by omega), y33]; simp)
    (fun i u hi ⟨a, b, c, d⟩ => by
      refine ⟨_, _, exec_block O 2 3 [.nadd 9 9 4, .nadd 14 14 3] (by simp [Plain]) u,
        ⟨?_, ?_, ?_, ?_⟩, by simp⟩
      · simp [runB, eff, Function.update_apply, a, c 3 (by omega) (by omega), y3]
      · simp [runB, eff, Function.update_apply, b, c 4 (by omega) (by omega), y4]; ring
      · intro x p q; simp [runB, eff, Function.update_apply, p, q, c x p q]
      · simp [runB, eff, d]) 0 s5 (by omega) ⟨y14, by simp [y9], fun _ _ _ => rfl, rfl⟩
  have g6 : ∀ x, x ≠ 14 → x ≠ 9 → s6.N x = s5.N x := hfr6
  -- block 7
  set l7 : List Instr := [.nconst 8 40, .nadd 8 8 4, .nadd 8 8 4, .nconst 24 40, .nadd 25 24 4,
    .nadd 12 6 4, .nconst 10 0, .nadd 11 7 2, .nadd 13 12 4, .nconst 14 0] with hl7
  have e7 := exec_block O 2 3 l7 (by simp [hl7, Plain]) s6
  set s7 := runB O l7 s6 with hs7
  have hN7 : ∀ x, x ≠ 8 → x ≠ 24 → x ≠ 25 → x ≠ 12 → x ≠ 10 → x ≠ 11 → x ≠ 13 → x ≠ 14 →
      s7.N x = s6.N x := by
    intro x a b c d e f g h; simp [hs7, hl7, runB, eff, Function.update_apply, a, b, c, d, e, f, g, h]
  have hR7 : s7.R = s6.R := by simp [hs7, hl7, runB, eff]
  have z4 : s6.N 4 = m := by rw [g6 4 (by omega) (by omega), y4]
  have z6 : s6.N 6 = Bb m k := by
    rw [g6 6 (by omega) (by omega), hN5 6 (by omega) (by omega) (by omega) (by omega), x6]
  have z7 : s6.N 7 = UB m k := by rw [g6 7 (by omega) (by omega), y7]
  have z2 : s6.N 2 = 0 := by rw [g6 2 (by omega) (by omega), y2]
  -- the full frame of N from s0 for untouched cells
  have hfrN : ∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 32 → x ≠ 33 → x ≠ 14 → x ≠ 20 → x ≠ 6 → x ≠ 19 →
      x ≠ 7 → x ≠ 9 → x ≠ 8 → x ≠ 24 → x ≠ 25 → x ≠ 12 → x ≠ 10 → x ≠ 11 → x ≠ 13 →
      s7.N x = s0.N x := by
    intro x a b c d e f g h i j l n o p q r t u
    rw [hN7 x n o p q r t u f, g6 x f l, hN5 x j l e f, g4 x f i, hN3 x g h f, g2 x f d,
      hN1 x a b c d e f]
  have hRs : ∀ y, 2 ≤ y → y < Bb m k + Tn m k → Bb m k ≤ y → s7.R y = s0.R (y - Bb m k) := by
    intro y h1 h2 h3
    rw [hR7, hR6, hR5 y h1, show y = Bb m k + (y - Bb m k) by omega, hcp4 _ (by omega)]
    congr 1; omega
  refine ⟨s7, _, ex7' e1 e2 e3 e4 e5 e6 e7, ⟨?_, ?_, ⟨0, le_rfl, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun e he => ?_, fun i hi t ht => ?_⟩, ?_, ?_, ⟨fun i hi => absurd hi (by omega),
      fun i hi => absurd hi (by omega)⟩, ?_⟩⟩, fun x hx => ?_⟩, ?_⟩
  · simp [hs7, hl7, runB, eff, Function.update_apply]
  · simp [hs7, hl7, runB, eff, Function.update_apply, z6, z4]
  · rw [hN7 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), z2]
  · rw [hN7 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g6 3 (by omega) (by omega), y3]
  · rw [hN7 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), z4]
  · rw [hN7 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g6 5 (by omega) (by omega), hN5 5 (by omega) (by omega) (by omega) (by omega), x5]
  · rw [hN7 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), z6]
  · rw [hN7 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), z7]
  · simp [hs7, hl7, runB, eff, Function.update_apply, z4]
  · rw [hN7 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h9]
  · simp [hs7, hl7, runB, eff, Function.update_apply, z6, z4]
  · simp [hs7, hl7, runB, eff, Function.update_apply]
  · simp [hs7, hl7, runB, eff, Function.update_apply, z4]
  · rw [hR7, hR6, y0]
  · rw [hR7, hR6, y1]
  · have hTm : m ≤ Tn m k := by simp only [Tn]; omega
    rw [hRs _ (by omega) (by omega) (by omega), Nat.add_sub_cancel_left, hs0, mem33_w w xs e he]
  · have hTm : m + i * m + t < Tn m k := by
      have := Nat.mul_le_mul_right m (show i + 1 ≤ k + 1 by omega)
      rw [Nat.add_mul, one_mul] at this
      simp only [Tn]; omega
    rw [hRs _ (by omega) (by omega) (by omega), show Bb m k + m + i * m + t - Bb m k = m + i * m + t by
      omega, hs0, mem33_x w xs i hi t ht]
  · simp [hs7, hl7, runB, eff, Function.update_apply]
  · simp [hs7, hl7, runB, eff, Function.update_apply, z7, z2]
  · simp [spanU, Vd]
  · rw [hfrN x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), hz x (by omega)]
  · simp only [hl1, hl3, hl5, hl7, List.length_cons, List.length_nil, Nat.sub_zero] at ht2 ht4 ht6 ⊢
    omega

theorem dphase_spec (O : Oracle) (u : Mem) (hI : DI w xs 0 u) :
    ∃ u' t, Exec O 2 3 (whileN 14 5 dBody) u u' t ∧ DI w xs k u' ∧
      t ≤ k * ((m + k) * (m * 28 + 21) + m * 27 + 34) + 2 := by
  have hlay : ∀ j v, DI w xs j v → Lay w xs v := fun j v h => by
    obtain ⟨c, _, hg⟩ := h.gs; exact hg.lay
  obtain ⟨u', t, e, hI', ht⟩ := for_rule O 2 3 14 5 dBody 0 k _ (DI w xs)
    (fun j v h => by rw [(hlay j v h).z0, (hlay j v h).z1]; omega)
    (fun j v h => by rw [h.n14]; simp) (fun j v h => by rw [(hlay j v h).hk]; simp)
    (fun j v hj h => dbody_spec w xs O j v hj h) 0 u (by omega) hI
  exact ⟨u', t, e, hI', by simpa using ht⟩

end IC33P

end

-- ===== Solutions/IC33V7.lean =====
section

set_option autoImplicit false

namespace IC33P
open IdentifyControl ICRAM Code IC61P Matrix IC33

variable {m k : ℕ} (w : Fin m → ℝ) (xs : Fin (k + 1) → Fin m → ℝ)

/-- flags `N[base + e] = [e ∈ P]` -/
def Flg (u : Mem) (base : ℕ) (P : Finset (Fin m)) : Prop :=
  ∀ e : Fin m, u.N (base + e.val) = if e ∈ P then 1 else 0

structure SI (u : Mem) (P : Finset (Fin m)) (i : ℕ) (v : Mem) : Prop where
  n29 : v.N 29 = i
  fN : ∀ x, x ≠ 27 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 31 → v.N x = u.N x
  fR : ∀ y, y ≠ 8 → y ≠ 9 → v.R y = u.R y
  st : (v.N 28 = 0 ∧ ∀ e : Fin m, e.val < i → e ∈ P) ∨
       (v.N 28 = 1 ∧ ∃ hb : v.N 27 < m, (⟨v.N 27, hb⟩ : Fin m) ∉ P ∧ v.R 8 = w ⟨v.N 27, hb⟩ ∧
          ∀ e : Fin m, e.val < i → e ∉ P → w e ≤ v.R 8)

theorem sbody_spec (O : Oracle) (u : Mem) (hL : Lay w xs u) (P : Finset (Fin m))
    (hP : Flg u (40 + m) P) (i : ℕ) (hi : i < m) (v : Mem) (hS : SI w u P i v) :
    ∃ v' t, Exec O 2 3 scanBody v v' t ∧ SI w u P (i + 1) v' ∧ t ≤ 16 := by
  -- block A
  have ea := exec_block O 2 3 [.nadd 30 25 29, .nload 31 30] (by simp [Plain]) v
  set va := runB O [.nadd 30 25 29, .nload 31 30] v with hva
  have v25 : v.N 25 = 40 + m := by rw [hS.fN 25 (by omega) (by omega) (by omega) (by omega) (by omega), hL.pb]
  have aN : ∀ x, x ≠ 30 → x ≠ 31 → va.N x = v.N x := fun x a b => by
    simp [hva, runB, eff, Function.update_apply, a, b]
  have aR : va.R = v.R := by simp [hva, runB, eff]
  have a31 : va.N 31 = if (⟨i, hi⟩ : Fin m) ∈ P then 1 else 0 := by
    have : va.N 31 = v.N (40 + m + i) := by
      simp [hva, runB, eff, Function.update_apply, v25, hS.n29]
      intro h; omega
    rw [this, hS.fN _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hP ⟨i, hi⟩
  have v2 : v.N 2 = 0 := by rw [hS.fN 2 (by omega) (by omega) (by omega) (by omega) (by omega), hL.z0]
  have v3 : v.N 3 = 1 := by rw [hS.fN 3 (by omega) (by omega) (by omega) (by omega) (by omega), hL.z1]
  have a2 : va.N 2 = 0 := by rw [aN 2 (by omega) (by omega), v2]
  have a3 : va.N 3 = 1 := by rw [aN 3 (by omega) (by omega), v3]
  -- the middle part
  have hmid : ∃ vd td, Exec O 2 3 (iteN 31 3 (seqs [block [.nadd 30 6 29, .rload 9 30],
      iteN 28 3 (block [.nadd 27 29 2, .radd 8 9 0, .nconst 28 1])
        (iteR 8 9 (block [.nadd 27 29 2, .radd 8 9 0]) skip)]) skip) va vd td ∧
      (∀ x, x ≠ 27 → x ≠ 28 → x ≠ 30 → x ≠ 31 → vd.N x = va.N x) ∧
      (∀ y, y ≠ 8 → y ≠ 9 → vd.R y = va.R y) ∧
      ((vd.N 28 = 0 ∧ ∀ e : Fin m, e.val < i + 1 → e ∈ P) ∨
       (vd.N 28 = 1 ∧ ∃ hb : vd.N 27 < m, (⟨vd.N 27, hb⟩ : Fin m) ∉ P ∧ vd.R 8 = w ⟨vd.N 27, hb⟩ ∧
          ∀ e : Fin m, e.val < i + 1 → e ∉ P → w e ≤ vd.R 8)) ∧ td ≤ 12 := by
    by_cases hiP : (⟨i, hi⟩ : Fin m) ∈ P
    · rw [if_pos hiP] at a31
      refine ⟨va, 0 + 2, Exec.iteN_f 31 3 _ skip va va 0 (by rw [a31, a3]; omega) (Exec.skip va)
        (by rw [a2, a3]; omega), fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, ?_, by omega⟩
      have h28 : va.N 28 = v.N 28 := aN 28 (by omega) (by omega)
      have h27 : va.N 27 = v.N 27 := aN 27 (by omega) (by omega)
      rcases hS.st with ⟨hf, hall⟩ | ⟨hf, hb, hnP, hR8, hmax⟩
      · left; refine ⟨by rw [h28, hf], fun e he => ?_⟩
        rcases Nat.lt_or_ge e.val i with h | h
        · exact hall e h
        · have : e = ⟨i, hi⟩ := Fin.ext (by simp; omega)
          rw [this]; exact hiP
      · right
        refine ⟨by rw [h28, hf], by rw [h27]; exact hb, by simp only [h27]; exact hnP,
          by simp only [h27, aR]; exact hR8, fun e he heP => ?_⟩
        rw [aR]
        rcases Nat.lt_or_ge e.val i with h | h
        · exact hmax e h heP
        · have : e = ⟨i, hi⟩ := Fin.ext (by simp; omega)
          rw [this] at heP; exact absurd hiP heP
    · rw [if_neg hiP] at a31
      have ec := exec_block O 2 3 [.nadd 30 6 29, .rload 9 30] (by simp [Plain]) va
      set vc := runB O [.nadd 30 6 29, .rload 9 30] va with hvc
      have cN : ∀ x, x ≠ 30 → vc.N x = va.N x := fun x a => by
        simp [hvc, runB, eff, Function.update_apply, a]
      have cR : ∀ y, y ≠ 9 → vc.R y = va.R y := fun y a => by
        simp [hvc, runB, eff, Function.update_apply, a]
      have c9 : vc.R 9 = w ⟨i, hi⟩ := by
        have h6 : va.N 6 = Bb m k := by
          rw [aN 6 (by omega) (by omega), hS.fN 6 (by omega) (by omega) (by omega) (by omega)
            (by omega), hL.b]
        have h29 : va.N 29 = i := by rw [aN 29 (by omega) (by omega), hS.n29]
        simp [hvc, runB, eff, Function.update_apply, h6, h29]
        rw [aR, hS.fR _ (by simp only [Bb]; omega) (by simp only [Bb]; omega), hL.wt i hi]
      have c2 : vc.N 2 = 0 := by rw [cN 2 (by omega), a2]
      have c3 : vc.N 3 = 1 := by rw [cN 3 (by omega), a3]
      have c0 : vc.R 0 = 0 := by
        rw [cR 0 (by omega), aR, hS.fR 0 (by omega) (by omega), hL.r0]
      have c29 : vc.N 29 = i := by rw [cN 29 (by omega), aN 29 (by omega) (by omega), hS.n29]
      have h28 : vc.N 28 = v.N 28 := by rw [cN 28 (by omega), aN 28 (by omega) (by omega)]
      -- the update block result
      have upd : ∀ (l : List Instr), (l = [.nadd 27 29 2, .radd 8 9 0, .nconst 28 1] ∨
          l = [.nadd 27 29 2, .radd 8 9 0]) →
          (runB O l vc).N 27 = i ∧ (runB O l vc).R 8 = w ⟨i, hi⟩ ∧
          (∀ x, x ≠ 27 → x ≠ 28 → (runB O l vc).N x = vc.N x) ∧
          (∀ y, y ≠ 8 → (runB O l vc).R y = vc.R y) := by
        intro l hl
        rcases hl with rfl | rfl
        · refine ⟨by simp [runB, eff, Function.update_apply, c29, c2],
            by simp [runB, eff, Function.update_apply, c9, c0], fun x a b => by
              simp [runB, eff, Function.update_apply, a, b], fun y a => by
              simp [runB, eff, Function.update_apply, a]⟩
        · refine ⟨by simp [runB, eff, Function.update_apply, c29, c2],
            by simp [runB, eff, Function.update_apply, c9, c0], fun x a b => by
              simp [runB, eff, Function.update_apply, a], fun y a => by
              simp [runB, eff, Function.update_apply, a]⟩
      have hnotlt : ¬ va.N 31 < va.N 3 → False := fun h => h (by rw [a31, a3]; omega)
      rcases hS.st with ⟨hf, hall⟩ | ⟨hf, hb, hnP, hR8, hmax⟩
      · -- first unprocessed element
        set l := [Instr.nadd 27 29 2, .radd 8 9 0, .nconst 28 1] with hl
        have ed := exec_block O 2 3 l (by simp [hl, Plain]) vc
        obtain ⟨d27, d8, dN, dR⟩ := upd l (Or.inl rfl)
        have d28 : (runB O l vc).N 28 = 1 := by simp [hl, runB, eff, Function.update_apply]
        refine ⟨runB O l vc, _, Exec.iteN_t 31 3 _ skip va _ _ (by rw [a31, a3]; omega)
          (exec_seqs2 ec (Exec.iteN_t 28 3 _ _ vc _ _ (by rw [h28, hf, c3]; omega) ed)),
          fun x a b c d => by rw [dN x a b, cN x c], fun y a b => by rw [dR y a, cR y b], ?_,
          by simp [hl]⟩
        right
        refine ⟨d28, by rw [d27]; exact hi, by simp only [d27]; exact hiP, by simp only [d27]; exact d8,
          fun e he heP => ?_⟩
        rw [d8]
        rcases Nat.lt_or_ge e.val i with h | h
        · exact absurd (hall e h) heP
        · have : e = ⟨i, hi⟩ := Fin.ext (by simp; omega)
          rw [this]
      · have hf' : ¬ vc.N 28 < vc.N 3 := by rw [h28, hf, c3]; omega
        have vc8 : vc.R 8 = v.R 8 := by rw [cR 8 (by omega), aR]
        have vc27 : vc.N 27 = v.N 27 := by rw [cN 27 (by omega), aN 27 (by omega) (by omega)]
        by_cases hlt : vc.R 8 < vc.R 9
        · set l := [Instr.nadd 27 29 2, .radd 8 9 0] with hl
          have ed := exec_block O 2 3 l (by simp [hl, Plain]) vc
          obtain ⟨d27, d8, dN, dR⟩ := upd l (Or.inr rfl)
          have dd2 : (runB O l vc).N 2 = 0 := by rw [dN 2 (by omega) (by omega), c2]
          have dd3 : (runB O l vc).N 3 = 1 := by rw [dN 3 (by omega) (by omega), c3]
          refine ⟨runB O l vc, _, Exec.iteN_t 31 3 _ skip va _ _ (by rw [a31, a3]; omega)
            (exec_seqs2 ec (Exec.iteN_f 28 3 _ _ vc _ _ hf' (Exec.iteR_t 8 9 _ _ vc _ _ hlt ed)
              (by rw [dd2, dd3]; omega))),
            fun x a b c d => by rw [dN x a b, cN x c], fun y a b => by rw [dR y a, cR y b], ?_,
            by simp [hl]⟩
          right
          have dd28 : (runB O l vc).N 28 = vc.N 28 := by simp [hl, runB, eff, Function.update_apply]
          refine ⟨by rw [dd28, h28, hf], by rw [d27]; exact hi,
            by simp only [d27]; exact hiP, by simp only [d27]; exact d8, fun e he heP => ?_⟩
          rw [d8]
          rcases Nat.lt_or_ge e.val i with h | h
          · have := hmax e h heP; rw [← vc8] at this; rw [c9] at hlt; linarith
          · have : e = ⟨i, hi⟩ := Fin.ext (by simp; omega)
            rw [this]
        · refine ⟨vc, _, Exec.iteN_t 31 3 _ skip va _ _ (by rw [a31, a3]; omega)
            (exec_seqs2 ec (Exec.iteN_f 28 3 _ _ vc _ _ hf' (Exec.iteR_f 8 9 _ _ vc _ _ hlt
              (Exec.skip vc) (by rw [c2, c3]; omega)) (by rw [c2, c3]; omega))),
            fun x a b c d => by rw [cN x c], fun y a b => by rw [cR y b], ?_, by simp⟩
          right
          refine ⟨by rw [h28, hf], by rw [vc27]; exact hb, by simp only [vc27]; exact hnP,
            by simp only [vc27, vc8]; exact hR8, fun e he heP => ?_⟩
          rw [vc8]
          rcases Nat.lt_or_ge e.val i with h | h
          · exact hmax e h heP
          · have : e = ⟨i, hi⟩ := Fin.ext (by simp; omega)
            rw [this]; rw [← vc8]; push_neg at hlt; rw [c9] at hlt; exact hlt
  obtain ⟨vd, td, ed, dN, dR, dst, htd⟩ := hmid
  have ef := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 29 29 3) vd trivial
  set vf := eff O (.nadd 29 29 3) vd with hvf
  have fN : ∀ x, x ≠ 29 → vf.N x = vd.N x := fun x a => by simp [hvf, eff, Function.update_apply, a]
  have fR : vf.R = vd.R := by simp [hvf, eff]
  refine ⟨vf, _, exec_seqs3 ea ed ef, ⟨?_, fun x a b c d f => ?_, fun y a b => ?_, ?_⟩, by
    simp at htd ⊢; omega⟩
  · have : vf.N 29 = vd.N 29 + vd.N 3 := by simp [hvf, eff]
    rw [this, dN 29 (by omega) (by omega) (by omega) (by omega), dN 3 (by omega) (by omega)
      (by omega) (by omega), aN 29 (by omega) (by omega), a3, hS.n29]
  · rw [fN x c, dN x a b d f, aN x d f, hS.fN x a b c d f]
  · rw [fR, dR y a b, aR, hS.fR y a b]
  · rw [fN 28 (by omega), fN 27 (by omega), fR]; exact dst

end IC33P

end

-- ===== Solutions/IC33V8.lean =====
section

set_option autoImplicit false

namespace IC33P
open IdentifyControl ICRAM Code IC61P Matrix IC33

variable {m k : ℕ} (w : Fin m → ℝ) (xs : Fin (k + 1) → Fin m → ℝ)

theorem scan_spec (O : Oracle) (u : Mem) (hL : Lay w xs u) (P : Finset (Fin m))
    (hP : Flg u (40 + m) P) (hPc : P.card < m) (h28 : u.N 28 = 0) (h29 : u.N 29 = 0) :
    ∃ u' t, Exec O 2 3 (whileN 29 4 scanBody) u u' t ∧
      (∀ x, x ≠ 27 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 31 → u'.N x = u.N x) ∧
      (∀ y, y ≠ 8 → y ≠ 9 → u'.R y = u.R y) ∧
      (∃ hb : u'.N 27 < m, (⟨u'.N 27, hb⟩ : Fin m) ∉ P ∧ u'.R 8 = w ⟨u'.N 27, hb⟩ ∧
        ∀ f, f ∉ P → w f ≤ u'.R 8) ∧ t ≤ m * 18 + 2 := by
  obtain ⟨u', t, e, hS, ht⟩ := for_rule O 2 3 29 4 scanBody 0 m 16 (SI w u P)
    (fun i v h => by
      rw [h.fN 2 (by omega) (by omega) (by omega) (by omega) (by omega),
        h.fN 3 (by omega) (by omega) (by omega) (by omega) (by omega), hL.z0, hL.z1]; omega)
    (fun i v h => by rw [h.n29]; simp)
    (fun i v h => by rw [h.fN 4 (by omega) (by omega) (by omega) (by omega) (by omega), hL.hm]; simp)
    (fun i v hi h => sbody_spec w xs O u hL P hP i hi v h) 0 u (by omega)
    ⟨h29, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, Or.inl ⟨h28, fun e he => absurd he (by omega)⟩⟩
  refine ⟨u', t, e, hS.fN, hS.fR, ?_, by simpa using ht⟩
  rcases hS.st with ⟨_, hall⟩ | ⟨_, hb, hnP, hR8, hmax⟩
  · exfalso
    have : P = Finset.univ := Finset.eq_univ_of_forall (fun e => hall e e.2)
    rw [this, Finset.card_univ, Fintype.card_fin] at hPc
    omega
  · exact ⟨hb, hnP, hR8, fun f hf => hmax f f.2 hf⟩

lemma span_sj_insert (J : Finset (Fin m)) (e : Fin m) :
    Submodule.span ℝ (nu xs '' Sj (k := k) (insert e J)) =
      Submodule.span ℝ (nu xs '' Sj (k := k) J) ⊔ Submodule.span ℝ {(Pi.single e 1 : Fin m → ℝ)} := by
  rw [sj_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
  simp [nu]

structure GI (r : ℕ) (u : Mem) : Prop where
  n26 : u.N 26 = r
  st : ∃ (P J : Finset (Fin m)) (cnt : ℕ), P.card = r ∧ GInvA (InAX xs) w P J ∧
    cnt ≤ k + J.card ∧ GS w xs u cnt (Submodule.span ℝ (nu xs '' Sj (k := k) J)) ∧
    Flg u (40 + m) P ∧ Flg u 40 J
  hi : ∀ x, 40 + m + m ≤ x → u.N x = 0

theorem gbody_spec (O : Oracle) (hAI : AffineIndependent ℝ xs) (r : ℕ) (hr : r < m) (u : Mem)
    (hI : GI w xs r u) :
    ∃ u' t, Exec O 2 3 gBody u u' t ∧ GI w xs (r + 1) u' ∧
      t ≤ (m + k) * (m * 28 + 21) + m * 40 + 45 := by
  obtain ⟨P, J, cnt, hPc, hGI, hcnt, hG, hFP, hFJ⟩ := hI.st
  have hL := hG.lay
  have hJP : J.card ≤ r := hPc ▸ Finset.card_le_card hGI.sub
  have hcmk : cnt ≤ m + k := by omega
  have hdown : ∀ A B : Finset (Fin m), A ⊆ B → InAX xs B → InAX xs A :=
    fun A B h hB => inax_mono xs h hB
  have hB16 : 16 ≤ Bb m k := by simp only [Bb]; omega
  have hRR : Bb m k + Tn m k ≤ RRa m k := by simp only [RRa, UB]; omega
  -- step 1
  have e1 := exec_block O 2 3 [.nconst 28 0, .nconst 29 0] (by simp [Plain]) u
  set u1 := runB O [.nconst 28 0, .nconst 29 0] u with hu1
  have N1 : ∀ x, x ≠ 28 → x ≠ 29 → u1.N x = u.N x := fun x a b => by
    simp [hu1, runB, eff, Function.update_apply, a, b]
  have R1 : u1.R = u.R := by simp [hu1, runB, eff]
  have hL1 : Lay w xs u1 := lay_keep3 w xs hL
    (fun x hx => by unfold LayN at hx; exact N1 x (by omega) (by omega)) (fun y _ => by rw [R1])
  have hFP1 : Flg u1 (40 + m) P := fun e => by rw [N1 _ (by omega) (by omega)]; exact hFP e
  -- step 2: scan
  obtain ⟨u2, t2, e2, N2, R2, ⟨hb, hbP, hR8, hmax⟩, ht2⟩ := scan_spec w xs O u1 hL1 P hFP1 (by omega)
    (by simp [hu1, runB, eff, Function.update_apply]) (by simp [hu1, runB, eff, Function.update_apply])
  set b : Fin m := ⟨u2.N 27, hb⟩ with hbdef
  have N2u : ∀ x, x ≠ 27 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 31 → u2.N x = u.N x :=
    fun x a c d f g => by rw [N2 x a c d f g, N1 x c d]
  have R2u : ∀ y, y ≠ 8 → y ≠ 9 → u2.R y = u.R y := fun y a c => by rw [R2 y a c, R1]
  -- step 3: mark `b` processed
  have e3 := exec_block O 2 3 [.nadd 30 25 27, .nstore 30 3] (by simp [Plain]) u2
  set u3 := runB O [.nadd 30 25 27, .nstore 30 3] u2 with hu3
  have u2_25 : u2.N 25 = 40 + m := by
    rw [N2u 25 (by omega) (by omega) (by omega) (by omega) (by omega), hL.pb]
  have u2_3 : u2.N 3 = 1 := by rw [N2u 3 (by omega) (by omega) (by omega) (by omega) (by omega), hL.z1]
  have N3 : ∀ x, x ≠ 30 → x ≠ 40 + m + b.val → u3.N x = u2.N x := fun x a c => by
    have c' : x ≠ u2.N 25 + u2.N 27 := by rw [u2_25]; exact c
    simp [hu3, runB, eff, Function.update_apply, a, c']
  have N3b : u3.N (40 + m + b.val) = 1 := by
    have : 40 + m + b.val = u2.N 25 + u2.N 27 := by rw [u2_25]
    rw [this]; simp [hu3, runB, eff, Function.update_apply, u2_3]
  have R3 : u3.R = u2.R := by simp [hu3, runB, eff]
  have N3u : ∀ x, x ≠ 27 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 31 → x ≠ 40 + m + b.val →
      u3.N x = u.N x := fun x a c d f g h => by rw [N3 x f h, N2u x a c d f g]
  have hFP3 : Flg u3 (40 + m) (insert b P) := by
    intro e
    by_cases he : e = b
    · rw [he, N3b]; simp
    · have : 40 + m + e.val ≠ 40 + m + b.val := fun h => he (Fin.ext (by omega))
      rw [N3u _ (by omega) (by omega) (by omega) (by omega) (by omega) this, hFP e]
      simp [he]
  have hFJ3 : Flg u3 40 J := fun e => by
    rw [N3u _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hFJ e
  have hi3 : ∀ x, 40 + m + m ≤ x → u3.N x = 0 := fun x hx => by
    rw [N3u x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hI.hi x hx]
  have hG3 : GS w xs u3 cnt (Submodule.span ℝ (nu xs '' Sj (k := k) J)) := gs_keep w xs hG hcmk
    (fun x hx => by
      rcases hx with hx | hx | hx
      · unfold LayN at hx
        exact N3u x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact N3u x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact N3u x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun y hy => by rw [R3, R2u y (by omega) (by omega)])
  have u3_27 : u3.N 27 = b.val := by
    rw [N3 27 (by omega) (by omega)]
  have u3_26 : u3.N 26 = r := by
    rw [N3u 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hI.n26]
  have u3R0 : u3.R 0 = 0 := by rw [R3, R2u 0 (by omega) (by omega), hL.r0]
  have u3R8 : u3.R 8 = w b := by rw [R3, hR8]
  have hL3 := hG3.lay
  have hbJ : b ∉ J := fun h => hbP (hGI.sub h)
  -- step 4
  have hstep4 : ∃ u4 t4 J' cnt', Exec O 2 3 (iteR 0 8 (seqs [block [.nadd 21 9 2], zeroC,
      block [.nadd 19 9 27, .rstore 19 1], reduceC, testC,
      iteN 2 23 (seqs [appendC, block [.nadd 30 24 27, .nstore 30 3]]) skip]) skip) u3 u4 t4 ∧
      GInvA (InAX xs) w (insert b P) J' ∧ cnt' ≤ k + J'.card ∧
      GS w xs u4 cnt' (Submodule.span ℝ (nu xs '' Sj (k := k) J')) ∧
      Flg u4 (40 + m) (insert b P) ∧ Flg u4 40 J' ∧ (∀ x, 40 + m + m ≤ x → u4.N x = 0) ∧
      u4.N 26 = r ∧ t4 ≤ cnt * (m * 28 + 21) + m * 22 + 36 := by
    by_cases hpos : 0 < w b
    swap
    · exact ⟨u3, 0 + 2, J, cnt, Exec.iteR_f 0 8 _ skip u3 u3 0 (by rw [u3R0, u3R8]; exact hpos)
        (Exec.skip _) (by rw [hL3.z0, hL3.z1]; omega),
        ginv_skip (InAX xs) w hdown hGI hbP (fun h => absurd h hpos), hcnt, hG3, hFP3, hFJ3, hi3,
        u3_26, by omega⟩
    have ep1 := exec_block O 2 3 [.nadd 21 9 2] (by simp [Plain]) u3
    set p1 := runB O [.nadd 21 9 2] u3 with hp1
    have P1N : ∀ x, x ≠ 21 → p1.N x = u3.N x := fun x a => by
      simp [hp1, runB, eff, Function.update_apply, a]
    have P1R : p1.R = u3.R := by simp [hp1, runB, eff]
    have p1_21 : p1.N 21 = RRa m k := by simp [hp1, runB, eff, hL3.rr, hL3.z0]
    obtain ⟨p2, tz, ez, zv, zR, zN, htz⟩ := zero_spec O p1 (by rw [P1N 2 (by omega), hL3.z0])
      (by rw [P1N 3 (by omega), hL3.z1]) (by rw [P1N 4 (by omega), hL3.hm]) (by rw [P1R, hL3.r0])
      (RRa m k) p1_21 (by omega)
    have p2N : ∀ x, x ≠ 18 → x ≠ 19 → x ≠ 21 → p2.N x = u3.N x := fun x a c d => by
      rw [zN x a c, P1N x d]
    have p2_9 : p2.N 9 = RRa m k := by rw [p2N 9 (by omega) (by omega) (by omega), hL3.rr]
    have p2_27 : p2.N 27 = b.val := by rw [p2N 27 (by omega) (by omega) (by omega), u3_27]
    have p2_1 : p2.R 1 = 1 := by
      rw [zR 1 (Or.inl (by omega)), P1R, hL3.r1]
    have ep3 := exec_block O 2 3 [.nadd 19 9 27, .rstore 19 1] (by simp [Plain]) p2
    set p3 := runB O [.nadd 19 9 27, .rstore 19 1] p2 with hp3
    have P3N : ∀ x, x ≠ 19 → p3.N x = p2.N x := fun x a => by
      simp [hp3, runB, eff, Function.update_apply, a]
    have p3_b : p3.R (RRa m k + b.val) = 1 := by
      have : RRa m k + b.val = p2.N 9 + p2.N 27 := by rw [p2_9, p2_27]
      rw [this]; simp [hp3, runB, eff, Function.update_apply, p2_1]
    have P3R : ∀ y, y ≠ RRa m k + b.val → p3.R y = p2.R y := fun y a => by
      have : y ≠ p2.N 9 + p2.N 27 := by rw [p2_9, p2_27]; exact a
      simp [hp3, runB, eff, Function.update_apply, this]
    have hv3 : vec m p3 (RRa m k) = Pi.single b 1 := by
      funext t
      simp only [vec]
      by_cases h : t = b
      · subst h; rw [p3_b]; simp
      · rw [P3R _ (fun h' => h (Fin.ext (by omega))), zv t t.2]; simp [Pi.single_apply, h]
    have hG3' : GS w xs p3 cnt (Submodule.span ℝ (nu xs '' Sj (k := k) J)) := gs_keep w xs hG3 hcmk
      (fun x hx => by
        rcases hx with hx | hx | hx
        · unfold LayN at hx
          rw [P3N x (by omega), p2N x (by omega) (by omega) (by omega)]
        · rw [P3N x (by omega), p2N x (by omega) (by omega) (by omega)]
        · rw [P3N x (by omega), p2N x (by omega) (by omega) (by omega)])
      (fun y hy => by
        rw [P3R y (by omega), zR y (Or.inl (by omega)), P1R])
    obtain ⟨s1, t1, s2, t2', er, et, hGs2, hfl, hRF2, hN2', ht12⟩ := rt_spec w xs O p3 cnt _ hG3' hcmk
    rw [hv3] at hfl
    have s2u : ∀ x, 23 < x → s2.N x = u3.N x := fun x hx => by
      rw [hN2' x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        P3N x (by omega), p2N x (by omega) (by omega) (by omega)]
    have hLs2 := hGs2.lay
    rcases hfl with ⟨h23, hmem⟩ | ⟨h23, hnm, hres⟩
    · have hnI : ¬ InAX xs (insert b J) := fun h => ((inax_insert xs J hGI.indep b hbJ).1 h) hmem
      refine ⟨s2, _, J, cnt, Exec.iteR_t 0 8 _ skip u3 s2 _ (by rw [u3R0, u3R8]; exact hpos)
        (ex6 ep1 ez ep3 er et (Exec.iteN_f 2 23 _ skip s2 s2 0 (by rw [hLs2.z0, h23]; omega)
          (Exec.skip _) (by rw [hLs2.z0, hLs2.z1]; omega))),
        ginv_skip (InAX xs) w hdown hGI hbP (fun _ => hnI), hcnt, hGs2,
        fun e => by rw [s2u _ (by omega)]; exact hFP3 e, fun e => by rw [s2u _ (by omega)]; exact hFJ3 e,
        fun x hx => by rw [s2u x (by omega)]; exact hi3 x hx, by rw [s2u 26 (by omega), u3_26], ?_⟩
      simp at htz ht12 ⊢; omega
    · have hIn : InAX xs (insert b J) := (inax_insert xs J hGI.indep b hbJ).2 hnm
      obtain ⟨s4, t4', e4', hG4, _, hN4, ht4'⟩ := app_gs w xs O s2 cnt _ hGs2 (by omega) _ hnm hres
      have s4u : ∀ x, 23 < x → s4.N x = u3.N x := fun x hx => by
        rw [hN4 x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), s2u x hx]
      have hL4 := hG4.lay
      have ep5 := exec_block O 2 3 [.nadd 30 24 27, .nstore 30 3] (by simp [Plain]) s4
      set s5 := runB O [.nadd 30 24 27, .nstore 30 3] s4 with hs5
      have s4_27 : s4.N 27 = b.val := by rw [s4u 27 (by omega), u3_27]
      have N5 : ∀ x, x ≠ 30 → x ≠ 40 + b.val → s5.N x = s4.N x := fun x a c => by
        have c' : x ≠ s4.N 24 + s4.N 27 := by rw [hL4.jb, s4_27]; exact c
        simp [hs5, runB, eff, Function.update_apply, a, c']
      have N5b : s5.N (40 + b.val) = 1 := by
        have : 40 + b.val = s4.N 24 + s4.N 27 := by rw [hL4.jb, s4_27]
        rw [this]; simp [hs5, runB, eff, Function.update_apply, hL4.z1]
      have R5 : s5.R = s4.R := by simp [hs5, runB, eff]
      have hmax' : ∀ f, f ∉ P → w f ≤ w b := fun f hf => hR8 ▸ hmax f hf
      refine ⟨s5, _, insert b J, cnt + 1, Exec.iteR_t 0 8 _ skip u3 s5 _ (by rw [u3R0, u3R8]; exact hpos)
        (ex6 ep1 ez ep3 er et (Exec.iteN_t 2 23 _ skip s2 s5 _ (by rw [hLs2.z0, h23]; omega)
          (exec_seqs2 e4' ep5))),
        ginv_add (InAX xs) w hdown hGI hbP hmax' hpos hIn, ?_, ?_, fun e => ?_, fun e => ?_,
        fun x hx => ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hbJ]; omega
      · rw [span_sj_insert]
        exact gs_keep w xs hG4 (by have := Finset.card_le_univ (insert b J); simp at this; omega)
          (fun x hx => by
            rcases hx with hx | hx | hx
            · unfold LayN at hx; exact N5 x (by omega) (by omega)
            · exact N5 x (by omega) (by omega)
            · exact N5 x (by omega) (by omega)) (fun y _ => by rw [R5])
      · rw [N5 _ (by omega) (by omega), s4u _ (by omega)]; exact hFP3 e
      · by_cases he : e = b
        · rw [he, N5b]; simp
        · rw [N5 _ (by omega) (fun h => he (Fin.ext (by omega))), s4u _ (by omega), hFJ3 e]
          simp [he]
      · rw [N5 x (by omega) (by omega), s4u x (by omega)]; exact hi3 x hx
      · rw [N5 26 (by omega) (by omega), s4u 26 (by omega), u3_26]
      · simp at htz ht12 ht4' ⊢; omega
  obtain ⟨u4, t4, J', cnt', e4, hGI4, hc4, hG4, hFP4, hFJ4, hi4, h26, ht4⟩ := hstep4
  -- step 5
  have e5 := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 26 26 3) u4 trivial
  set u5 := eff O (.nadd 26 26 3) u4 with hu5
  have N5 : ∀ x, x ≠ 26 → u5.N x = u4.N x := fun x a => by simp [hu5, eff, Function.update_apply, a]
  have R5 : u5.R = u4.R := by simp [hu5, eff]
  have hL4 := hG4.lay
  refine ⟨u5, _, exec_seqs5 e1 e2 e3 e4 e5, ⟨?_, ⟨insert b P, J', cnt', ?_, hGI4, hc4, ?_,
    fun e => by rw [N5 _ (by omega)]; exact hFP4 e, fun e => by rw [N5 _ (by omega)]; exact hFJ4 e⟩,
    fun x hx => by rw [N5 x (by omega)]; exact hi4 x hx⟩, ?_⟩
  · have : u5.N 26 = u4.N 26 + u4.N 3 := by simp [hu5, eff]
    rw [this, h26, hL4.z1]
  · rw [Finset.card_insert_of_notMem hbP, hPc]
  · have hc' : cnt' ≤ m + k := by
      have := Finset.card_le_univ J'; simp at this; omega
    exact gs_keep w xs hG4 hc' (fun x hx => by
      rcases hx with hx | hx | hx
      · unfold LayN at hx; exact N5 x (by omega)
      · exact N5 x (by omega)
      · exact N5 x (by omega)) (fun y _ => by rw [R5])
  · simp at ht2 ht4 ⊢
    have : cnt * (m * 28 + 21) ≤ (m + k) * (m * 28 + 21) := Nat.mul_le_mul_right _ hcmk
    omega

end IC33P

end

-- ===== Solutions/IC33V9.lean =====
section

set_option autoImplicit false

namespace IC33P
open IdentifyControl ICRAM Code IC61P Matrix IC33

variable {m k : ℕ} (w : Fin m → ℝ) (xs : Fin (k + 1) → Fin m → ℝ)

lemma nu_sj_empty : nu xs '' Sj (k := k) (∅ : Finset (Fin m)) = Set.range (Dv xs) := by
  ext v; simp [Sj, nu]

theorem gphase_spec (O : Oracle) (hAI : AffineIndependent ℝ xs) (u : Mem) (hI : GI w xs 0 u) :
    ∃ u' t, Exec O 2 3 (whileN 26 4 gBody) u u' t ∧ GI w xs m u' ∧
      t ≤ m * ((m + k) * (m * 28 + 21) + m * 40 + 47) + 2 := by
  have hlay : ∀ j v, GI w xs j v → Lay w xs v := fun j v h => by
    obtain ⟨_, _, _, _, _, _, hg, _⟩ := h.st; exact hg.lay
  obtain ⟨u', t, e, hI', ht⟩ := for_rule O 2 3 26 4 gBody 0 m _ (GI w xs)
    (fun j v h => by rw [(hlay j v h).z0, (hlay j v h).z1]; omega)
    (fun j v h => by rw [h.n26]; simp) (fun j v h => by rw [(hlay j v h).hm]; simp)
    (fun j v hj h => gbody_spec w xs O hAI j hj v h) 0 u (by omega) hI
  exact ⟨u', t, e, hI', by simpa using ht⟩

structure OI (u0 : Mem) (J : Finset (Fin m)) (i : ℕ) (v : Mem) : Prop where
  n14 : v.N 14 = i
  fN : ∀ x, x ≠ 14 → x ≠ 30 → x ≠ 31 → x < 40 + m + m → v.N x = u0.N x
  out : ∀ e : Fin m, v.N (40 + m + m + e.val) = if e.val < i then (if e ∈ J then 0 else 1) else 0

theorem obody_spec (O : Oracle) (u0 : Mem) (hL : Lay w xs u0) (J : Finset (Fin m))
    (hJ : Flg u0 40 J) (i : ℕ) (hi : i < m) (v : Mem) (hO : OI u0 J i v) :
    ∃ v' t, Exec O 2 3 outBody v v' t ∧ OI u0 J (i + 1) v' ∧ t ≤ 8 := by
  have v24 : v.N 24 = 40 := by rw [hO.fN 24 (by omega) (by omega) (by omega) (by omega), hL.jb]
  have v8 : v.N 8 = 40 + m + m := by rw [hO.fN 8 (by omega) (by omega) (by omega) (by omega), hL.ob]
  have v2 : v.N 2 = 0 := by rw [hO.fN 2 (by omega) (by omega) (by omega) (by omega), hL.z0]
  have v3 : v.N 3 = 1 := by rw [hO.fN 3 (by omega) (by omega) (by omega) (by omega), hL.z1]
  have ea := exec_block O 2 3 [.nadd 30 24 14, .nload 31 30] (by simp [Plain]) v
  set va := runB O [.nadd 30 24 14, .nload 31 30] v with hva
  have aN : ∀ x, x ≠ 30 → x ≠ 31 → va.N x = v.N x := fun x a b => by
    simp [hva, runB, eff, Function.update_apply, a, b]
  have aR : va.R = v.R := by simp [hva, runB, eff]
  have a31 : va.N 31 = if (⟨i, hi⟩ : Fin m) ∈ J then 1 else 0 := by
    have : va.N 31 = v.N (40 + i) := by
      simp [hva, runB, eff, Function.update_apply, v24, hO.n14]
      intro h; omega
    rw [this, hO.fN _ (by omega) (by omega) (by omega) (by omega)]
    exact hJ ⟨i, hi⟩
  have a2 : va.N 2 = 0 := by rw [aN 2 (by omega) (by omega), v2]
  have a3 : va.N 3 = 1 := by rw [aN 3 (by omega) (by omega), v3]
  have hmid : ∃ vd td, Exec O 2 3 (iteN 31 3 (block [.nadd 30 8 14, .nstore 30 3]) skip) va vd td ∧
      (∀ x, x ≠ 30 → x ≠ 40 + m + m + i → vd.N x = va.N x) ∧
      vd.N (40 + m + m + i) = (if (⟨i, hi⟩ : Fin m) ∈ J then 0 else 1) ∧ td ≤ 3 := by
    by_cases hiJ : (⟨i, hi⟩ : Fin m) ∈ J
    · rw [if_pos hiJ] at a31
      refine ⟨va, 0 + 2, Exec.iteN_f 31 3 _ skip va va 0 (by rw [a31, a3]; omega) (Exec.skip va)
        (by rw [a2, a3]; omega), fun _ _ _ => rfl, ?_, by omega⟩
      rw [if_pos hiJ, aN _ (by omega) (by omega)]
      have := hO.out ⟨i, hi⟩
      simp only [lt_irrefl, if_false] at this
      exact this
    · rw [if_neg hiJ] at a31
      have eb := exec_block O 2 3 [.nadd 30 8 14, .nstore 30 3] (by simp [Plain]) va
      have a8 : va.N 8 = 40 + m + m := by rw [aN 8 (by omega) (by omega), v8]
      have a14 : va.N 14 = i := by rw [aN 14 (by omega) (by omega), hO.n14]
      refine ⟨_, _, Exec.iteN_t 31 3 _ skip va _ _ (by rw [a31, a3]; omega) eb, fun x a b => ?_, ?_,
        by simp⟩
      · have b' : x ≠ va.N 8 + va.N 14 := by rw [a8, a14]; exact b
        simp [runB, eff, Function.update_apply, a, b']
      · rw [if_neg hiJ]
        have : 40 + m + m + i = va.N 8 + va.N 14 := by rw [a8, a14]
        rw [this]; simp [runB, eff, Function.update_apply, a3]
  obtain ⟨vd, td, ed, dN, dout, htd⟩ := hmid
  have ef := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 14 14 3) vd trivial
  set vf := eff O (.nadd 14 14 3) vd with hvf
  have fN : ∀ x, x ≠ 14 → vf.N x = vd.N x := fun x a => by simp [hvf, eff, Function.update_apply, a]
  refine ⟨vf, _, exec_seqs3 ea ed ef, ⟨?_, fun x a b c d => ?_, fun e => ?_⟩, by simp at htd ⊢; omega⟩
  · have : vf.N 14 = vd.N 14 + vd.N 3 := by simp [hvf, eff]
    rw [this, dN 14 (by omega) (by omega), dN 3 (by omega) (by omega), aN 14 (by omega) (by omega),
      a3, hO.n14]
  · rw [fN x a, dN x b (by omega), aN x b c, hO.fN x a b c d]
  · rw [fN _ (by omega)]
    by_cases he : e.val = i
    · have : e = ⟨i, hi⟩ := Fin.ext he
      subst this
      rw [dout]; simp
    · rw [dN _ (by omega) (by omega), aN _ (by omega) (by omega), hO.out e]
      by_cases h : e.val < i
      · simp [h, show e.val < i + 1 by omega]
      · simp [h, show ¬ e.val < i + 1 by omega]

theorem out_spec (O : Oracle) (u0 : Mem) (hL : Lay w xs u0) (J : Finset (Fin m))
    (hJ : Flg u0 40 J) (hz : ∀ x, 40 + m + m ≤ x → u0.N x = 0) :
    ∃ v' t1 t2, Exec O 2 3 (block [.nconst 14 0]) u0 (runB O [.nconst 14 0] u0) t1 ∧
      Exec O 2 3 (whileN 14 4 outBody) (runB O [.nconst 14 0] u0) v' t2 ∧
      v'.N 2 = 0 ∧ v'.N 3 = 1 ∧ v'.N 4 = m ∧ v'.N 8 = 40 + m + m ∧
      (∀ e : Fin m, v'.N (40 + m + m + e.val) = if e ∈ J then 0 else 1) ∧
      t1 + t2 ≤ m * 10 + 3 := by
  have e0 := exec_block O 2 3 [.nconst 14 0] (by simp [Plain]) u0
  set v0 := runB O [.nconst 14 0] u0 with hv0
  have N0 : ∀ x, x ≠ 14 → v0.N x = u0.N x := fun x a => by
    simp [hv0, runB, eff, Function.update_apply, a]
  have R0 : v0.R = u0.R := by simp [hv0, runB, eff]
  obtain ⟨v', t, e, hO, ht⟩ := for_rule O 2 3 14 4 outBody 0 m 8 (OI u0 J)
    (fun i v h => by
      rw [h.fN 2 (by omega) (by omega) (by omega) (by omega), h.fN 3 (by omega) (by omega) (by omega)
        (by omega), hL.z0, hL.z1]; omega)
    (fun i v h => by rw [h.n14]; simp)
    (fun i v h => by rw [h.fN 4 (by omega) (by omega) (by omega) (by omega), hL.hm]; simp)
    (fun i v hi h => obody_spec w xs O u0 hL J hJ i hi v h) 0 v0 (by omega)
    ⟨by simp [hv0, runB, eff], fun x a _ _ _ => N0 x a,
      fun e => by simp only [Nat.not_lt_zero, if_false]; rw [N0 _ (by omega), hz _ (by omega)]⟩
  refine ⟨v', _, t, e0, e, by rw [hO.fN 2 (by omega) (by omega) (by omega) (by omega), hL.z0],
    by rw [hO.fN 3 (by omega) (by omega) (by omega) (by omega), hL.z1],
    by rw [hO.fN 4 (by omega) (by omega) (by omega) (by omega), hL.hm],
    by rw [hO.fN 8 (by omega) (by omega) (by omega) (by omega), hL.ob],
    fun e' => by rw [hO.out e']; simp [e'.2], ?_⟩
  simp at ht ⊢; omega

end IC33P

end

-- ===== Solutions/IC33Main.lean =====
section

set_option autoImplicit false

namespace IC33P
open IdentifyControl ICRAM Code IC61P Matrix IC33 CombOpt.MatroidPolytope

lemma time33 (m k : ℕ) (hk : k ≤ m) :
    (6 * (m + (k + 1) * m) + 8 * k + 4 * m + 50) +
      (k * ((m + k) * (m * 28 + 21) + m * 27 + 34) + 2) + 1 +
      (m * ((m + k) * (m * 28 + 21) + m * 40 + 47) + 2) + (m * 10 + 3) + (m * 6 + 92) ≤
      m ^ 100000 + 100000 := by
  set Y := m + 1 with hY
  have hY1 : 1 ≤ Y := by omega
  have step1 : (6 * (m + (k + 1) * m) + 8 * k + 4 * m + 50) +
      (k * ((m + k) * (m * 28 + 21) + m * 27 + 34) + 2) + 1 +
      (m * ((m + k) * (m * 28 + 21) + m * 40 + 47) + 2) + (m * 10 + 3) + (m * 6 + 92) ≤
      (6 * (Y + (Y + 1) * Y) + 8 * Y + 4 * Y + 50) +
      (Y * ((Y + Y) * (Y * 28 + 21) + Y * 27 + 34) + 2) + 1 +
      (Y * ((Y + Y) * (Y * 28 + 21) + Y * 40 + 47) + 2) + (Y * 10 + 3) + (Y * 6 + 92) := by
    have : m ≤ Y := by omega
    have : k ≤ Y := by omega
    gcongr
  have p2 : Y ≤ Y ^ 2 := by nlinarith
  have p3 : Y ^ 2 ≤ Y ^ 3 := by nlinarith
  have p4 : Y ^ 3 ≤ Y ^ 4 := by nlinarith
  have p5 : Y ^ 4 ≤ Y ^ 5 := by nlinarith
  have step2 : (6 * (Y + (Y + 1) * Y) + 8 * Y + 4 * Y + 50) +
      (Y * ((Y + Y) * (Y * 28 + 21) + Y * 27 + 34) + 2) + 1 +
      (Y * ((Y + Y) * (Y * 28 + 21) + Y * 40 + 47) + 2) + (Y * 10 + 3) + (Y * 6 + 92) ≤
      1000 * Y ^ 5 := by
    ring_nf; nlinarith
  have step3 : 1000 * Y ^ 5 ≤ m ^ 100000 + 100000 := by
    rcases Nat.lt_or_ge m 2 with h | h
    · have : Y ≤ 2 := by omega
      have : Y ^ 5 ≤ 2 ^ 5 := Nat.pow_le_pow_left this 5
      norm_num at this; omega
    · have hYm : Y ≤ m ^ 2 := by rw [hY]; nlinarith
      have a0 : Y ^ 5 ≤ (m ^ 2) ^ 5 := Nat.pow_le_pow_left hYm 5
      have a1 : 2 ^ 10 ≤ m ^ 10 := Nat.pow_le_pow_left h 10
      have b : 1000 ≤ m ^ 10 := by norm_num at a1; omega
      have c : 1000 * Y ^ 5 ≤ m ^ 10 * (m ^ 2) ^ 5 := Nat.mul_le_mul b a0
      rw [← pow_mul, ← pow_add] at c
      norm_num at c
      have a2 : m ^ 20 ≤ m ^ 100000 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
  omega

lemma k_le_m {m k : ℕ} (xs : Fin (k + 1) → Fin m → ℝ) (h : AffineIndependent ℝ xs) : k ≤ m := by
  have := (dv_indep xs h).fintype_card_le_finrank
  simpa using this

theorem main33 :
    ∃ (P : Program) (c : ℕ), ∀ (m k : ℕ) (w : Fin m → ℝ) (xs : Fin (k + 1) → Fin m → ℝ)
      (X : Set (Fin m → ℝ)), Convex ℝ X → IsAffineBasisOf X xs →
        HaltsWithin P noOracle (basisInput w xs).1 (basisInput w xs).2 (m ^ c + c) ∧
        IsIdentifying X (outputSet P noOracle (basisInput w xs).1 (basisInput w xs).2
          (m ^ c + c) m) ∧
        ∀ S' : Finset (Fin m), IsIdentifying X S' →
          ∑ e ∈ outputSet P noOracle (basisInput w xs).1 (basisInput w xs).2 (m ^ c + c) m, w e ≤
            ∑ e ∈ S', w e := by
  refine ⟨P, 100000, fun m k w xs X hX hxs => ?_⟩
  have hAI : AffineIndependent ℝ xs := hxs.2.1
  have hkm : k ≤ m := k_le_m xs hAI
  set O := noOracle
  obtain ⟨s1, t1, e1, hD1, ht1⟩ := pro33_spec w xs O
  obtain ⟨s2, t2, e2, hD2, ht2⟩ := dphase_spec w xs O s1 hD1
  -- reset the round counter
  have e3 := exec_block O 2 3 [.nconst 26 0] (by simp [Plain]) s2
  set s3 := runB O [.nconst 26 0] s2 with hs3
  have N3 : ∀ x, x ≠ 26 → s3.N x = s2.N x := fun x a => by
    simp [hs3, runB, eff, Function.update_apply, a]
  have R3 : s3.R = s2.R := by simp [hs3, runB, eff]
  obtain ⟨cnt, hck, hG2⟩ := hD2.gs
  have hGI3 : GI w xs 0 s3 := by
    refine ⟨by simp [hs3, runB, eff], ⟨∅, ∅, cnt, by simp, ginv_empty (InAX xs) w (inax_empty xs hAI),
      by simp; omega, ?_, fun e => ?_, fun e => ?_⟩, fun x hx => ?_⟩
    · rw [nu_sj_empty, ← vd_k]
      exact gs_keep w xs hG2 (by omega) (fun x hx => by
        rcases hx with hx | hx | hx
        · unfold LayN at hx; exact N3 x (by omega)
        · exact N3 x (by omega)
        · exact N3 x (by omega)) (fun y _ => by rw [R3])
    · rw [N3 _ (by omega), hD2.hi _ (by omega)]; simp
    · rw [N3 _ (by omega), hD2.hi _ (by omega)]; simp
    · rw [N3 _ (by omega), hD2.hi _ (by omega)]
  obtain ⟨s4, t4, e4, hGI4, ht4⟩ := gphase_spec w xs O hAI s3 hGI3
  obtain ⟨P4, J, cnt4, hPc, hGInv, _, hG4, _, hFJ⟩ := hGI4.st
  have hPu : P4 = Finset.univ := Finset.eq_univ_of_card _ (by rw [hPc]; simp)
  rw [hPu] at hGInv
  have hMW : IsMaxWeightIndep (InAX xs) w J :=
    greedy_maxWeight (InAX xs) (isMatroid_AX xs hAI) w J (ginv_final (InAX xs) w hGInv)
  obtain ⟨s6, t5, t6, e5, e6, h2, h3, h4, h8, hout, ht56⟩ :=
    out_spec w xs O s4 hG4.lay J hFJ hGI4.hi
  obtain ⟨s7, t7, e7, hout7, ht7⟩ := epi_g O m (40 + m + m) s6 h2 h3 h4 h8 (by omega)
  have ex : Exec O 2 3 prog (mem33 w xs) s7
      (t1 + (t2 + (1 + (t4 + (t5 + (t6 + (t7 + 0))))))) := ex7' e1 e2 e3 e4 e5 e6 e7
  have hT : t1 + (t2 + (1 + (t4 + (t5 + (t6 + (t7 + 0)))))) ≤ m ^ 100000 + 100000 := by
    have := time33 m k hkm
    simp only [Tn] at ht1
    omega
  obtain ⟨hH, hN⟩ := run_program O 2 3 prog (basisInput w xs).1 (basisInput w xs).2 s7 _ _ ex hT
  set S := outputSet P O (basisInput w xs).1 (basisInput w xs).2 (m ^ 100000 + 100000) m with hSdef
  have hS : S = Finset.univ \ J := by
    ext e
    rw [hSdef]
    simp only [outputSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    unfold P; rw [hN, hout7 e.1 e.2, hout e]
    by_cases he : e ∈ J <;> simp [he]
  have hJ : Finset.univ \ (Finset.univ \ J) = J := by simp
  refine ⟨hH, ?_, fun S' hS' => ?_⟩
  · rw [hS, (theorem_3_2 X hX xs hxs _).2, hJ]
    exact hMW.1
  · have hI' := ((theorem_3_2 X hX xs hxs S').2).1 hS'
    have hle := hMW.2 _ hI'
    unfold weight at hle
    have h1 := Finset.sum_sdiff (f := w) (Finset.subset_univ J)
    have h2 := Finset.sum_sdiff (f := w) (Finset.subset_univ S')
    rw [hS]
    linarith

end IC33P

end

open IdentifyControl

theorem solution :
    ∃ (P : Program) (c : ℕ), ∀ (m k : ℕ) (w : Fin m → ℝ) (xs : Fin (k + 1) → Fin m → ℝ)
      (X : Set (Fin m → ℝ)), Convex ℝ X → IsAffineBasisOf X xs →
        HaltsWithin P noOracle (basisInput w xs).1 (basisInput w xs).2 (m ^ c + c) ∧
        IsIdentifying X (outputSet P noOracle (basisInput w xs).1 (basisInput w xs).2
          (m ^ c + c) m) ∧
        ∀ S' : Finset (Fin m), IsIdentifying X S' →
          ∑ e ∈ outputSet P noOracle (basisInput w xs).1 (basisInput w xs).2 (m ^ c + c) m, w e ≤
            ∑ e ∈ S', w e :=
  IC33P.main33
