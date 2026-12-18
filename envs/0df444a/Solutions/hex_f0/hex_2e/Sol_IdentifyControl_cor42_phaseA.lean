-- Prove2me | solution 1 for IdentifyControl.cor42_phaseA
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:46:18.44354+00:00
-- url     : https://prove2.me/submissions/fccfa267-6b3d-40bd-aaf0-31d82408b145

import Definitions.hex_8e.hex_d5.Def_IdentifyControl_RealRAM
import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Theorems.hex_24.hex_e0.Thm_CombOpt_MatroidPolytope_greedy_maxWeight
import Definitions.hex_d1.hex_7e.Def_IdentifyControl_AffineMatroid
import Definitions.hex_03.hex_f8.Def_IdentifyControl_RAMInputs
import Definitions.hex_b0.hex_a1.Def_IdentifyControl_Cor42Program

set_option autoImplicit false

-- ===== Solutions/ICRAM0.lean =====
section

set_option autoImplicit false

/-! # Structured programs for the real RAM, with a verified compiler -/

namespace ICRAM
open IdentifyControl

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

namespace Code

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

end ICRAM

end

-- ===== Solutions/ICRAM1.lean =====
section

set_option autoImplicit false

namespace ICRAM
open IdentifyControl Code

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

-- ===== Solutions/ICBlk.lean =====
section

set_option autoImplicit false

/-! Cheap reasoning about straight-line blocks: frame lemmas by induction on the instruction list. -/

namespace ICRAM
open IdentifyControl

/-- the instruction does not write index cell `x` -/
def NKeep (x : ℕ) : Instr → Prop
  | .nconst i _ => i ≠ x
  | .nadd i _ _ => i ≠ x
  | .nsub i _ _ => i ≠ x
  | .nload i _ => i ≠ x
  | .nstore _ _ => False
  | _ => True

lemma eff_keepN (O : Oracle) (x : ℕ) (ins : Instr) (h : NKeep x ins) (s : Mem) :
    (eff O ins s).N x = s.N x := by
  cases ins <;> simp only [NKeep] at h <;> simp only [eff] <;>
    first | rfl | exact Function.update_of_ne (Ne.symm h) _ _ | exact h.elim

lemma runB_keepN (O : Oracle) (x : ℕ) : ∀ (l : List Instr) (s : Mem), (∀ ins ∈ l, NKeep x ins) →
    (runB O l s).N x = s.N x
  | [], _, _ => rfl
  | a :: l, s, h => by
    show (runB O l (eff O a s)).N x = s.N x
    rw [runB_keepN O x l _ (fun i hi => h i (List.mem_cons_of_mem a hi)),
      eff_keepN O x a (h a List.mem_cons_self) s]

/-- the instruction does not write real cells -/
def RKeep : Instr → Prop
  | .nconst .. => True
  | .nadd .. => True
  | .nsub .. => True
  | .nload .. => True
  | .nstore .. => True
  | _ => False

lemma runB_cons' (O : Oracle) (a : Instr) (l : List Instr) (s : Mem) :
    runB O (a :: l) s = runB O l (eff O a s) := rfl

lemma eff_nadd_self (O : Oracle) (i j k : ℕ) (s : Mem) : (eff O (.nadd i j k) s).N i = s.N j + s.N k := by
  simp [eff]

lemma eff_nload_self (O : Oracle) (i j : ℕ) (s : Mem) : (eff O (.nload i j) s).N i = s.N (s.N j) := by
  simp [eff]

end ICRAM

namespace ICRAM
open IdentifyControl

lemma runB_nil' (O : Oracle) (s : Mem) : runB O [] s = s := rfl

lemma eff_keepN' {O : Oracle} {x : ℕ} {ins : Instr} (h : NKeep x ins) (s : Mem) :
    (eff O ins s).N x = s.N x := eff_keepN O x ins h s

end ICRAM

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

end IC33P

end

-- ===== Solutions/IC42V1.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2, prologue part 1: spilling the cells `0, 2, …, 46` -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P

def spillF : ℕ → List Instr := fun c => [.nadd 1 1 0, .nstore 1 c]

lemma two_step (O : Oracle) (u : Mem) (c : ℕ) (hc : c ≠ 1) (hne : u.N 1 + u.N 0 ≠ 1) :
    (runB O (spillF c) u).N 1 = u.N 1 + u.N 0 ∧
    (∀ y, y ≠ 1 → (runB O (spillF c) u).N y = if y = u.N 1 + u.N 0 then u.N c else u.N y) ∧
    (runB O (spillF c) u).R = u.R := by
  refine ⟨?_, fun y hy => ?_, by simp [spillF, runB, eff]⟩
  · simp [spillF, runB, eff, Function.update_apply]; intro h; exact absurd h.symm hne
  · simp only [spillF, runB, eff, Function.update_apply, if_neg hc, if_neg hy, if_true]

lemma spill_ind (O : Oracle) : ∀ k ≤ 45, ∀ s : Mem, s.N 0 = 1 → 64 ≤ s.N 1 →
    (runB O ((List.range' 2 k).flatMap spillF) s).N 1 = s.N 1 + k ∧
    (∀ y, y ≠ 1 → (runB O ((List.range' 2 k).flatMap spillF) s).N y =
      if s.N 1 + 1 ≤ y ∧ y < s.N 1 + 1 + k then s.N (y - s.N 1 + 1) else s.N y) ∧
    (runB O ((List.range' 2 k).flatMap spillF) s).R = s.R := by
  intro k
  induction k with
  | zero =>
    intro _ s _ _
    refine ⟨by simp [runB], fun y _ => ?_, by simp [runB]⟩
    simp [runB]
  | succ k ih =>
    intro hk s h0 h1
    obtain ⟨a1, aN, aR⟩ := ih (by omega) s h0 h1
    rw [List.range'_concat, List.flatMap_append, runB_append]
    set u := runB O ((List.range' 2 k).flatMap spillF) s with hu
    have u0 : u.N 0 = 1 := by rw [aN 0 (by omega), if_neg (by omega), h0]
    have u2k : u.N (2 + k) = s.N (2 + k) := by rw [aN _ (by omega), if_neg (by omega)]
    have hf : (List.flatMap spillF [2 + 1 * k]) = spillF (2 + k) := by simp
    rw [hf]
    obtain ⟨b1, bN, bR⟩ := two_step O u (2 + k) (by omega) (by rw [a1, u0]; omega)
    rw [a1, u0] at b1 bN
    refine ⟨by rw [b1]; omega, fun y hy => ?_, by rw [bR, aR]⟩
    rw [bN y hy]
    by_cases hyk : y = s.N 1 + k + 1
    · rw [if_pos hyk, if_pos ⟨by omega, by omega⟩, u2k]
      congr 1; omega
    · rw [if_neg hyk, aN y hy]
      by_cases hr : s.N 1 + 1 ≤ y ∧ y < s.N 1 + 1 + k
      · rw [if_pos hr, if_pos ⟨hr.1, by omega⟩]
      · rw [if_neg hr, if_neg (by omega)]

lemma dbl (O : Oracle) : ∀ k : ℕ, ∀ s : Mem,
    (runB O (List.replicate k (.nadd 1 1 1)) s).N = Function.update s.N 1 (2 ^ k * s.N 1) ∧
    (runB O (List.replicate k (.nadd 1 1 1)) s).R = s.R
  | 0, s => by simp [runB]
  | k + 1, s => by
    obtain ⟨h1, h2⟩ := dbl O k (eff O (.nadd 1 1 1) s)
    simp only [List.replicate_succ, runB, h1, h2]
    refine ⟨?_, by simp [eff]⟩
    funext y
    by_cases hy : y = 1
    · subst hy; simp [eff, pow_succ]; ring
    · simp [eff, Function.update_apply, hy]

lemma pro1_head (O : Oracle) (s : Mem) (n m : ℕ) (h0 : s.N 0 = n) (h1 : s.N 1 = m) (hn : 1 ≤ n) :
    let A := 64 * (m + n)
    let u := runB O ([.nadd 1 1 0] ++ List.replicate 6 (.nadd 1 1 1) ++ [.nstore 1 0, .nconst 0 1]) s
    u.N 0 = 1 ∧ u.N 1 = A ∧ u.N A = n ∧ (∀ y, y ≠ 0 → y ≠ 1 → y ≠ A → u.N y = s.N y) ∧ u.R = s.R := by
  intro A u
  have hA : 64 ≤ A := by simp only [A]; omega
  set u1 := runB O [.nadd 1 1 0] s with hu1
  have a1 : u1.N = Function.update s.N 1 (m + n) := by
    simp [hu1, runB, eff, h0, h1]
  have a1R : u1.R = s.R := by simp [hu1, runB, eff]
  obtain ⟨b1, b2⟩ := dbl O 6 u1
  set u2 := runB O (List.replicate 6 (.nadd 1 1 1)) u1 with hu2
  have c1 : u2.N 1 = A := by rw [b1, a1]; simp [A]
  have cN : ∀ y, y ≠ 1 → u2.N y = s.N y := fun y hy => by rw [b1, a1]; simp [hy]
  have hu : u = runB O [.nstore 1 0, .nconst 0 1] u2 := by
    show runB O _ s = _
    rw [runB_append, runB_append]
  rw [hu]
  refine ⟨by simp [runB, eff], ?_, ?_, fun y a b c => ?_, by simp [runB, eff, b2, a1R]⟩
  · simp [runB, eff, Function.update_apply, c1]; intro h; omega
  · simp [runB, eff, Function.update_apply, c1, cN 0 (by omega), h0]; omega
  · simp [runB, eff, Function.update_apply, c1, a, b, c, cN y b]

/-- the state after `pro1` -/
theorem pro1_spec (O : Oracle) (s : Mem) (n m : ℕ) (h0 : s.N 0 = n) (h1 : s.N 1 = m) (hn : 1 ≤ n) :
    let s' := runB O pro1 s
    s'.N 0 = 1 ∧ s'.N 1 = 64 * (m + n) ∧ s'.N 2 = 0 ∧ s'.N 3 = 1 ∧ s'.N 4 = 45 ∧
    s'.N (64 * (m + n)) = n ∧
    (∀ j, 1 ≤ j → j ≤ 45 → s'.N (64 * (m + n) + j) = s.N (j + 1)) ∧
    (∀ y, 5 ≤ y → y < 64 * (m + n) → s'.N y = s.N y) ∧ s'.R = s.R := by
  intro s'
  obtain ⟨u0, u1, uA, uN, uR⟩ := pro1_head O s n m h0 h1 hn
  set A := 64 * (m + n) with hAdef
  have hA : 64 ≤ A := by omega
  set l0 : List Instr := [.nadd 1 1 0] ++ List.replicate 6 (.nadd 1 1 1) ++ [.nstore 1 0, .nconst 0 1]
    with hl0
  set l2 : List Instr := [.nconst 2 0, .nconst 3 1, .nconst 4 45, .nsub 1 1 4] with hl2
  have hp : pro1 = l0 ++ (List.range' 2 45).flatMap spillF ++ l2 := rfl
  set u := runB O l0 s with hu
  obtain ⟨v1, vN, vR⟩ := spill_ind O 45 le_rfl u u0 (by rw [u1]; exact hA)
  set v := runB O ((List.range' 2 45).flatMap spillF) u with hv
  have hs' : s' = runB O l2 v := by
    show runB O pro1 s = _
    rw [hp, runB_append, runB_append]
  have wN : ∀ y, y ≠ 1 → y ≠ 2 → y ≠ 3 → y ≠ 4 → s'.N y = v.N y := fun y a b c d => by
    rw [hs']; simp [hl2, runB, eff, Function.update_apply, a, b, c, d]
  refine ⟨?_, ?_, by rw [hs']; simp [hl2, runB, eff, Function.update_apply],
    by rw [hs']; simp [hl2, runB, eff, Function.update_apply],
    by rw [hs']; simp [hl2, runB, eff, Function.update_apply], ?_, fun j hj1 hj2 => ?_,
    fun y hy1 hy2 => ?_, ?_⟩
  · rw [wN 0 (by omega) (by omega) (by omega) (by omega), vN 0 (by omega), if_neg (by omega), u0]
  · rw [hs']; simp [hl2, runB, eff, Function.update_apply, v1, u1]
  · rw [wN A (by omega) (by omega) (by omega) (by omega), vN A (by omega), if_neg (by omega), uA]
  · rw [wN _ (by omega) (by omega) (by omega) (by omega), vN _ (by omega), u1, if_pos ⟨by omega, by omega⟩,
      show A + j - A + 1 = j + 1 by omega]
    exact uN _ (by omega) (by omega) (by omega)
  · rw [wN y (by omega) (by omega) (by omega) (by omega), vN y (by omega), u1, if_neg (by omega),
      uN y (by omega) (by omega) (by omega)]
  · rw [hs']; simp [hl2, runB, eff, vR, uR]

end IC42P

end

-- ===== Solutions/IC42V2.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2, prologue part 2: recount, bases, copy of the arcs -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P

/-- the recount loop: `N5 := m + n` -/
theorem pro2_spec (O : Oracle) (s : Mem) (M : ℕ) (h1 : s.N 1 = 64 * M) (h2 : s.N 2 = 0)
    (h3 : s.N 3 = 1) :
    ∃ s' t, Exec O 2 3 pro2 s s' t ∧ s'.N 5 = M ∧
      (∀ x, x ≠ 5 → x ≠ 6 → x ≠ 7 → s'.N x = s.N x) ∧ s'.R = s.R ∧ t ≤ 4 * M + 5 := by
  set l0 : List Instr := [.nconst 5 0, .nconst 6 0, .nconst 7 64] with hl0
  have e0 := exec_block O 2 3 l0 (by simp [hl0, Plain]) s
  set u := runB O l0 s with hu
  have uN : ∀ x, x ≠ 5 → x ≠ 6 → x ≠ 7 → u.N x = s.N x := fun x a b c => by
    simp [hu, hl0, runB, eff, Function.update_apply, a, b, c]
  let Inv : Mem → Prop := fun v => v.N 6 = 64 * v.N 5 ∧ v.N 5 ≤ M ∧ v.N 7 = 64 ∧
    (∀ x, x ≠ 5 → x ≠ 6 → x ≠ 7 → v.N x = s.N x) ∧ v.R = s.R
  have hI : Inv u := ⟨by simp [hu, hl0, runB, eff, Function.update_apply],
    by simp [hu, hl0, runB, eff, Function.update_apply],
    by simp [hu, hl0, runB, eff, Function.update_apply], uN, by simp [hu, hl0, runB, eff]⟩
  obtain ⟨v, t1, e1, ⟨v6, v5, _, vN, vR⟩, hnot, ht1⟩ := while_rule O 2 3 6 1 _ 2 Inv
    (fun v => M - v.N 5)
    (fun v h => by rw [h.2.2.2.1 2 (by omega) (by omega) (by omega),
      h.2.2.2.1 3 (by omega) (by omega) (by omega), h2, h3]; omega)
    (fun v ⟨a, b, c, d, f⟩ hlt => by
      have d1 : v.N 1 = 64 * M := by rw [d 1 (by omega) (by omega) (by omega), h1]
      have d3 : v.N 3 = 1 := by rw [d 3 (by omega) (by omega) (by omega), h3]
      rw [d1, a] at hlt
      refine ⟨_, _, exec_block O 2 3 [.nadd 6 6 7, .nadd 5 5 3] (by simp [Plain]) v,
        ⟨?_, ?_, ?_, fun x p q r => ?_, by simp [runB, eff, f]⟩, ?_, by simp⟩
      · simp [runB, eff, Function.update_apply, a, c, d3]; ring
      · simp [runB, eff, Function.update_apply, d3]; omega
      · simp [runB, eff, Function.update_apply, c]
      · simp [runB, eff, Function.update_apply, p, q, d x p q r]
      · simp [runB, eff, Function.update_apply, d3]; omega) u hI
  have hv1 : v.N 1 = 64 * M := by rw [vN 1 (by omega) (by omega) (by omega), h1]
  rw [hv1, v6] at hnot
  have hM : v.N 5 = M := by omega
  have hu5 : u.N 5 = 0 := by simp [hu, hl0, runB, eff, Function.update_apply]
  refine ⟨v, _, exec_seqs2 e0 e1, hM, vN, vR, ?_⟩
  rw [hu5] at ht1; simp [hl0]; omega

/-- the bases and the copy of the arcs -/
theorem pro3cp_spec (O : Oracle) (s : Mem) (n m A : ℕ) (I : ℕ → ℕ) (hA : A = 64 * (m + n))
    (hn : 1 ≤ n) (h1 : s.N 1 = A) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h5 : s.N 5 = m + n)
    (hAn : s.N A = n) (hsp : ∀ j, 1 ≤ j → j ≤ 45 → s.N (A + j) = I (j + 1))
    (hlo : ∀ y, 47 ≤ y → y < A → s.N y = I y) :
    ∃ s' t, Exec O 2 3 (seqs [block pro3, whileN 14 41 cpBody]) s s' t ∧
      s'.N 1 = A ∧ s'.N 2 = 0 ∧ s'.N 3 = 1 ∧ s'.N 4 = n ∧ s'.N 5 = n ∧ s'.N 13 = m ∧
      s'.N 15 = I 2 ∧ s'.N 32 = I 3 ∧ s'.N 33 = A + 50 ∧ s'.N 34 = A + 50 + m ∧
      s'.N 39 = A + 50 + m + m ∧
      (∀ c, 4 ≤ c → c < 4 + m + m → s'.N (A + 46 + c) = I c) ∧ s'.R = s.R ∧
      t ≤ 20 * m + 25 := by
  have hA64 : 64 ≤ A := by omega
  have hmA : 4 + m + m < A := by omega
  have e0 := exec_block O 2 3 pro3 (by simp [pro3, Plain]) s
  set u := runB O pro3 s with hu
  have uN : ∀ x, x ≠ 12 → x ≠ 13 → x ≠ 5 → x ≠ 4 → x ≠ 37 → x ≠ 15 → x ≠ 32 → x ≠ 38 →
      x ≠ 33 → x ≠ 34 → x ≠ 39 → x ≠ 40 → x ≠ 41 → x ≠ 14 → u.N x = s.N x := by
    intro x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    simp [hu, pro3, runB, eff, Function.update_apply, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
      a12, a13, a14]
  have uR : u.R = s.R := by simp [hu, pro3, runB, eff]
  have hs1 : s.N (A + 1) = I 2 := hsp 1 le_rfl (by omega)
  have hs2 : s.N (A + 2) = I 3 := hsp 2 (by omega) (by omega)
  have q : u.N 1 = A ∧ u.N 2 = 0 ∧ u.N 3 = 1 ∧ u.N 4 = n ∧ u.N 5 = n ∧ u.N 13 = m ∧
      u.N 15 = I 2 ∧ u.N 32 = I 3 ∧ u.N 38 = A + 46 ∧ u.N 33 = A + 50 ∧ u.N 34 = A + 50 + m ∧
      u.N 39 = A + 50 + m + m ∧ u.N 40 = 47 ∧ u.N 41 = 4 + m + m ∧ u.N 14 = 4 := by
    simp (disch := omega) only [hu, pro3, runB, eff, Function.update_self, Function.update_of_ne,
      h1, h2, h3, h5, hAn, hs1, hs2]
    and_intros <;> first | trivial | omega
  obtain ⟨u1, u2, u3, u4, u5, u13, u15, u32, u38, u33, u34, u39, u40, u41, u14⟩ := q
  let Inv : ℕ → Mem → Prop := fun k v => v.N 14 = 4 + k ∧
    (∀ x, x ≠ 14 → x ≠ 42 → x ≠ 43 → x < A + 50 → v.N x = u.N x) ∧
    (∀ c, 4 ≤ c → c < 4 + k → v.N (A + 46 + c) = I c) ∧ v.R = u.R
  obtain ⟨v, t1, e1, ⟨v14, vN, vc, vR⟩, ht1⟩ := for_rule O 2 3 14 41 cpBody 4 (m + m) 7 Inv
    (fun k v h => by rw [h.2.1 2 (by omega) (by omega) (by omega) (by omega),
      h.2.1 3 (by omega) (by omega) (by omega) (by omega), u2, u3]; omega)
    (fun k v h => h.1)
    (fun k v h => by rw [h.2.1 41 (by omega) (by omega) (by omega) (by omega), u41]; omega)
    (fun k v hk ⟨a, b, c, d⟩ => by
      have v1 : v.N 1 = A := by rw [b 1 (by omega) (by omega) (by omega) (by omega), u1]
      have v2 : v.N 2 = 0 := by rw [b 2 (by omega) (by omega) (by omega) (by omega), u2]
      have v3 : v.N 3 = 1 := by rw [b 3 (by omega) (by omega) (by omega) (by omega), u3]
      have v38 : v.N 38 = A + 46 := by rw [b 38 (by omega) (by omega) (by omega) (by omega), u38]
      have v40 : v.N 40 = 47 := by rw [b 40 (by omega) (by omega) (by omega) (by omega), u40]
      -- the loaded value
      have hmid : ∃ w tw, Exec O 2 3 (iteN 14 40 (block [.nadd 42 1 14, .nsub 42 42 3, .nload 43 42])
          (block [.nload 43 14])) v w tw ∧ w.N 43 = I (4 + k) ∧
          (∀ x, x ≠ 42 → x ≠ 43 → w.N x = v.N x) ∧ w.R = v.R ∧ tw ≤ 4 := by
        by_cases hc : 4 + k < 47
        · have ex := exec_block O 2 3 [.nadd 42 1 14, .nsub 42 42 3, .nload 43 42]
            (by simp [Plain]) v
          refine ⟨_, _, Exec.iteN_t 14 40 _ _ v _ _ (by rw [a, v40]; exact hc) ex, ?_,
            fun x p q => by simp [runB, eff, Function.update_apply, p, q],
            by simp [runB, eff], by simp⟩
          have : v.N (A + (3 + k)) = I (4 + k) := by
            rw [b _ (by omega) (by omega) (by omega) (by omega), uN _ (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega), hsp _ (by omega) (by omega)]
            congr 1; omega
          simp [runB, eff, Function.update_apply, v1, a, v3]
          split_ifs <;> first | omega | (rw [show A + (4 + k) - 1 = A + (3 + k) by omega]; exact this) | exact this
        · have ex := exec_block O 2 3 [.nload 43 14] (by simp [Plain]) v
          refine ⟨_, _, Exec.iteN_f 14 40 _ _ v _ _ (by rw [a, v40]; exact hc) ex
            (by simp [runB, eff, Function.update_apply, v2, v3]), ?_,
            fun x p q => by simp [runB, eff, Function.update_apply, q],
            by simp [runB, eff], by simp⟩
          simp [runB, eff, Function.update_apply, a]
          rw [b _ (by omega) (by omega) (by omega) (by omega), uN _ (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega), hlo _ (by omega) (by omega)]
      obtain ⟨w, tw, ew, w43, wN, wR, htw⟩ := hmid
      have ex2 := exec_block O 2 3 [.nadd 42 38 14, .nstore 42 43, .nadd 14 14 3] (by simp [Plain]) w
      have w14 : w.N 14 = 4 + k := by rw [wN 14 (by omega) (by omega), a]
      have w38 : w.N 38 = A + 46 := by rw [wN 38 (by omega) (by omega), v38]
      have w3 : w.N 3 = 1 := by rw [wN 3 (by omega) (by omega), v3]
      refine ⟨_, _, exec_seqs2 ew ex2, ⟨?_, fun x p q r hx => ?_, fun c' hc1 hc2 => ?_, ?_⟩, ?_⟩
      · simp [runB, eff, Function.update_apply, w14, w3, w38]; split_ifs <;> omega
      · simp [runB, eff, Function.update_apply, p, q, w14, w38]
        rw [if_neg (by omega), wN x q r, b x p q r hx]
      · simp [runB, eff, Function.update_apply, w14, w38]
        by_cases hcc : c' = 4 + k
        · subst hcc; simp [w43]; intro h; omega
        · rw [if_neg hcc, if_neg (by omega), wN _ (by omega) (by omega), c c' hc1 (by omega)]
          rw [if_neg (by omega)]
      · simp [runB, eff, wR, d]
      · simp at htw ⊢; omega) 0 u (by omega) ⟨by rw [u14], fun _ _ _ _ _ => rfl,
        fun c h1 h2 => absurd h2 (by omega), rfl⟩
  refine ⟨v, _, exec_seqs2 e0 e1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c h1 h2 => vc c h1 (by omega), by rw [vR, uR], ?_⟩
  · rw [vN 1 (by omega) (by omega) (by omega) (by omega), u1]
  · rw [vN 2 (by omega) (by omega) (by omega) (by omega), u2]
  · rw [vN 3 (by omega) (by omega) (by omega) (by omega), u3]
  · rw [vN 4 (by omega) (by omega) (by omega) (by omega), u4]
  · rw [vN 5 (by omega) (by omega) (by omega) (by omega), u5]
  · rw [vN 13 (by omega) (by omega) (by omega) (by omega), u13]
  · rw [vN 15 (by omega) (by omega) (by omega) (by omega), u15]
  · rw [vN 32 (by omega) (by omega) (by omega) (by omega), u32]
  · rw [vN 33 (by omega) (by omega) (by omega) (by omega), u33]
  · rw [vN 34 (by omega) (by omega) (by omega) (by omega), u34]
  · rw [vN 39 (by omega) (by omega) (by omega) (by omega), u39]
  have hl : pro3.length = 19 := rfl
  rw [hl]; simp only [Nat.sub_zero] at ht1; omega

end IC42P

end

-- ===== Solutions/IC42V3.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2, prologue part 3: weights, bases, the layout after the prologue -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P

def LayN (x : ℕ) : Prop :=
  (2 ≤ x ∧ x ≤ 9) ∨ x = 13 ∨ x = 15 ∨ x = 24 ∨ x = 25 ∨ (32 ≤ x ∧ x ≤ 36)

lemma lay_keep {n m A sv tv : ℕ} {tl hd : ℕ → ℕ} {w : ℕ → ℝ} {s s' : Mem}
    (h : Lay n m A sv tv tl hd w s) (hN : ∀ x, LayN x → s'.N x = s.N x)
    (hR : ∀ y, (y ≤ 1 ∨ (m + 16 ≤ y ∧ y < m + 16 + m)) → s'.R y = s.R y)
    (hA : ∀ y, A + 50 ≤ y → y < A + 50 + m + m → s'.N y = s.N y) : Lay n m A sv tv tl hd w s' := by
  have n : ∀ x, LayN x → s'.N x = s.N x := hN
  refine ⟨h.ha, h.hn, by rw [n 2 (by simp [LayN]), h.z0], by rw [n 3 (by simp [LayN]), h.z1],
    by rw [n 4 (by simp [LayN]), h.d4], by rw [n 5 (by simp [LayN]), h.n5],
    by rw [n 6 (by simp [LayN]), h.wb], by rw [n 7 (by simp [LayN]), h.ub],
    by rw [n 8 (by simp [LayN]), h.ob], by rw [n 9 (by simp [LayN]), h.rr],
    by rw [n 13 (by simp [LayN]), h.m13], by rw [n 15 (by simp [LayN]), h.s15],
    by rw [n 24 (by simp [LayN]), h.jb], by rw [n 25 (by simp [LayN]), h.pb],
    by rw [n 32 (by simp [LayN]), h.t32], by rw [n 33 (by simp [LayN]), h.tb],
    by rw [n 34 (by simp [LayN]), h.hb], by rw [n 35 (by simp [LayN]), h.rmb],
    by rw [n 36 (by simp [LayN]), h.db], by rw [hR 0 (Or.inl (by omega)), h.r0],
    by rw [hR 1 (Or.inl (by omega)), h.r1], fun e he => ?_, fun e he => ?_, fun e he => ?_⟩
  · rw [hR _ (Or.inr ⟨by omega, by omega⟩), h.wt e he]
  · rw [hA _ (by omega) (by omega), h.tl e he]
  · rw [hA _ (by omega) (by omega), h.hd e he]

lemma exec7 {O : Oracle} {a b : ℕ} {c1 c2 c3 c4 c5 c6 c7 : Code} {s s1 s2 s3 s4 s5 s6 s7 : Mem}
    {t1 t2 t3 t4 t5 t6 t7 : ℕ} (h1 : Exec O a b c1 s s1 t1) (h2 : Exec O a b c2 s1 s2 t2)
    (h3 : Exec O a b c3 s2 s3 t3) (h4 : Exec O a b c4 s3 s4 t4) (h5 : Exec O a b c5 s4 s5 t5)
    (h6 : Exec O a b c6 s5 s6 t6) (h7 : Exec O a b c7 s6 s7 t7) :
    Exec O a b (seqs [c1, c2, c3, c4, c5, c6, c7]) s s7
      (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + 0))))))) :=
  exec_seq' h1 (exec_seq' h2 (exec_seq' h3 (exec_seq' h4 (exec_seq' h5 (exec_seq' h6
    (exec_seq' h7 (Exec.skip _)))))))

/-- weights and the remaining bases -/
theorem pro4_spec (O : Oracle) (s : Mem) (n m A : ℕ) (W : ℕ → ℝ) (hA : 64 ≤ A) (hmA : m + m < A)
    (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h4 : s.N 4 = n) (h5 : s.N 5 = n) (h13 : s.N 13 = m)
    (h39 : s.N 39 = A + 50 + m + m) (hW : ∀ e < m, s.R e = W e) :
    ∃ s' t, Exec O 2 3 pro4 s s' t ∧ s'.N 6 = m + 16 ∧ s'.N 7 = m + 16 + m ∧
      s'.N 9 = RRa n m ∧ s'.N 35 = RMBa m A ∧ s'.N 36 = DBa n m A ∧ s'.N 24 = JBa n m A ∧
      s'.N 25 = PBa n m A ∧ s'.N 8 = OBa n m A ∧ s'.R 0 = 0 ∧ s'.R 1 = 1 ∧
      (∀ e < m, s'.R (m + 16 + e) = W e) ∧
      (∀ x, x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 14 → x ≠ 19 → x ≠ 24 → x ≠ 25 → x ≠ 35 →
        x ≠ 36 → x ≠ 41 → s'.N x = s.N x) ∧
      t ≤ 10 * m + 4 * n + 30 := by
  -- block 1
  set l1 : List Instr := [.nconst 41 16, .nadd 6 13 41, .nconst 14 0] with hl1
  have e1 := exec_block O 2 3 l1 (by simp [hl1, Plain]) s
  set s1 := runB O l1 s with hs1
  have N1 : ∀ x, x ≠ 41 → x ≠ 6 → x ≠ 14 → s1.N x = s.N x := fun x a b c => by
    simp [hs1, hl1, runB, eff, Function.update_apply, a, b, c]
  have a6 : s1.N 6 = m + 16 := by simp [hs1, hl1, runB, eff, Function.update_apply, h13]
  have a14 : s1.N 14 = 0 := by simp [hs1, hl1, runB, eff, Function.update_apply]
  have R1 : s1.R = s.R := by simp [hs1, hl1, runB, eff]
  -- loop 1: copy the weights
  let Inv1 : ℕ → Mem → Prop := fun i u => u.N 14 = i ∧ (∀ x, x ≠ 14 → x ≠ 19 → u.N x = s1.N x) ∧
    (∀ e < i, u.R (m + 16 + e) = W e) ∧ (∀ y, 1 ≤ y → y < m + 16 → u.R y = s.R y) ∧
    (i = 0 → u.R 0 = s.R 0)
  obtain ⟨s2, t2, e2, ⟨_, N2, W2, _, _⟩, ht2⟩ := for_rule O 2 3 14 13 _ 0 m 4 Inv1
    (fun i u h => by rw [h.2.1 2 (by omega) (by omega), h.2.1 3 (by omega) (by omega),
      N1 2 (by omega) (by omega) (by omega), N1 3 (by omega) (by omega) (by omega), h2, h3]; omega)
    (fun i u h => by rw [h.1]; simp)
    (fun i u h => by rw [h.2.1 13 (by omega) (by omega), N1 13 (by omega) (by omega) (by omega), h13]; simp)
    (fun i u hi ⟨a, b, c, d, f⟩ => by
      have u6 : u.N 6 = m + 16 := by rw [b 6 (by omega) (by omega), a6]
      have u3 : u.N 3 = 1 := by rw [b 3 (by omega) (by omega), N1 3 (by omega) (by omega) (by omega), h3]
      have src : u.R i = W i := by
        rcases Nat.eq_zero_or_pos i with h | h
        · subst h; rw [f rfl, hW 0 hi]
        · rw [d i h (by omega), hW i hi]
      refine ⟨_, 4, exec_block O 2 3 [.rload 0 14, .nadd 19 6 14, .rstore 19 0, .nadd 14 14 3]
        (by simp [Plain]) u, ⟨?_, fun x p q => ?_, fun e he => ?_, fun y hy1 hy2 => ?_,
        fun h => absurd h (by omega)⟩, le_refl _⟩
      · simp [runB, eff, Function.update_apply, a, u3]
      · simp [runB, eff, Function.update_apply, p, q, b x p q]
      · simp [runB, eff, Function.update_apply, a, u6]
        by_cases he' : e = i
        · subst he'; simp [src]
        · rw [if_neg he', c e (by omega)]
      · simp [runB, eff, Function.update_apply, a, u6]
        rw [if_neg (by omega), if_neg (by omega), d y hy1 hy2]) 0 s1 (by omega)
    ⟨a14, fun _ _ _ => rfl, fun e he => absurd he (by omega), fun y _ _ => by rw [R1],
      fun _ => by rw [R1]⟩
  -- block 3
  set l3 : List Instr := [.rconst 0 0, .rconst 1 1, .nadd 7 6 13, .nadd 9 7 2, .nconst 14 0]
    with hl3
  have e3 := exec_block O 2 3 l3 (by simp [hl3, Plain]) s2
  set s3 := runB O l3 s2 with hs3
  have b6 : s2.N 6 = m + 16 := by rw [N2 6 (by omega) (by omega), a6]
  have b13 : s2.N 13 = m := by rw [N2 13 (by omega) (by omega), N1 13 (by omega) (by omega) (by omega), h13]
  have b2 : s2.N 2 = 0 := by rw [N2 2 (by omega) (by omega), N1 2 (by omega) (by omega) (by omega), h2]
  have b3 : s2.N 3 = 1 := by rw [N2 3 (by omega) (by omega), N1 3 (by omega) (by omega) (by omega), h3]
  have b4 : s2.N 4 = n := by rw [N2 4 (by omega) (by omega), N1 4 (by omega) (by omega) (by omega), h4]
  have N3 : ∀ x, x ≠ 7 → x ≠ 9 → x ≠ 14 → s3.N x = s2.N x := fun x a b c => by
    simp [hs3, hl3, runB, eff, Function.update_apply, a, b, c]
  have c7 : s3.N 7 = m + 16 + m := by simp [hs3, hl3, runB, eff, Function.update_apply, b6, b13]
  have c9 : s3.N 9 = m + 16 + m := by simp [hs3, hl3, runB, eff, Function.update_apply, b6, b13, b2]
  have c14 : s3.N 14 = 0 := by simp [hs3, hl3, runB, eff, Function.update_apply]
  have cR : ∀ y, 2 ≤ y → s3.R y = s2.R y := fun y hy => by
    simp [hs3, hl3, runB, eff, Function.update_apply, show y ≠ 0 by omega, show y ≠ 1 by omega]
  have c0 : s3.R 0 = 0 := by simp [hs3, hl3, runB, eff, Function.update_apply]
  have c1 : s3.R 1 = 1 := by simp [hs3, hl3, runB, eff, Function.update_apply]
  -- loop 2: RR := UB + m n
  let Inv2 : ℕ → Mem → Prop := fun i u => u.N 14 = i ∧ u.N 9 = m + 16 + m + i * n ∧
    (∀ x, x ≠ 14 → x ≠ 9 → u.N x = s3.N x) ∧ u.R = s3.R
  obtain ⟨s4, t4, e4, ⟨_, d9, N4, R4⟩, ht4⟩ := for_rule O 2 3 14 13 _ 0 m 2 Inv2
    (fun i u h => by rw [h.2.2.1 2 (by omega) (by omega), h.2.2.1 3 (by omega) (by omega),
      N3 2 (by omega) (by omega) (by omega), N3 3 (by omega) (by omega) (by omega), b2, b3]; omega)
    (fun i u h => by rw [h.1]; simp)
    (fun i u h => by rw [h.2.2.1 13 (by omega) (by omega), N3 13 (by omega) (by omega) (by omega), b13]; simp)
    (fun i u hi ⟨a, b, c, d⟩ => by
      refine ⟨_, _, exec_block O 2 3 [.nadd 9 9 4, .nadd 14 14 3] (by simp [Plain]) u,
        ⟨?_, ?_, ?_, ?_⟩, by simp⟩
      · simp [runB, eff, Function.update_apply, a, c 3 (by omega) (by omega),
          N3 3 (by omega) (by omega) (by omega), b3]
      · simp [runB, eff, Function.update_apply, b, c 4 (by omega) (by omega),
          N3 4 (by omega) (by omega) (by omega), b4]; ring
      · intro x p q; simp [runB, eff, Function.update_apply, p, q, c x p q]
      · simp [runB, eff, d]) 0 s3 (by omega) ⟨c14, by simp [c9], fun _ _ _ => rfl, rfl⟩
  -- block 5
  set l5 : List Instr := [.nadd 35 39 2, .nadd 36 35 2, .nconst 14 0] with hl5
  have e5 := exec_block O 2 3 l5 (by simp [hl5, Plain]) s4
  set s5 := runB O l5 s4 with hs5
  have g : ∀ x, x ≠ 14 → x ≠ 9 → x ≠ 7 → x ≠ 19 → x ≠ 6 → x ≠ 41 → s4.N x = s.N x :=
    fun x a b c d f g => by
      rw [N4 x a b, N3 x c b a, N2 x a d, N1 x g f a]
  have N5 : ∀ x, x ≠ 35 → x ≠ 36 → x ≠ 14 → s5.N x = s4.N x := fun x a b c => by
    simp [hs5, hl5, runB, eff, Function.update_apply, a, b, c]
  have f35 : s5.N 35 = RMBa m A := by
    simp [hs5, hl5, runB, eff, Function.update_apply,
      g 39 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h39,
      g 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h2]
  have f36 : s5.N 36 = RMBa m A := by
    simp [hs5, hl5, runB, eff, Function.update_apply,
      g 39 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h39,
      g 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h2]
  have f14 : s5.N 14 = 0 := by simp [hs5, hl5, runB, eff, Function.update_apply]
  -- loop 3: DB := RMB + n n
  let Inv3 : ℕ → Mem → Prop := fun i u => u.N 14 = i ∧ u.N 36 = RMBa m A + i * n ∧
    (∀ x, x ≠ 14 → x ≠ 36 → u.N x = s5.N x) ∧ u.R = s5.R
  have f2 : s5.N 2 = 0 := by
    rw [N5 2 (by omega) (by omega) (by omega), g 2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), h2]
  have f3 : s5.N 3 = 1 := by
    rw [N5 3 (by omega) (by omega) (by omega), g 3 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), h3]
  have f5 : s5.N 5 = n := by
    rw [N5 5 (by omega) (by omega) (by omega), g 5 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), h5]
  obtain ⟨s6, t6, e6, ⟨_, k36, N6, R6⟩, ht6⟩ := for_rule O 2 3 14 5 _ 0 n 2 Inv3
    (fun i u h => by rw [h.2.2.1 2 (by omega) (by omega), h.2.2.1 3 (by omega) (by omega), f2, f3]; omega)
    (fun i u h => by rw [h.1]; simp)
    (fun i u h => by rw [h.2.2.1 5 (by omega) (by omega), f5]; simp)
    (fun i u hi ⟨a, b, c, d⟩ => by
      refine ⟨_, _, exec_block O 2 3 [.nadd 36 36 5, .nadd 14 14 3] (by simp [Plain]) u,
        ⟨?_, ?_, ?_, ?_⟩, by simp⟩
      · simp [runB, eff, Function.update_apply, a, c 3 (by omega) (by omega), f3]
      · simp [runB, eff, Function.update_apply, b, c 5 (by omega) (by omega), f5]; ring
      · intro x p q; simp [runB, eff, Function.update_apply, p, q, c x p q]
      · simp [runB, eff, d]) 0 s5 (by omega) ⟨f14, by simp [f36], fun _ _ _ => rfl, rfl⟩
  -- block 7
  set l7 : List Instr := [.nadd 24 36 13, .nadd 25 24 13, .nadd 8 25 13] with hl7
  have e7 := exec_block O 2 3 l7 (by simp [hl7, Plain]) s6
  set s7 := runB O l7 s6 with hs7
  have k13 : s6.N 13 = m := by
    rw [N6 13 (by omega) (by omega), N5 13 (by omega) (by omega) (by omega),
      g 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h13]
  have N7 : ∀ x, x ≠ 24 → x ≠ 25 → x ≠ 8 → s7.N x = s6.N x := fun x a b c => by
    simp [hs7, hl7, runB, eff, Function.update_apply, a, b, c]
  have R7 : s7.R = s6.R := by simp [hs7, hl7, runB, eff]
  have N76 : ∀ x, x ≠ 24 → x ≠ 25 → x ≠ 8 → x ≠ 14 → x ≠ 36 → x ≠ 35 → s7.N x = s4.N x :=
    fun x a b c d f g => by rw [N7 x a b c, N6 x d f, N5 x g f d]
  have hR : ∀ y, s7.R y = s4.R y := fun y => by
    rw [R7, R6]; simp [hs5, hl5, runB, eff]
  have hR4 : ∀ y, s4.R y = s3.R y := fun y => by rw [R4]
  refine ⟨s7, _, exec7 e1 e2 e3 e4 e5 e6 e7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun e he => ?_, fun x p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 => ?_, ?_⟩
  · rw [N76 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      N4 6 (by omega) (by omega), N3 6 (by omega) (by omega) (by omega), b6]
  · rw [N76 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      N4 7 (by omega) (by omega), c7]
  · rw [N76 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), d9]
  · rw [N7 35 (by omega) (by omega) (by omega), N6 35 (by omega) (by omega), f35]
  · rw [N7 36 (by omega) (by omega) (by omega), k36]
  · simp [hs7, hl7, runB, eff, Function.update_apply, k36, k13]
  · simp [hs7, hl7, runB, eff, Function.update_apply, k36, k13]
  · simp [hs7, hl7, runB, eff, Function.update_apply, k36, k13]
  · rw [hR, hR4, c0]
  · rw [hR, hR4, c1]
  · rw [hR, hR4, cR _ (by omega), W2 e he]
  · rw [N76 x p7 p8 p3 p5 p10 p9, g x p5 p4 p2 p6 p1 p11]
  · simp [hl1, hl3, hl5, hl7] at ht2 ht4 ht6 ⊢; omega

/-- **The prologue.** -/
theorem pro_spec (O : Oracle) (s0 : Mem) (n m : ℕ) (h0 : s0.N 0 = n) (h1 : s0.N 1 = m)
    (hn : 1 ≤ n) :
    ∃ s' t, Exec O 2 3 pro s0 s' t ∧
      Lay n m (64 * (m + n)) (s0.N 2) (s0.N 3) (fun e => s0.N (4 + e)) (fun e => s0.N (4 + m + e))
        (fun e => s0.R e) s' ∧ t ≤ 40 * (m + n) + 200 := by
  set A := 64 * (m + n) with hAdef
  have hA : 64 ≤ A := by omega
  have hmA : 4 + m + m < A := by omega
  obtain ⟨p0, p1, p2, p3, p4, pA, psp, plo, pR⟩ := pro1_spec O s0 n m h0 h1 hn
  set s1 := runB O pro1 s0 with hs1
  have hP : ∀ x ∈ pro1, Plain x := by
    intro x hx
    cases x <;> simp_all [Plain, pro1, spillL, spillF]
  have e1 := exec_block O 2 3 pro1 hP s0
  rw [← hs1] at e1
  obtain ⟨s2, t2, e2, q5, qN, qR, ht2⟩ := pro2_spec O s1 (m + n) (by rw [p1]) p2 p3
  obtain ⟨s3, t3, e3, r1, r2, r3, r4, r5, r13, r15, r32, r33, r34, r39, rc, rR, ht3⟩ :=
    pro3cp_spec O s2 n m A s0.N hAdef hn (by rw [qN 1 (by omega) (by omega) (by omega), p1])
      (by rw [qN 2 (by omega) (by omega) (by omega), p2])
      (by rw [qN 3 (by omega) (by omega) (by omega), p3]) q5
      (by rw [qN A (by omega) (by omega) (by omega), pA])
      (fun j hj1 hj2 => by rw [qN _ (by omega) (by omega) (by omega), psp j hj1 hj2])
      (fun y hy1 hy2 => by rw [qN _ (by omega) (by omega) (by omega), plo y (by omega) hy2])
  obtain ⟨s4, t4, e4, w6, w7, w9, w35, w36, w24, w25, w8, w0, w1, wW, wN, ht4⟩ :=
    pro4_spec O s3 n m A (fun e => s0.R e) hA (by omega) r2 r3 r4 r5 r13 r39
      (fun e he => by rw [rR, qR, pR])
  have ex : Exec O 2 3 pro s0 s4 (pro1.length + (t2 + (t3 + (t4 + 0)))) :=
    exec_seq' e1 (exec_seq' e2 (exec_seq' e3 (exec_seq' e4 (Exec.skip _))))
  refine ⟨s4, _, ex, ⟨hAdef, hn, ?_, ?_, ?_, ?_, w6, w7, w8, w9, ?_, ?_, w24, w25, ?_, ?_, ?_, w35,
    w36, w0, w1, wW, fun e he => ?_, fun e he => ?_⟩, ?_⟩
  · rw [wN 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega), r2]
  · rw [wN 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega), r3]
  · rw [wN 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega), r4]
  · rw [wN 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega), r5]
  · rw [wN 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega), r13]
  · rw [wN 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega), r15]
  · rw [wN 32 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega), r32]
  · rw [wN 33 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega), r33]
  · rw [wN 34 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega), r34]
  · rw [wN _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega), show A + 50 + e = A + 46 + (4 + e) by omega,
      rc _ (by omega) (by omega)]
  · rw [wN _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega), show A + 50 + m + e = A + 46 + (4 + m + e) by omega,
      rc _ (by omega) (by omega)]
  · have : pro1.length = 103 := rfl
    rw [this]; omega

end IC42P

end

-- ===== Solutions/IC42V4.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2: initialisation of the reachability matrix -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P

lemma cell_lt {n u v : ℕ} (hu : u < n) (hv : v < n) : u * n + v < n * n := by
  have : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n hu
  rw [Nat.add_mul, one_mul] at this; omega

lemma cell_inj {n u v u' v' : ℕ} (hv : v < n) (hv' : v' < n) (h : u * n + v = u' * n + v') :
    u = u' ∧ v = v' := by
  have hn : 0 < n := by omega
  have h1 : (u * n + v) / n = u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hv, zero_add]
  have h2 : (u' * n + v') / n = u' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hv', zero_add]
  have hu : u = u' := by rw [← h1, ← h2, h]
  subst hu
  exact ⟨rfl, by omega⟩

lemma exec_seqs4' {O : Oracle} {a b : ℕ} {c1 c2 c3 c4 : Code} {s s1 s2 s3 s4 : Mem}
    {t1 t2 t3 t4 : ℕ} (h1 : Exec O a b c1 s s1 t1) (h2 : Exec O a b c2 s1 s2 t2)
    (h3 : Exec O a b c3 s2 s3 t3) (h4 : Exec O a b c4 s3 s4 t4) :
    Exec O a b (seqs [c1, c2, c3, c4]) s s4 (t1 + (t2 + (t3 + (t4 + 0)))) :=
  exec_seq' h1 (exec_seq' h2 (exec_seq' h3 (exec_seq' h4 (Exec.skip _))))

/-- registers changed by the reachability and `D` phases -/
def TmpR (x : ℕ) : Prop :=
  x = 14 ∨ x = 26 ∨ x = 27 ∨ x = 28 ∨ x = 30 ∨ (37 ≤ x ∧ x ≤ 46)

lemma layN_tmp {x : ℕ} (h : LayN x) : ¬ TmpR x := by
  unfold LayN at h; unfold TmpR; omega

/-- the frame of the reachability phase: only temporaries and the cells in `[lo, hi)` change -/
def FrM (lo hi : ℕ) (u s : Mem) : Prop :=
  (∀ y, ¬ TmpR y → (y < lo ∨ hi ≤ y) → s.N y = u.N y) ∧ s.R = u.R

lemma frM_trans {lo hi : ℕ} {u v w : Mem} (h1 : FrM lo hi u v) (h2 : FrM lo hi v w) :
    FrM lo hi u w :=
  ⟨fun y a b => by rw [h2.1 y a b, h1.1 y a b], by rw [h2.2, h1.2]⟩

lemma lay_frM {n m A sv tv : ℕ} {tl hd : ℕ → ℕ} {w : ℕ → ℝ} {u s : Mem}
    (h : Lay n m A sv tv tl hd w u) (hf : FrM (RMBa m A) (DBa n m A) u s) :
    Lay n m A sv tv tl hd w s :=
  lay_keep h (fun x hx => hf.1 x (layN_tmp hx) (Or.inl (by
      unfold LayN at hx; simp only [RMBa]; have := h.ha; omega)))
    (fun y _ => by rw [hf.2])
    (fun y h1 h2 => hf.1 y (by unfold TmpR; have := h.ha; omega) (Or.inl (by simp only [RMBa]; omega)))

/-- the matrix value -/
def rmv (n m A : ℕ) (s : Mem) (u v : ℕ) : ℕ := s.N (RMBa m A + u * n + v)

theorem rinit_spec (O : Oracle) {n m A sv tv : ℕ} {tl hd : ℕ → ℕ} {w : ℕ → ℝ} (u : Mem)
    (hL : Lay n m A sv tv tl hd w u) :
    ∃ s t, Exec O 2 3 rinit u s t ∧ FrM (RMBa m A) (DBa n m A) u s ∧
      (∀ a b, a < n → b < n → rmv n m A s a b = if a = b then 1 else 0) ∧
      t ≤ 4 * (n * n) + 5 * n + 10 := by
  have hA := hL.ha
  have hn1 := hL.hn
  have hR : RMBa m A = A + 50 + m + m := rfl
  have hD : DBa n m A = RMBa m A + n * n := rfl
  have hA64 : 64 ≤ A := by omega
  -- block 1
  have e1 := exec_block O 2 3 [.nadd 37 35 2] (by simp [Plain]) u
  set u1 := runB O [.nadd 37 35 2] u with hu1
  have f1 : FrM (RMBa m A) (DBa n m A) u u1 := ⟨fun y a _ => by
    simp [hu1, runB, eff, Function.update_apply, show y ≠ 37 by unfold TmpR at a; omega],
    by simp [hu1, runB, eff]⟩
  have a37 : u1.N 37 = RMBa m A := by simp [hu1, runB, eff, hL.rmb, hL.z0]
  -- zero loop
  let Inv1 : ℕ → Mem → Prop := fun k v => v.N 37 = RMBa m A + k ∧
    FrM (RMBa m A) (DBa n m A) u v ∧ (∀ y, RMBa m A ≤ y → y < RMBa m A + k → v.N y = 0) ∧
    (∀ y, RMBa m A + k ≤ y → v.N y = u.N y)
  obtain ⟨v1, t2, e2, ⟨_, f2, z2, _⟩, ht2⟩ := for_rule O 2 3 37 36 _ (RMBa m A) (n * n) 2 Inv1
    (fun k v h => by
      rw [h.2.1.1 2 (by unfold TmpR; omega) (Or.inl (by omega)),
        h.2.1.1 3 (by unfold TmpR; omega) (Or.inl (by omega)), hL.z0, hL.z1]; omega)
    (fun k v h => h.1)
    (fun k v h => by rw [h.2.1.1 36 (by unfold TmpR; omega) (Or.inl (by omega)), hL.db])
    (fun k v hk ⟨a, b, c, d⟩ => by
      have v2 : v.N 2 = 0 := by rw [b.1 2 (by unfold TmpR; omega) (Or.inl (by omega)), hL.z0]
      have v3 : v.N 3 = 1 := by rw [b.1 3 (by unfold TmpR; omega) (Or.inl (by omega)), hL.z1]
      refine ⟨_, _, exec_block O 2 3 [.nstore 37 2, .nadd 37 37 3] (by simp [Plain]) v,
        ⟨?_, ⟨fun y p q => ?_, by simp [runB, eff, b.2]⟩, fun y p q => ?_, fun y p => ?_⟩, by simp⟩
      · simp only [runB, eff]; rw [a]
        simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        rw [v3]; omega
      · have : y ≠ 37 := by unfold TmpR at p; omega
        simp only [runB, eff]; rw [a]
        simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        exact b.1 y p q
      · simp only [runB, eff]; rw [a]
        by_cases hy : y = RMBa m A + k
        · subst hy
          simp (disch := omega) only [Function.update_self, Function.update_of_ne]
          exact v2
        · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
          exact c y p (by omega)
      · simp only [runB, eff]; rw [a]
        simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        exact d y (by omega)) 0 u1 (by omega)
    ⟨by rw [a37]; simp, f1, fun y p q => absurd q (by omega), fun y p => by
      simp only [hu1, runB, eff]
      simp (disch := omega) only [Function.update_self, Function.update_of_ne]⟩
  -- block 3
  have e3 := exec_block O 2 3 [.nadd 37 35 2, .nadd 41 5 3, .nconst 14 0] (by simp [Plain]) v1
  set u3 := runB O [.nadd 37 35 2, .nadd 41 5 3, .nconst 14 0] v1 with hu3
  have g : ∀ x, x ≠ 37 → x ≠ 41 → x ≠ 14 → u3.N x = v1.N x := fun x a b c => by
    simp [hu3, runB, eff, Function.update_apply, a, b, c]
  have w35 : v1.N 35 = RMBa m A := by rw [f2.1 35 (by unfold TmpR; omega) (Or.inl (by omega)), hL.rmb]
  have w5 : v1.N 5 = n := by rw [f2.1 5 (by unfold TmpR; omega) (Or.inl (by omega)), hL.n5]
  have w2 : v1.N 2 = 0 := by rw [f2.1 2 (by unfold TmpR; omega) (Or.inl (by omega)), hL.z0]
  have w3 : v1.N 3 = 1 := by rw [f2.1 3 (by unfold TmpR; omega) (Or.inl (by omega)), hL.z1]
  have b37 : u3.N 37 = RMBa m A := by simp [hu3, runB, eff, Function.update_apply, w35, w2]
  have b41 : u3.N 41 = n + 1 := by simp [hu3, runB, eff, Function.update_apply, w5, w3]
  have b14 : u3.N 14 = 0 := by simp [hu3, runB, eff, Function.update_apply]
  have f3 : FrM (RMBa m A) (DBa n m A) u u3 := frM_trans f2 ⟨fun y a _ => g y
    (by unfold TmpR at a; omega) (by unfold TmpR at a; omega) (by unfold TmpR at a; omega),
    by simp [hu3, runB, eff]⟩
  -- diagonal loop
  let Inv2 : ℕ → Mem → Prop := fun k v => v.N 14 = k ∧ v.N 37 = RMBa m A + k * (n + 1) ∧
    v.N 41 = n + 1 ∧ FrM (RMBa m A) (DBa n m A) u v ∧
    (∀ y, RMBa m A ≤ y → y < DBa n m A →
      v.N y = if ∃ j < k, y = RMBa m A + j * n + j then 1 else 0)
  have hdiag : ∀ j < n, RMBa m A + j * n + j < DBa n m A := fun j hj => by
    have := cell_lt hj hj; simp only [DBa]; omega
  obtain ⟨v2, t4, e4, ⟨_, _, _, f4, z4⟩, ht4⟩ := for_rule O 2 3 14 5 _ 0 n 3 Inv2
    (fun k v h => by
      rw [h.2.2.2.1.1 2 (by unfold TmpR; omega) (Or.inl (by omega)),
        h.2.2.2.1.1 3 (by unfold TmpR; omega) (Or.inl (by omega)), hL.z0, hL.z1]; omega)
    (fun k v h => by rw [h.1]; simp)
    (fun k v h => by rw [h.2.2.2.1.1 5 (by unfold TmpR; omega) (Or.inl (by omega)), hL.n5]; simp)
    (fun k v hk ⟨a, b, c, d, f⟩ => by
      have v3 : v.N 3 = 1 := by rw [d.1 3 (by unfold TmpR; omega) (Or.inl (by omega)), hL.z1]
      have hk1 := hdiag k hk
      have hb : RMBa m A + k * (n + 1) = RMBa m A + k * n + k := by ring
      refine ⟨_, _, exec_block O 2 3 [.nstore 37 3, .nadd 37 37 41, .nadd 14 14 3] (by simp [Plain]) v,
        ⟨?_, ?_, ?_, ⟨fun y p q => ?_, by simp [runB, eff, d.2]⟩, fun y p q => ?_⟩, by simp⟩
      · simp only [runB, eff]; rw [b]
        simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        rw [a, v3]
      · simp only [runB, eff]; rw [b]
        simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        rw [c, b]; ring
      · simp only [runB, eff]; rw [b]
        simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        exact c
      · have h1 : y ≠ 37 := by unfold TmpR at p; omega
        have h2 : y ≠ 14 := by unfold TmpR at p; omega
        simp only [runB, eff]; rw [b]
        simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        exact d.1 y p q
      · simp only [runB, eff]; rw [b]
        by_cases hy : y = RMBa m A + k * (n + 1)
        · subst hy
          simp (disch := omega) only [Function.update_self, Function.update_of_ne]
          rw [v3, if_pos ⟨k, by omega, hb⟩]
        · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
          rw [f y p q]
          congr 1
          apply propext
          constructor
          · rintro ⟨j, hj, hj'⟩; exact ⟨j, by omega, hj'⟩
          · rintro ⟨j, hj, hj'⟩
            refine ⟨j, ?_, hj'⟩
            rcases Nat.lt_or_ge j k with h | h
            · exact h
            · exfalso; apply hy; rw [hj', hb]; have : j = k := by omega
              rw [this]) 0 u3 (by omega)
    ⟨b14, by rw [b37]; simp, b41, f3, fun y p q => by
      rw [g y (by omega) (by omega) (by omega), z2 y p (by simp only [DBa] at q; omega)]
      simp⟩
  refine ⟨v2, _, exec_seqs4' e1 e2 e3 e4, f4, fun a b ha hb => ?_, ?_⟩
  · have hc := cell_lt ha hb
    unfold rmv
    rw [z4 _ (by omega) (by simp only [DBa]; omega)]
    congr 1
    apply propext
    constructor
    · rintro ⟨j, hj, hj'⟩
      have := cell_inj hb hj (show a * n + b = j * n + j by omega)
      omega
    · intro h; subst h; exact ⟨a, ha, rfl⟩
  · simp at ht2 ht4 ⊢; first | omega | (ring_nf at *; omega) | nlinarith

end IC42P

end

-- ===== Solutions/IC46A.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

namespace IC46

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- A walk from `u` to `w` given by its list of arcs. -/
def IsWalk (G : Digraph V E) : V → V → List E → Prop
  | u, w, [] => u = w
  | u, w, a :: l => G.tail a = u ∧ IsWalk G (G.head a) w l

variable (G : Digraph V E)

@[simp] lemma isWalk_nil {u w : V} : IsWalk G u w [] ↔ u = w := Iff.rfl

@[simp] lemma isWalk_cons {u w : V} {a : E} {l : List E} :
    IsWalk G u w (a :: l) ↔ G.tail a = u ∧ IsWalk G (G.head a) w l := Iff.rfl

lemma isWalk_append {u w : V} {l₁ l₂ : List E} :
    IsWalk G u w (l₁ ++ l₂) ↔ ∃ x, IsWalk G u x l₁ ∧ IsWalk G x w l₂ := by
  induction l₁ generalizing u with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, isWalk_cons, ih]
    constructor
    · rintro ⟨h1, x, h2, h3⟩; exact ⟨x, ⟨h1, h2⟩, h3⟩
    · rintro ⟨x, ⟨h1, h2⟩, h3⟩; exact ⟨h1, x, h2, h3⟩

lemma IsWalk.append {u x w : V} {l₁ l₂ : List E} (h₁ : IsWalk G u x l₁) (h₂ : IsWalk G x w l₂) :
    IsWalk G u w (l₁ ++ l₂) := (isWalk_append G).2 ⟨x, h₁, h₂⟩

lemma isWalk_single {a : E} : IsWalk G (G.tail a) (G.head a) [a] := by simp

/-- reachability -/
def Reach (u w : V) : Prop := ∃ l, IsWalk G u w l

lemma Reach.refl (u : V) : Reach G u u := ⟨[], rfl⟩

lemma Reach.trans {u v w : V} (h₁ : Reach G u v) (h₂ : Reach G v w) : Reach G u w := by
  obtain ⟨l₁, h₁⟩ := h₁; obtain ⟨l₂, h₂⟩ := h₂; exact ⟨_, h₁.append G h₂⟩

lemma Reach.arc (a : E) : Reach G (G.tail a) (G.head a) := ⟨[a], isWalk_single G⟩

lemma IsWalk.last {u w : V} {l : List E} (h : IsWalk G u w l) (hl : l ≠ []) :
    G.head (l.getLast hl) = w := by
  induction l generalizing u with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    rw [isWalk_cons] at h
    cases l with
    | nil => simpa using h.2
    | cons b l' => rw [List.getLast_cons (by simp)]; exact ih h.2 (by simp)

/-- A potential strictly increasing along arcs. -/
noncomputable def psi (v : V) : ℕ := by
  classical exact (Finset.univ.filter (fun u => Reach G u v)).card

/-- vertex list of a walk from `u` -/
def verts (u : V) (l : List E) : List V := u :: l.map G.head

lemma isWalk_ofFn : ∀ (m : ℕ) (v : Fin (m + 1) → V) (a : Fin m → E),
    (∀ i : Fin m, G.tail (a i) = v i.castSucc ∧ G.head (a i) = v i.succ) →
    IsWalk G (v 0) (v (Fin.last m)) (List.ofFn a) := by
  intro m
  induction m with
  | zero => intro v a _; simp
  | succ m ih =>
    intro v a ha
    rw [List.ofFn_succ, isWalk_cons]
    refine ⟨(ha 0).1, ?_⟩
    have := ih (fun i => v i.succ) (fun i => a i.succ) (fun i => by
      refine ⟨?_, (ha i.succ).2⟩
      rw [(ha i.succ).1]; rfl)
    rw [(ha 0).2]
    simpa using this

lemma IsPath.walk {u w : V} {P : Finset E} (h : G.IsPath u w P) :
    ∃ l, IsWalk G u w l ∧ l.toFinset = P := by
  obtain ⟨m, v, a, _, hv0, hvl, ha, rfl⟩ := h
  refine ⟨List.ofFn a, ?_, ?_⟩
  · rw [← hv0, ← hvl]; exact isWalk_ofFn G m v a ha
  · ext e; simp [List.mem_ofFn]

end IC46

end

-- ===== Solutions/IC46B.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

namespace IC46

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Digraph V E)

/-- an arc on some `s`-`t` walk -/
def Good (s t : V) (e : E) : Prop := Reach G s (G.tail e) ∧ Reach G (G.head e) t

/-- net inflow -/
noncomputable def bal (x : E → ℝ) (v : V) : ℝ :=
  ∑ e, (if G.head e = v then x e else 0) - ∑ e, (if G.tail e = v then x e else 0)

section flows
variable (hG : G.IsDAG) {s t : V}
include hG

end flows

/-- A set of "parent" arcs: good arcs, at most one into each vertex, covering every head of a
good arc. -/
structure IsParentSet (s t : V) (T : Finset E) : Prop where
  good : ∀ e ∈ T, Good G s t e
  uniq : ∀ e ∈ T, ∀ e' ∈ T, G.head e = G.head e' → e = e'
  cover : ∀ e, Good G s t e → ∃ e' ∈ T, G.head e' = G.head e

/-- good arcs outside `T` -/
noncomputable def Fset (s t : V) (T : Finset E) : Finset E := by
  classical exact Finset.univ.filter (fun e => Good G s t e ∧ e ∉ T)

end IC46

end

-- ===== Solutions/IC41a.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IC46

/-! # Theorem 4.1, part 1: arcs carrying flow lie on an `s`-`t`-path or a directed cycle -/

namespace IC41

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Digraph V E)

/-- incidence coefficient -/
noncomputable def coef (e : E) (v : V) : ℝ :=
  (if G.head e = v then 1 else 0) - (if G.tail e = v then 1 else 0)

/-! ### Walks -/

lemma verts_cons (v : V) (a : E) (l : List E) : verts G v (a :: l) = v :: verts G (G.head a) l := by
  simp [verts]

lemma walk_drop : ∀ {v w : V} {l : List E}, IsWalk G v w l → ∀ (k : ℕ) (x : V),
    (verts G v l)[k]? = some x → IsWalk G x w (l.drop k) ∧ verts G x (l.drop k) = (verts G v l).drop k
  | v, w, [], h, k, x, hx => by
    simp only [verts, List.map_nil] at hx
    cases k with
    | zero => simp at hx; subst hx; exact ⟨h, by simp [verts]⟩
    | succ k => simp at hx
  | v, w, a :: l, h, k, x, hx => by
    rw [verts_cons] at hx ⊢
    cases k with
    | zero => simp at hx; subst hx; exact ⟨h, by simp [verts]⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at hx
      simpa using walk_drop h.2 k x hx

lemma shortcut : ∀ {u w : V} {l : List E}, IsWalk G u w l →
    ∃ l', IsWalk G u w l' ∧ (verts G u l').Nodup ∧ ∀ a ∈ l', a ∈ l
  | u, w, [], h => ⟨[], h, by simp [verts], by simp⟩
  | u, w, a :: l, h => by
    rw [isWalk_cons] at h
    obtain ⟨l1, h1, hn1, hs1⟩ := shortcut h.2
    by_cases hu : u ∈ verts G (G.head a) l1
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hu
      obtain ⟨hw, hv⟩ := walk_drop G h1 k u hk
      refine ⟨l1.drop k, hw, ?_, ?_⟩
      · rw [hv]; exact hn1.sublist (List.drop_sublist _ _)
      · intro b hb; exact List.mem_cons_of_mem _ (hs1 b (List.mem_of_mem_drop hb))
    · refine ⟨a :: l1, ⟨h.1, h1⟩, ?_, ?_⟩
      · rw [verts_cons]; exact List.nodup_cons.2 ⟨hu, hn1⟩
      · intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs1 b hb)

/-! ### Positive reachability -/

/-- `w` is reachable from `u` along arcs carrying positive flow -/
def PR (x : E → ℝ) (u w : V) : Prop := ∃ l, IsWalk G u w l ∧ ∀ a ∈ l, 0 < x a

variable {G}

end IC41

end

-- ===== Solutions/IC41b.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IC46

/-! # Theorem 4.1, part 2: a circulation supported on a forest vanishes -/

namespace IC41

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Digraph V E)

/-- `a` joins `x` and `y` in either orientation -/
def Joins (a : E) (x y : V) : Prop :=
  (G.tail a = x ∧ G.head a = y) ∨ (G.tail a = y ∧ G.head a = x)

lemma Joins.symm {a : E} {x y : V} (h : Joins G a x y) : Joins G a y x := Or.symm h

/-- an undirected path `v₀ — v₁ — ⋯ — v_m` along arcs of `F` -/
def UP (F : Set E) (m : ℕ) (v : Fin (m + 1) → V) (a : Fin m → E) : Prop :=
  Function.Injective v ∧ (∀ i, a i ∈ F) ∧ ∀ i : Fin m, Joins G (a i) (v i.castSucc) (v i.succ)

variable {G}

end IC41

end

-- ===== Solutions/IC41c.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IC46

/-! # Theorem 4.1, part 3: the characterization -/

namespace IC41

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Digraph V E)

end IC41

end

-- ===== Solutions/IC42G.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Graph facts for Corollary 4.2

* `E'` (arcs on an `s`-`t`-path or a directed cycle) through reachability;
* no `s`-`t`-path ⇒ no unit `s`-`t`-flow;
* an arc set has no undirected cycle iff its incidence vectors `χ_head − χ_tail` are independent;
* a linear matroid restricted to a set `D` is a matroid. -/

namespace IC42
open IdentifyControl IC46 IC41 CombOpt.MatroidPolytope

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Digraph V E)

/-- the incidence vector `χ_head − χ_tail` of an arc -/
noncomputable def inc (e : E) : V → ℝ := fun v => coef G e v

/-- **A linear matroid restricted to `D`.** -/
def LinI {α W : Type} [AddCommGroup W] [Module ℝ W] (f : α → W) (D : Finset α) (F : Finset α) :
    Prop :=
  F ⊆ D ∧ LinearIndepOn ℝ f (F : Set α)

end IC42

end

-- ===== Solutions/IC42M.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Corollary 4.2: optimality of the greedy output

`D` is the set `E'` of arcs on an `s`-`t`-path or a directed cycle when `t` is reachable from `s`,
and `∅` otherwise. If `J` is a maximum-weight forest inside `D` (independent incidence vectors),
then `O = (D \ J) ∪ {e ∉ D : w_e < 0}` is a minimum-weight identifying set of `X^flow_{G,s,t}`. -/

namespace IC42
open IdentifyControl IC46 IC41 CombOpt.MatroidPolytope

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Digraph V E)

/-- membership in `D` through reachability -/
def InD (s t : V) (e : E) : Prop :=
  Reach G s t ∧ ((Reach G s (G.tail e) ∧ Reach G (G.head e) t) ∨ Reach G (G.head e) (G.tail e))

end IC42

end

-- ===== Solutions/IC42R.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Corollary 4.2: the relaxation invariant of the reachability matrix (abstract) -/

namespace IC42
open IdentifyControl IC46 IC41

variable {n m : ℕ} (G : Digraph (Fin n) (Fin m))

/-- matrix invariant after `r` rounds -/
structure RI (r : ℕ) (M : ℕ → ℕ → ℕ) : Prop where
  b01 : ∀ a b : Fin n, M a b = 0 ∨ M a b = 1
  snd : ∀ a b : Fin n, M a b = 1 → Reach G a b
  cmp : ∀ a b : Fin n, ∀ l, IsWalk G a b l → l.length ≤ r → M a b = 1

/-- during round `r + 1`, after the arcs `< k` -/
structure AI (r k : ℕ) (M : ℕ → ℕ → ℕ) : Prop where
  ri : RI G r M
  arc : ∀ e : Fin m, e.val < k → ∀ a : Fin n, ∀ l, IsWalk G a (G.tail e) l → l.length ≤ r →
    M a (G.head e) = 1

/-- relaxation along arc `e` -/
def relax (e : Fin m) (M : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ :=
  fun a b => if b = (G.head e).val ∧ M a (G.tail e).val = 1 then 1 else M a b

lemma relax_ge (e : Fin m) (M : ℕ → ℕ → ℕ) (a b : ℕ) (h : M a b = 1) : relax G e M a b = 1 := by
  unfold relax; split_ifs <;> simp_all

lemma ri_relax {r : ℕ} (e : Fin m) (M : ℕ → ℕ → ℕ) (h : RI G r M) : RI G r (relax G e M) := by
  refine ⟨fun a b => ?_, fun a b hab => ?_, fun a b l hl hr => relax_ge G e M a b (h.cmp a b l hl hr)⟩
  · unfold relax; split_ifs
    · right; rfl
    · exact h.b01 a b
  · unfold relax at hab
    split_ifs at hab with hc
    · have hb : b = G.head e := Fin.ext hc.1
      subst hb
      exact (h.snd a (G.tail e) hc.2).trans G (Reach.arc G e)
    · exact h.snd a b hab

lemma ai_step {r k : ℕ} (hk : k < m) (M : ℕ → ℕ → ℕ) (h : AI G r k M) :
    AI G r (k + 1) (relax G ⟨k, hk⟩ M) := by
  refine ⟨ri_relax G _ M h.ri, fun e he a l hl hr => ?_⟩
  rcases Nat.lt_or_ge e.val k with h1 | h1
  · exact relax_ge G _ M _ _ (h.arc e h1 a l hl hr)
  · have : e = ⟨k, hk⟩ := Fin.ext (by simp; omega)
    subst this
    unfold relax
    rw [if_pos ⟨rfl, h.ri.cmp a _ l hl hr⟩]

lemma ri_succ {r : ℕ} (M : ℕ → ℕ → ℕ) (h : AI G r m M) : RI G (r + 1) M := by
  refine ⟨h.ri.b01, h.ri.snd, fun a b l hl hr => ?_⟩
  rcases Nat.lt_or_ge l.length (r + 1) with h1 | h1
  · exact h.ri.cmp a b l hl (by omega)
  · rcases List.eq_nil_or_concat' l with h0 | ⟨l', x, rfl⟩
    · subst h0; simp at h1
    · rw [isWalk_append] at hl
      obtain ⟨c, h2, h3⟩ := hl
      simp only [isWalk_cons, isWalk_nil] at h3
      obtain ⟨h4, h5⟩ := h3
      subst h4; subst h5
      simp at hr
      exact h.arc x x.2 a l' h2 (by omega)

lemma ri_zero (M : ℕ → ℕ → ℕ) (hM : ∀ a b : Fin n, M a b = if a = b then 1 else 0) : RI G 0 M := by
  refine ⟨fun a b => ?_, fun a b h => ?_, fun a b l hl hr => ?_⟩
  · rw [hM]; split_ifs <;> simp
  · rw [hM] at h
    split_ifs at h with hab
    · subst hab; exact Reach.refl G a
  · have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp only [isWalk_nil] at hl
    subst hl; rw [hM, if_pos rfl]

lemma ri_final (M : ℕ → ℕ → ℕ) (h : RI G n M) (a b : Fin n) : M a b = 1 ↔ Reach G a b := by
  refine ⟨h.snd a b, fun ⟨l, hl⟩ => ?_⟩
  obtain ⟨l', hl', hnd, -⟩ := shortcut G hl
  have h1 := hnd.length_le_card
  simp [verts] at h1
  exact h.cmp a b l' hl' (by omega)

end IC42

namespace IC42
open IdentifyControl IC46 IC41
variable {n m : ℕ} (G : Digraph (Fin n) (Fin m))

lemma ri_congr {r : ℕ} {M M' : ℕ → ℕ → ℕ} (h : RI G r M)
    (hM : ∀ a b : Fin n, M' a b = M a b) : RI G r M' :=
  ⟨fun a b => by rw [hM]; exact h.b01 a b, fun a b h' => h.snd a b (by rw [← hM]; exact h'),
    fun a b l hl hr => by rw [hM]; exact h.cmp a b l hl hr⟩

lemma ai_congr {r k : ℕ} {M M' : ℕ → ℕ → ℕ} (h : AI G r k M)
    (hM : ∀ a b : Fin n, M' a b = M a b) : AI G r k M' :=
  ⟨ri_congr G h.ri hM, fun e he a l hl hr => by rw [hM]; exact h.arc e he a l hl hr⟩

end IC42

end

-- ===== Solutions/IC42V5.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2: one row and one arc of the relaxation -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P

variable {n m A sv tv : ℕ} {tl hd : ℕ → ℕ} {w : ℕ → ℝ}

theorem row_spec (O : Oracle) (u v : Mem) (hL : Lay n m A sv tv tl hd w u)
    (hF : FrM (RMBa m A) (DBa n m A) u v) (j tlv hdv : ℕ) (hj : j < n) (htl : tlv < n)
    (hhd : hdv < n) (h28 : v.N 28 = j) (h45 : v.N 45 = RMBa m A + j * n) (h43 : v.N 43 = tlv)
    (h44 : v.N 44 = hdv) (h01 : rmv n m A v j tlv = 0 ∨ rmv n m A v j tlv = 1) :
    ∃ v' t, Exec O 2 3 rowBody v v' t ∧ v'.N 28 = j + 1 ∧ v'.N 45 = RMBa m A + (j + 1) * n ∧
      (∀ x, x ≠ 28 → x ≠ 42 → x ≠ 45 → x ≠ 46 → (x < RMBa m A ∨ DBa n m A ≤ x) →
        v'.N x = v.N x) ∧ v'.R = v.R ∧
      (∀ a b, a < n → b < n → rmv n m A v' a b =
        if a = j ∧ b = hdv ∧ rmv n m A v j tlv = 1 then 1 else rmv n m A v a b) ∧ t ≤ 7 := by
  have hA := hL.ha
  have hn1 := hL.hn
  have hR : RMBa m A = A + 50 + m + m := rfl
  have hD : DBa n m A = RMBa m A + n * n := rfl
  have hA64 : 64 ≤ A := by omega
  have c1 := cell_lt hj htl
  have c2 := cell_lt hj hhd
  have v2 : v.N 2 = 0 := by rw [hF.1 2 (by unfold TmpR; omega) (Or.inl (by omega)), hL.z0]
  have v3 : v.N 3 = 1 := by rw [hF.1 3 (by unfold TmpR; omega) (Or.inl (by omega)), hL.z1]
  have v5 : v.N 5 = n := by rw [hF.1 5 (by unfold TmpR; omega) (Or.inl (by omega)), hL.n5]
  -- block 1
  have ea := exec_block O 2 3 [.nadd 42 45 43, .nload 46 42] (by simp [Plain]) v
  set va := runB O [.nadd 42 45 43, .nload 46 42] v with hva
  have aN : ∀ x, x ≠ 42 → x ≠ 46 → va.N x = v.N x := fun x p q => by
    simp only [hva, runB, eff]
    simp (disch := omega) only [Function.update_of_ne]
  have a46 : va.N 46 = rmv n m A v j tlv := by
    simp only [hva, runB, eff]; rw [h45, h43]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    rfl
  have aR : va.R = v.R := by simp [hva, runB, eff]
  -- branch
  have hmid : ∃ vb tb, Exec O 2 3 (iteN 2 46 (block [.nadd 42 45 44, .nstore 42 3]) skip) va vb tb ∧
      (∀ y, y ≠ 42 → vb.N y = if y = RMBa m A + j * n + hdv ∧ rmv n m A v j tlv = 1 then 1
        else va.N y) ∧ vb.R = va.R ∧ tb ≤ 3 := by
    rcases h01 with h0 | h1
    · refine ⟨va, _, Exec.iteN_f 2 46 _ skip va va 0 (by rw [a46, aN 2 (by omega) (by omega), v2, h0]; omega)
        (Exec.skip va) (by rw [aN 2 (by omega) (by omega), aN 3 (by omega) (by omega), v2, v3]; omega),
        fun y _ => by rw [if_neg (by rw [h0]; omega)], rfl, by omega⟩
    · have eb := exec_block O 2 3 [.nadd 42 45 44, .nstore 42 3] (by simp [Plain]) va
      refine ⟨_, _, Exec.iteN_t 2 46 _ skip va _ _
        (by rw [a46, aN 2 (by omega) (by omega), v2, h1]; omega) eb, fun y hy => ?_,
        by simp [runB, eff], by simp⟩
      simp only [runB, eff]
      rw [aN 45 (by omega) (by omega), aN 44 (by omega) (by omega), h45, h44]
      by_cases hy' : y = RMBa m A + j * n + hdv
      · subst hy'
        simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        rw [if_pos (by simp [h1]), aN 3 (by omega) (by omega), v3]
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        rw [if_neg (fun h => hy' h.1)]
  obtain ⟨vb, tb, eb, bN, bR, htb⟩ := hmid
  -- block 3
  have ec := exec_block O 2 3 [.nadd 45 45 5, .nadd 28 28 3] (by simp [Plain]) vb
  set vc := runB O [.nadd 45 45 5, .nadd 28 28 3] vb with hvc
  have cN : ∀ x, x ≠ 45 → x ≠ 28 → vc.N x = vb.N x := fun x p q => by
    simp only [hvc, runB, eff]
    simp (disch := omega) only [Function.update_of_ne]
  have b45 : vb.N 45 = RMBa m A + j * n := by
    rw [bN 45 (by omega), if_neg (by omega), aN 45 (by omega) (by omega), h45]
  have b28 : vb.N 28 = j := by rw [bN 28 (by omega), if_neg (by omega), aN 28 (by omega) (by omega), h28]
  have b5 : vb.N 5 = n := by rw [bN 5 (by omega), if_neg (by omega), aN 5 (by omega) (by omega), v5]
  have b3 : vb.N 3 = 1 := by rw [bN 3 (by omega), if_neg (by omega), aN 3 (by omega) (by omega), v3]
  refine ⟨vc, _, exec_seqs3 ea eb ec, ?_, ?_, fun x p q r s' t' => ?_, by simp [hvc, runB, eff, bR, aR],
    fun a b ha hb => ?_, by simp at htb ⊢; omega⟩
  · simp only [hvc, runB, eff]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    rw [b28, b3]
  · simp only [hvc, runB, eff]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    rw [b45, b5]; ring
  · rw [cN x r p, bN x q, aN x q s', if_neg (by intro h; rcases t' with t' | t' <;> omega)]
  · unfold rmv
    have hc := cell_lt ha hb
    rw [cN _ (by omega) (by omega), bN _ (by omega), aN _ (by omega) (by omega)]
    have key : RMBa m A + a * n + b = RMBa m A + j * n + hdv ↔ a = j ∧ b = hdv :=
      ⟨fun h => cell_inj hb hhd (by omega), fun h => by rw [h.1, h.2]⟩
    simp only [key, and_assoc]
    rfl

theorem arc_spec (O : Oracle) (u s : Mem) (hL : Lay n m A sv tv tl hd w u)
    (hF : FrM (RMBa m A) (DBa n m A) u s) (k : ℕ) (hk : k < m) (h27 : s.N 27 = k)
    (htl : tl k < n) (hhd : hd k < n)
    (h01 : ∀ a < n, rmv n m A s a (tl k) = 0 ∨ rmv n m A s a (tl k) = 1) :
    ∃ s' t, Exec O 2 3 arcBody s s' t ∧ s'.N 27 = k + 1 ∧
      (∀ x, x ≠ 27 → x ≠ 28 → ¬ (42 ≤ x ∧ x ≤ 46) → (x < RMBa m A ∨ DBa n m A ≤ x) →
        s'.N x = s.N x) ∧ s'.R = s.R ∧
      (∀ a b, a < n → b < n → rmv n m A s' a b =
        if b = hd k ∧ rmv n m A s a (tl k) = 1 then 1 else rmv n m A s a b) ∧
      t ≤ 9 * n + 12 := by
  have hA := hL.ha
  have hn1 := hL.hn
  have hR : RMBa m A = A + 50 + m + m := rfl
  have hD : DBa n m A = RMBa m A + n * n := rfl
  have hA64 : 64 ≤ A := by omega
  have g : ∀ x, ¬ TmpR x → (x < RMBa m A ∨ DBa n m A ≤ x) → s.N x = u.N x := hF.1
  have s2 : s.N 2 = 0 := by rw [g 2 (by unfold TmpR; omega) (Or.inl (by omega)), hL.z0]
  have s3 : s.N 3 = 1 := by rw [g 3 (by unfold TmpR; omega) (Or.inl (by omega)), hL.z1]
  have s5 : s.N 5 = n := by rw [g 5 (by unfold TmpR; omega) (Or.inl (by omega)), hL.n5]
  have s33 : s.N 33 = A + 50 := by rw [g 33 (by unfold TmpR; omega) (Or.inl (by omega)), hL.tb]
  have s34 : s.N 34 = A + 50 + m := by rw [g 34 (by unfold TmpR; omega) (Or.inl (by omega)), hL.hb]
  have s35 : s.N 35 = RMBa m A := by rw [g 35 (by unfold TmpR; omega) (Or.inl (by omega)), hL.rmb]
  have stl : s.N (A + 50 + k) = tl k := by
    rw [g _ (by unfold TmpR; omega) (Or.inl (by omega)), hL.tl k hk]
  have shd : s.N (A + 50 + m + k) = hd k := by
    rw [g _ (by unfold TmpR; omega) (Or.inl (by omega)), hL.hd k hk]
  -- block 1
  set l1 : List Instr := [.nadd 42 33 27, .nload 43 42, .nadd 42 34 27, .nload 44 42, .nconst 28 0,
    .nadd 45 35 2] with hl1
  have e1 := exec_block O 2 3 l1 (by simp [hl1, Plain]) s
  set s0 := runB O l1 s with hs0
  have N0 : ∀ x, x ≠ 42 → x ≠ 43 → x ≠ 44 → x ≠ 28 → x ≠ 45 → s0.N x = s.N x := fun x a b c d f => by
    simp only [hs0, hl1, runB, eff]
    simp (disch := omega) only [Function.update_of_ne]
  have q : s0.N 43 = tl k ∧ s0.N 44 = hd k ∧ s0.N 28 = 0 ∧ s0.N 45 = RMBa m A := by
    simp only [hs0, hl1, runB, eff]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    rw [s33, s34, s35, h27, s2]
    try simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    exact ⟨stl, shd, trivial, by simp⟩
  obtain ⟨o43, o44, o28, o45⟩ := q
  have R0 : s0.R = s.R := by simp [hs0, hl1, runB, eff]
  have rm0 : ∀ a b, a < n → b < n → rmv n m A s0 a b = rmv n m A s a b := fun a b ha hb => by
    have := cell_lt ha hb
    unfold rmv; rw [N0 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  -- row loop
  let Inv : ℕ → Mem → Prop := fun j v => v.N 28 = j ∧ v.N 45 = RMBa m A + j * n ∧
    v.N 43 = tl k ∧ v.N 44 = hd k ∧
    (∀ x, x ≠ 28 → ¬ (42 ≤ x ∧ x ≤ 46) → (x < RMBa m A ∨ DBa n m A ≤ x) → v.N x = s0.N x) ∧
    v.R = s0.R ∧
    (∀ a b, a < n → b < n → rmv n m A v a b =
      if a < j ∧ b = hd k ∧ rmv n m A s0 a (tl k) = 1 then 1 else rmv n m A s0 a b)
  obtain ⟨v, t2, e2, ⟨_, _, _, _, vN, vR, vrm⟩, ht2⟩ := for_rule O 2 3 28 5 rowBody 0 n 7 Inv
    (fun j v h => by
      rw [h.2.2.2.2.1 2 (by omega) (by omega) (Or.inl (by omega)),
        h.2.2.2.2.1 3 (by omega) (by omega) (Or.inl (by omega)),
        N0 2 (by omega) (by omega) (by omega) (by omega) (by omega),
        N0 3 (by omega) (by omega) (by omega) (by omega) (by omega), s2, s3]; omega)
    (fun j v h => by rw [h.1]; simp)
    (fun j v h => by
      rw [h.2.2.2.2.1 5 (by omega) (by omega) (Or.inl (by omega)),
        N0 5 (by omega) (by omega) (by omega) (by omega) (by omega), s5]; simp)
    (fun j v hj ⟨a1, a2, a3, a4, a5, a6, a7⟩ => by
      have hFv : FrM (RMBa m A) (DBa n m A) u v := ⟨fun y p q => by
        have : y ≠ 28 ∧ ¬ (42 ≤ y ∧ y ≤ 46) := by unfold TmpR at p; omega
        rw [a5 y this.1 this.2 q, N0 y (by omega) (by omega) (by omega) (by omega) (by omega),
          g y p q], by rw [a6, R0, hF.2]⟩
      have hvj : rmv n m A v j (tl k) = rmv n m A s0 j (tl k) := by
        rw [a7 j (tl k) hj htl, if_neg (by omega)]
      obtain ⟨v', t', e', b28, b45, bN, bR, brm, ht'⟩ := row_spec O u v hL hFv j (tl k) (hd k) hj htl
        hhd a1 a2 a3 a4 (by rw [hvj, rm0 _ _ hj htl]; exact h01 j hj)
      refine ⟨v', t', e', ⟨b28, b45, by rw [bN 43 (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega)), a3], by rw [bN 44 (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega)), a4], fun x p q r => ?_, by rw [bR, a6], fun a b ha hb => ?_⟩, ht'⟩
      · rw [bN x p (by omega) (by omega) (by omega) r, a5 x p q r]
      · rw [brm a b ha hb, hvj, a7 a b ha hb]
        by_cases h1 : a = j
        · subst h1
          by_cases h2 : b = hd k ∧ rmv n m A s0 a (tl k) = 1
          · rw [if_pos ⟨rfl, h2.1, h2.2⟩, if_pos ⟨by omega, h2.1, h2.2⟩]
          · rw [if_neg (fun h => h2 ⟨h.2.1, h.2.2⟩), if_neg (fun h => by omega),
              if_neg (fun h => h2 ⟨h.2.1, h.2.2⟩)]
        · rw [if_neg (fun h => h1 h.1)]
          by_cases h3 : a < j
          · by_cases h4 : b = hd k ∧ rmv n m A s0 a (tl k) = 1
            · rw [if_pos ⟨h3, h4⟩, if_pos ⟨by omega, h4⟩]
            · rw [if_neg (fun h => h4 h.2), if_neg (fun h => h4 h.2)]
          · rw [if_neg (fun h => h3 h.1), if_neg (fun h => by omega)])
    0 s0 (by omega) ⟨o28, by rw [o45]; simp, o43, o44, fun _ _ _ _ => rfl, rfl,
      fun a b ha hb => by rw [if_neg (by omega)]⟩
  -- increment
  have e3 := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 27 27 3) v trivial
  set v3 := eff O (.nadd 27 27 3) v with hv3
  have v3N : ∀ x, x ≠ 27 → v3.N x = v.N x := fun x hx => by
    simp only [hv3, eff]; simp (disch := omega) only [Function.update_of_ne]
  refine ⟨v3, _, exec_seqs3 e1 e2 e3, ?_, fun x p q r t => ?_, by simp [hv3, eff, vR, R0],
    fun a b ha hb => ?_, by simp [hl1] at ht2 ⊢; first | omega | (ring_nf at *; omega) | nlinarith⟩
  · simp only [hv3, eff, Function.update_self]
    rw [vN 27 (by omega) (by omega) (Or.inl (by omega)), vN 3 (by omega) (by omega) (Or.inl (by omega)),
      N0 27 (by omega) (by omega) (by omega) (by omega) (by omega),
      N0 3 (by omega) (by omega) (by omega) (by omega) (by omega), h27, s3]
  · rw [v3N x p, vN x q r t]
    have : ¬ (x = 42 ∨ x = 43 ∨ x = 44 ∨ x = 45) := by omega
    rw [N0 x (by omega) (by omega) (by omega) q (by omega)]
  · have hc := cell_lt ha hb
    rw [show rmv n m A v3 a b = rmv n m A v a b from by unfold rmv; rw [v3N _ (by omega)]]
    rw [vrm a b ha hb]
    simp only [ha, true_and]
    rw [rm0 a (tl k) ha htl, rm0 a b ha hb]

end IC42P

end

-- ===== Solutions/IC42V6.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2: the relaxation rounds compute reachability -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P IC42 IC46

variable {n m A sv tv : ℕ} {tl hd : ℕ → ℕ} {w : ℕ → ℝ}

theorem rounds_spec (O : Oracle) (G : Digraph (Fin n) (Fin m))
    (htl : ∀ e : Fin m, tl e.val = (G.tail e).val) (hhd : ∀ e : Fin m, hd e.val = (G.head e).val)
    (u s : Mem) (hL : Lay n m A sv tv tl hd w u) (hF : FrM (RMBa m A) (DBa n m A) u s)
    (h0 : ∀ a b, a < n → b < n → rmv n m A s a b = if a = b then 1 else 0) :
    ∃ s' t, Exec O 2 3 rounds s s' t ∧ FrM (RMBa m A) (DBa n m A) u s' ∧
      (∀ a b : Fin n, rmv n m A s' a b = 1 ↔ Reach G a b) ∧
      (∀ a b : Fin n, rmv n m A s' a b = 0 ∨ rmv n m A s' a b = 1) ∧
      t ≤ n * (m * (9 * n + 14) + 8) + 3 := by
  have hA := hL.ha
  have hn1 := hL.hn
  have hR : RMBa m A = A + 50 + m + m := rfl
  have hD : DBa n m A = RMBa m A + n * n := rfl
  have hA64 : 64 ≤ A := by omega
  have fz : ∀ v, FrM (RMBa m A) (DBa n m A) u v → ∀ x, ¬ TmpR x → x < RMBa m A → v.N x = u.N x :=
    fun v h x p q => h.1 x p (Or.inl q)
  -- block
  have e1 := exec_block O 2 3 [.nconst 26 0] (by simp [Plain]) s
  set s1 := runB O [.nconst 26 0] s with hs1
  have f1 : FrM (RMBa m A) (DBa n m A) u s1 := frM_trans hF ⟨fun y p _ => by
    simp only [hs1, runB, eff]; simp (disch := (unfold TmpR at p; omega)) only [Function.update_of_ne],
    by simp [hs1, runB, eff]⟩
  have rm1 : ∀ a b, a < n → b < n → rmv n m A s1 a b = rmv n m A s a b := fun a b ha hb => by
    have := cell_lt ha hb
    unfold rmv; simp only [hs1, runB, eff]; simp (disch := omega) only [Function.update_of_ne]
  have ri0 : RI G 0 (rmv n m A s1) := ri_zero G _ (fun a b => by
    rw [rm1 _ _ a.2 b.2, h0 _ _ a.2 b.2]; simp [Fin.ext_iff])
  -- round loop
  let Inv : ℕ → Mem → Prop := fun r v => v.N 26 = r ∧ FrM (RMBa m A) (DBa n m A) u v ∧
    RI G r (rmv n m A v)
  obtain ⟨s2, t2, e2, ⟨_, f2, ri2⟩, ht2⟩ := for_rule O 2 3 26 5 _ 0 n (m * (9 * n + 14) + 6) Inv
    (fun r v h => by
      rw [fz v h.2.1 2 (by unfold TmpR; omega) (by omega), fz v h.2.1 3 (by unfold TmpR; omega)
        (by omega), hL.z0, hL.z1]; omega)
    (fun r v h => by rw [h.1]; simp)
    (fun r v h => by rw [fz v h.2.1 5 (by unfold TmpR; omega) (by omega), hL.n5]; simp)
    (fun r v hr ⟨a1, a2, a3⟩ => by
      have e3 := exec_block O 2 3 [.nconst 27 0] (by simp [Plain]) v
      set v1 := runB O [.nconst 27 0] v with hv1
      have g1 : ∀ x, x ≠ 27 → v1.N x = v.N x := fun x hx => by
        simp only [hv1, runB, eff]; simp (disch := omega) only [Function.update_of_ne]
      have fv1 : FrM (RMBa m A) (DBa n m A) u v1 := frM_trans a2 ⟨fun y p _ => g1 y
        (by unfold TmpR at p; omega), by simp [hv1, runB, eff]⟩
      have rmv1 : ∀ a b, a < n → b < n → rmv n m A v1 a b = rmv n m A v a b := fun a b ha hb => by
        have := cell_lt ha hb; unfold rmv; rw [g1 _ (by omega)]
      -- arc loop
      let Inv2 : ℕ → Mem → Prop := fun k x => x.N 27 = k ∧ x.N 26 = r ∧
        FrM (RMBa m A) (DBa n m A) u x ∧ AI G r k (rmv n m A x)
      obtain ⟨v2, t3, e4, ⟨_, b26, fv2, ai2⟩, ht3⟩ := for_rule O 2 3 27 13 arcBody 0 m (9 * n + 12) Inv2
        (fun k x h => by
          rw [fz x h.2.2.1 2 (by unfold TmpR; omega) (by omega), fz x h.2.2.1 3 (by unfold TmpR; omega)
            (by omega), hL.z0, hL.z1]; omega)
        (fun k x h => by rw [h.1]; simp)
        (fun k x h => by rw [fz x h.2.2.1 13 (by unfold TmpR; omega) (by omega), hL.m13]; simp)
        (fun k x hk ⟨c1, c2, c3, c4⟩ => by
          have htk : tl k < n := by rw [htl ⟨k, hk⟩]; exact (G.tail _).2
          have hhk : hd k < n := by rw [hhd ⟨k, hk⟩]; exact (G.head _).2
          obtain ⟨x', t', e', d27, dN, dR, drm, ht'⟩ := arc_spec O u x hL c3 k hk c1 htk hhk
            (fun a ha => by
              have := c4.ri.b01 ⟨a, ha⟩ (G.tail ⟨k, hk⟩)
              rwa [htl ⟨k, hk⟩])
          refine ⟨x', t', e', ⟨d27, by rw [dN 26 (by omega) (by omega) (by omega) (Or.inl (by omega)), c2],
            frM_trans c3 ⟨fun y p q => dN y (by unfold TmpR at p; omega) (by unfold TmpR at p; omega)
              (by unfold TmpR at p; omega) q, dR⟩, ?_⟩, ht'⟩
          refine ai_congr G (ai_step G hk _ c4) (fun a b => ?_)
          rw [drm a b a.2 b.2]
          unfold relax
          rw [htl ⟨k, hk⟩, hhd ⟨k, hk⟩])
        0 v1 (by omega) ⟨by simp [hv1, runB, eff], by rw [g1 26 (by omega), a1], fv1,
          ⟨ri_congr G a3 (fun a b => rmv1 a b a.2 b.2), fun e he => absurd he (by omega)⟩⟩
      have e5 := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 26 26 3) v2 trivial
      set v3 := eff O (.nadd 26 26 3) v2 with hv3
      have g3 : ∀ x, x ≠ 26 → v3.N x = v2.N x := fun x hx => by
        simp only [hv3, eff]; simp (disch := omega) only [Function.update_of_ne]
      refine ⟨v3, _, exec_seqs3 e3 e4 e5, ⟨?_, frM_trans fv2 ⟨fun y p _ => g3 y
        (by unfold TmpR at p; omega), by simp [hv3, eff]⟩, ?_⟩, ?_⟩
      · simp only [hv3, eff, Function.update_self]
        rw [b26, fz v2 fv2 3 (by unfold TmpR; omega) (by omega), hL.z1]
      · refine ri_congr G (ri_succ G _ ai2) (fun a b => ?_)
        have := cell_lt a.2 b.2
        unfold rmv; rw [g3 _ (by omega)]
      · simp at ht3 ⊢; nlinarith)
    0 s1 (by omega) ⟨by simp [hs1, runB, eff], f1, ri0⟩
  refine ⟨s2, _, exec_seqs2 e1 e2, f2, ri_final G _ ri2, ri2.b01, ?_⟩
  simp at ht2 ⊢; nlinarith

end IC42P

end

-- ===== Solutions/IC42V7.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2: the flags of `D` -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P IC42 IC46

variable {n m A sv tv : ℕ} {tl hd : ℕ → ℕ} {w : ℕ → ℝ}

lemma lay_frM_gen {lo hi : ℕ} {u s : Mem} (h : Lay n m A sv tv tl hd w u) (hlo : RMBa m A ≤ lo)
    (hf : FrM lo hi u s) : Lay n m A sv tv tl hd w s :=
  lay_keep h (fun x hx => hf.1 x (layN_tmp hx) (Or.inl (by
      unfold LayN at hx; simp only [RMBa] at hlo; have := h.ha; omega)))
    (fun y _ => by rw [hf.2])
    (fun y h1 h2 => hf.1 y (by unfold TmpR; have := h.ha; omega) (Or.inl (by simp only [RMBa] at hlo; omega)))

theorem mulRow_spec (O : Oracle) (x out X RMB : ℕ) (v : Mem) (h2 : v.N 2 = 0) (h3 : v.N 3 = 1)
    (h5 : v.N 5 = n) (h35 : v.N 35 = RMB) (hx : v.N x = X) (hxo : x ≠ out) (hx30 : x ≠ 30)
    (ho30 : out ≠ 30) (ho2 : out ≠ 2) (ho3 : out ≠ 3) (ho5 : out ≠ 5) (ho35 : out ≠ 35) :
    ∃ v' t, Exec O 2 3 (mulRow x out) v v' t ∧ v'.N out = RMB + X * n ∧
      (∀ y, y ≠ out → y ≠ 30 → v'.N y = v.N y) ∧ v'.R = v.R ∧ t ≤ 4 * X + 4 := by
  have e1 := exec_block O 2 3 [.nadd out 35 2, .nconst 30 0] (by simp [Plain]) v
  set v1 := runB O [.nadd out 35 2, .nconst 30 0] v with hv1
  have g1 : ∀ y, y ≠ out → y ≠ 30 → v1.N y = v.N y := fun y p q => by
    simp only [hv1, runB, eff]; simp (disch := omega) only [Function.update_of_ne]
  have b30 : v1.N 30 = 0 := by simp [hv1, runB, eff]
  have bout : v1.N out = RMB := by
    simp only [hv1, runB, eff]; simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    rw [h35, h2]; rfl
  let Inv : ℕ → Mem → Prop := fun k u => u.N 30 = k ∧ u.N out = RMB + k * n ∧
    (∀ y, y ≠ out → y ≠ 30 → u.N y = v.N y) ∧ u.R = v.R
  obtain ⟨v2, t2, e2, ⟨_, c1, c2, c3⟩, ht2⟩ := for_rule O 2 3 30 x _ 0 X 2 Inv
    (fun k u h => by rw [h.2.2.1 2 (by omega) (by omega), h.2.2.1 3 (by omega) (by omega), h2, h3]; omega)
    (fun k u h => by rw [h.1]; simp)
    (fun k u h => by rw [h.2.2.1 x hxo hx30, hx]; simp)
    (fun k u hk ⟨a, b, c, d⟩ => by
      refine ⟨_, _, exec_block O 2 3 [.nadd out out 5, .nadd 30 30 3] (by simp [Plain]) u,
        ⟨?_, ?_, fun y p q => ?_, by simp [runB, eff, d]⟩, by simp⟩
      · simp only [runB, eff]; simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        rw [a, c 3 (by omega) (by omega), h3]
      · simp only [runB, eff]; simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        rw [b, c 5 (by omega) (by omega), h5]; ring
      · simp only [runB, eff]; simp (disch := omega) only [Function.update_of_ne]
        exact c y p q) 0 v1 (by omega) ⟨b30, by rw [bout]; simp, g1, by simp [hv1, runB, eff]⟩
  exact ⟨v2, _, exec_seqs2 e1 e2, c1, c2, c3, by simp at ht2 ⊢; omega⟩

/-- the flag computed for one arc -/
def dfl (f c a b : ℕ) : ℕ := if 0 < f then (if 0 < c then 1 else if 0 < a then (if 0 < b then 1 else 0) else 0) else 0

lemma dite_spec (O : Oracle) (z : Mem) (h2 : z.N 2 = 0) (h3 : z.N 3 = 1) (hp2 : z.N 42 ≠ 2)
    (hp3 : z.N 42 ≠ 3) :
    ∃ z' t, Exec O 2 3 (iteN 2 38 (iteN 2 41 (nst 42 3) (iteN 2 39 (iteN 2 40 (nst 42 3) (nst 42 2))
      (nst 42 2))) (nst 42 2)) z z' t ∧
      z'.N = Function.update z.N (z.N 42) (dfl (z.N 38) (z.N 41) (z.N 39) (z.N 40)) ∧ z'.R = z.R ∧
      t ≤ 7 := by
  have st : ∀ c, (c = 2 ∨ c = 3) → Exec O 2 3 (nst 42 c) z (eff O (.nstore 42 c) z) 1 ∧
      (eff O (.nstore 42 c) z).N = Function.update z.N (z.N 42) (z.N c) ∧
      (eff O (.nstore 42 c) z).R = z.R ∧
      (eff O (.nstore 42 c) z).N 2 < (eff O (.nstore 42 c) z).N 3 := by
    intro c hc
    refine ⟨Exec.ins _ z trivial, by simp [eff], by simp [eff], ?_⟩
    simp only [eff]
    simp (disch := omega) only [Function.update_of_ne]
    rw [h2, h3]; omega
  obtain ⟨e2, n2, r2, p2⟩ := st 2 (Or.inl rfl)
  obtain ⟨e3, n3, r3, p3⟩ := st 3 (Or.inr rfl)
  rw [h2] at n2; rw [h3] at n3
  unfold dfl
  by_cases hf : 0 < z.N 38
  · by_cases hc : 0 < z.N 41
    · exact ⟨_, _, Exec.iteN_t 2 38 _ _ z _ _ (by rw [h2]; exact hf)
        (Exec.iteN_t 2 41 _ _ z _ _ (by rw [h2]; exact hc) e3), by rw [n3, if_pos hf, if_pos hc], r3,
        by omega⟩
    · by_cases ha : 0 < z.N 39
      · by_cases hb : 0 < z.N 40
        · exact ⟨_, _, Exec.iteN_t 2 38 _ _ z _ _ (by rw [h2]; exact hf)
            (Exec.iteN_f 2 41 _ _ z _ _ (by rw [h2]; exact hc)
              (Exec.iteN_t 2 39 _ _ z _ _ (by rw [h2]; exact ha)
                (Exec.iteN_t 2 40 _ _ z _ _ (by rw [h2]; exact hb) e3)) p3),
            by rw [n3, if_pos hf, if_neg hc, if_pos ha, if_pos hb], r3, by omega⟩
        · exact ⟨_, _, Exec.iteN_t 2 38 _ _ z _ _ (by rw [h2]; exact hf)
            (Exec.iteN_f 2 41 _ _ z _ _ (by rw [h2]; exact hc)
              (Exec.iteN_t 2 39 _ _ z _ _ (by rw [h2]; exact ha)
                (Exec.iteN_f 2 40 _ _ z _ _ (by rw [h2]; exact hb) e2 p2)) p2),
            by rw [n2, if_pos hf, if_neg hc, if_pos ha, if_neg hb], r2, by omega⟩
      · exact ⟨_, _, Exec.iteN_t 2 38 _ _ z _ _ (by rw [h2]; exact hf)
          (Exec.iteN_f 2 41 _ _ z _ _ (by rw [h2]; exact hc)
            (Exec.iteN_f 2 39 _ _ z _ _ (by rw [h2]; exact ha) e2 p2) p2),
          by rw [n2, if_pos hf, if_neg hc, if_neg ha], r2, by omega⟩
  · exact ⟨_, _, Exec.iteN_f 2 38 _ _ z _ _ (by rw [h2]; exact hf) e2 p2,
      by rw [n2, if_neg hf], r2, by omega⟩

lemma blk3 (O : Oracle) (z : Mem) (p1 : 47 ≤ z.N 37 + z.N 43) (p2 : 47 ≤ z.N 45 + z.N 32)
    (p3 : 47 ≤ z.N 45 + z.N 43) :
    (runB O [.nadd 42 37 43, .nload 39 42, .nadd 42 45 32, .nload 40 42, .nadd 42 45 43,
      .nload 41 42, .nadd 42 36 27] z).N 39 = z.N (z.N 37 + z.N 43) ∧
    (runB O [.nadd 42 37 43, .nload 39 42, .nadd 42 45 32, .nload 40 42, .nadd 42 45 43,
      .nload 41 42, .nadd 42 36 27] z).N 40 = z.N (z.N 45 + z.N 32) ∧
    (runB O [.nadd 42 37 43, .nload 39 42, .nadd 42 45 32, .nload 40 42, .nadd 42 45 43,
      .nload 41 42, .nadd 42 36 27] z).N 41 = z.N (z.N 45 + z.N 43) ∧
    (runB O [.nadd 42 37 43, .nload 39 42, .nadd 42 45 32, .nload 40 42, .nadd 42 45 43,
      .nload 41 42, .nadd 42 36 27] z).N 42 = z.N 36 + z.N 27 := by
  simp (disch := (simp only [NKeep]; omega)) only [runB_cons', runB_nil', eff_nload_self,
    eff_nadd_self, eff_keepN']
  exact ⟨trivial, trivial, trivial, trivial⟩

lemma blk3f (O : Oracle) (z : Mem) (x : ℕ) (a : x ≠ 42) (b : x ≠ 39) (c : x ≠ 40) (d : x ≠ 41) :
    (runB O [.nadd 42 37 43, .nload 39 42, .nadd 42 45 32, .nload 40 42, .nadd 42 45 43,
      .nload 41 42, .nadd 42 36 27] z).N x = z.N x := by
  exact runB_keepN O x _ z (by simp only [List.forall_mem_cons, NKeep, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; omega)

/-- the state during the `D` phase -/
structure DS (u sR : Mem) (k : ℕ) (v : Mem) : Prop where
  n27 : v.N 27 = k
  n37 : v.N 37 = RMBa m A + sv * n
  n38 : v.N 38 = rmv n m A sR sv tv
  fr : FrM (DBa n m A) (JBa n m A) sR v
  fl : ∀ e < k, v.N (DBa n m A + e) = dfl (rmv n m A sR sv tv) (rmv n m A sR (hd e) (tl e))
    (rmv n m A sR sv (tl e)) (rmv n m A sR (hd e) tv)

theorem dbody_spec (O : Oracle) (u sR : Mem) (hL : Lay n m A sv tv tl hd w u)
    (hF : FrM (RMBa m A) (DBa n m A) u sR) (hsv : sv < n) (htv : tv < n)
    (htl : ∀ e < m, tl e < n) (hhd : ∀ e < m, hd e < n) (k : ℕ) (hk : k < m) (v : Mem)
    (hD : DS (n := n) (m := m) (A := A) (sv := sv) (tv := tv) (tl := tl) (hd := hd) u sR k v) :
    ∃ v' t, Exec O 2 3 IC42P.dBody v v' t ∧
      DS (n := n) (m := m) (A := A) (sv := sv) (tv := tv) (tl := tl) (hd := hd) u sR (k + 1) v' ∧
      t ≤ 4 * n + 24 := by
  have hA := hL.ha
  have hn1 := hL.hn
  have hR : RMBa m A = A + 50 + m + m := rfl
  have hD' : DBa n m A = RMBa m A + n * n := rfl
  have hJ : JBa n m A = DBa n m A + m := rfl
  have hA64 : 64 ≤ A := by omega
  have hLR : Lay n m A sv tv tl hd w sR := lay_frM hL hF
  have hLv : Lay n m A sv tv tl hd w v := lay_frM_gen hLR (by omega) hD.fr
  have htk := htl k hk
  have hhk := hhd k hk
  -- block 1
  set l1 : List Instr := [.nadd 42 33 27, .nload 43 42, .nadd 42 34 27, .nload 44 42] with hl1
  have e1 := exec_block O 2 3 l1 (by simp [hl1, Plain]) v
  set v1 := runB O l1 v with hv1
  have g1 : ∀ x, x ≠ 42 → x ≠ 43 → x ≠ 44 → v1.N x = v.N x := fun x a b c => by
    simp only [hv1, hl1, runB, eff]; simp (disch := omega) only [Function.update_of_ne]
  have q1 : v1.N 43 = tl k ∧ v1.N 44 = hd k := by
    simp only [hv1, hl1, runB, eff]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    rw [hLv.tb, hLv.hb, hD.n27]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    exact ⟨hLv.tl k hk, hLv.hd k hk⟩
  have R1 : v1.R = v.R := by simp [hv1, hl1, runB, eff]
  -- row of the head
  obtain ⟨v2, t2, e2, c45, g2, R2, ht2⟩ := mulRow_spec (n := n) O 44 45 (hd k) (RMBa m A) v1
    (by rw [g1 2 (by omega) (by omega) (by omega), hLv.z0])
    (by rw [g1 3 (by omega) (by omega) (by omega), hLv.z1])
    (by rw [g1 5 (by omega) (by omega) (by omega), hLv.n5])
    (by rw [g1 35 (by omega) (by omega) (by omega), hLv.rmb]) q1.2 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  -- block 3
  set l3 : List Instr := [.nadd 42 37 43, .nload 39 42, .nadd 42 45 32, .nload 40 42, .nadd 42 45 43,
    .nload 41 42, .nadd 42 36 27] with hl3
  have e3 := exec_block O 2 3 l3 (by simp [hl3, Plain]) v2
  set v3 := runB O l3 v2 with hv3
  have rmR : ∀ a b, a < n → b < n → v2.N (RMBa m A + a * n + b) = rmv n m A sR a b := fun a b ha hb => by
    have := cell_lt ha hb
    rw [g2 _ (by omega) (by omega), g1 _ (by omega) (by omega) (by omega),
      hD.fr.1 _ (by unfold TmpR; omega) (Or.inl (by omega))]; rfl
  have v2_37 : v2.N 37 = RMBa m A + sv * n := by
    rw [g2 37 (by omega) (by omega), g1 37 (by omega) (by omega) (by omega), hD.n37]
  have v2_43 : v2.N 43 = tl k := by rw [g2 43 (by omega) (by omega), q1.1]
  have v2_32 : v2.N 32 = tv := by
    rw [g2 32 (by omega) (by omega), g1 32 (by omega) (by omega) (by omega), hLv.t32]
  have v2_36 : v2.N 36 = DBa n m A := by
    rw [g2 36 (by omega) (by omega), g1 36 (by omega) (by omega) (by omega), hLv.db]
  have v2_27 : v2.N 27 = k := by
    rw [g2 27 (by omega) (by omega), g1 27 (by omega) (by omega) (by omega), hD.n27]
  have c1 := cell_lt hsv htk
  have c2 := cell_lt hhk htv
  have c3 := cell_lt hhk htk
  have q3 : v3.N 39 = rmv n m A sR sv (tl k) ∧ v3.N 40 = rmv n m A sR (hd k) tv ∧
      v3.N 41 = rmv n m A sR (hd k) (tl k) ∧ v3.N 42 = DBa n m A + k := by
    obtain ⟨a1, a2, a3, a4⟩ := blk3 O v2 (by rw [v2_37, v2_43]; omega) (by rw [c45, v2_32]; omega)
      (by rw [c45, v2_43]; omega)
    rw [v2_37, v2_43] at a1; rw [c45, v2_32] at a2; rw [c45, v2_43] at a3; rw [v2_36, v2_27] at a4
    refine ⟨?_, ?_, ?_, a4⟩
    · rw [a1, rmR _ _ hsv htk]
    · rw [a2, rmR _ _ hhk htv]
    · rw [a3, rmR _ _ hhk htk]
  have g3 : ∀ x, x ≠ 42 → x ≠ 39 → x ≠ 40 → x ≠ 41 → v3.N x = v2.N x := fun x a b c d =>
    blk3f O v2 x a b c d
  have R3 : v3.R = v2.R := by simp [hv3, hl3, runB, eff]
  have v3_38 : v3.N 38 = rmv n m A sR sv tv := by
    rw [g3 38 (by omega) (by omega) (by omega) (by omega), g2 38 (by omega) (by omega),
      g1 38 (by omega) (by omega) (by omega), hD.n38]
  -- the flag
  obtain ⟨v4, t4, e4, N4, R4, ht4⟩ := dite_spec O v3
    (by rw [g3 2 (by omega) (by omega) (by omega) (by omega), g2 2 (by omega) (by omega),
      g1 2 (by omega) (by omega) (by omega), hLv.z0])
    (by rw [g3 3 (by omega) (by omega) (by omega) (by omega), g2 3 (by omega) (by omega),
      g1 3 (by omega) (by omega) (by omega), hLv.z1])
    (by rw [q3.2.2.2]; omega) (by rw [q3.2.2.2]; omega)
  rw [q3.2.2.2, v3_38, q3.1, q3.2.1, q3.2.2.1] at N4
  -- increment
  have e5 := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 27 27 3) v4 trivial
  set v5 := eff O (.nadd 27 27 3) v4 with hv5
  have g5 : ∀ x, x ≠ 27 → v5.N x = v4.N x := fun x hx => by
    simp only [hv5, eff]; simp (disch := omega) only [Function.update_of_ne]
  have big : ∀ x, x ≠ 27 → x ≠ 30 → x ≠ 39 → x ≠ 40 → x ≠ 41 → x ≠ 42 → x ≠ 43 → x ≠ 44 →
      x ≠ 45 → x ≠ DBa n m A + k → v5.N x = v.N x := fun x a b c d f g h i j l => by
    rw [g5 x a, N4, Function.update_of_ne l, g3 x g c d f, g2 x j b, g1 x g h i]
  refine ⟨v5, _, exec_seqs5 e1 e2 e3 e4 e5, ⟨?_, ?_, ?_, ⟨fun y p q => ?_, ?_⟩, fun e he => ?_⟩, ?_⟩
  · simp only [hv5, eff, Function.update_self]
    rw [N4, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      g3 27 (by omega) (by omega) (by omega) (by omega), v2_27, g3 3 (by omega) (by omega) (by omega)
      (by omega), g2 3 (by omega) (by omega), g1 3 (by omega) (by omega) (by omega), hLv.z1]
  · rw [big 37 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), hD.n37]
  · rw [big 38 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), hD.n38]
  · unfold TmpR at p
    rw [big y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), hD.fr.1 y (by unfold TmpR; omega) q]
  · simp [hv5, eff, R4, R3, R2, R1, hD.fr.2]
  · by_cases hek : e = k
    · subst hek
      rw [g5 _ (by omega), N4, Function.update_self]
    · rw [big _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega), hD.fl e (by omega)]
  · simp [hl1, hl3] at ht2 ht4 ⊢; omega

theorem dphase_spec (O : Oracle) (u sR : Mem) (hL : Lay n m A sv tv tl hd w u)
    (hF : FrM (RMBa m A) (DBa n m A) u sR) (hsv : sv < n) (htv : tv < n)
    (htl : ∀ e < m, tl e < n) (hhd : ∀ e < m, hd e < n) :
    ∃ sD t, Exec O 2 3 dphase sR sD t ∧
      DS (n := n) (m := m) (A := A) (sv := sv) (tv := tv) (tl := tl) (hd := hd) u sR m sD ∧
      t ≤ m * (4 * n + 26) + 4 * n + 12 := by
  have hA := hL.ha
  have hn1 := hL.hn
  have hR : RMBa m A = A + 50 + m + m := rfl
  have hD' : DBa n m A = RMBa m A + n * n := rfl
  have hJ : JBa n m A = DBa n m A + m := rfl
  have hA64 : 64 ≤ A := by omega
  have hLR : Lay n m A sv tv tl hd w sR := lay_frM hL hF
  obtain ⟨v1, t1, e1, c37, g1, R1, ht1⟩ := mulRow_spec (n := n) O 15 37 sv (RMBa m A) sR hLR.z0 hLR.z1
    hLR.n5 hLR.rmb hLR.s15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have e2 := exec_block O 2 3 [.nadd 42 37 32, .nload 38 42, .nconst 27 0] (by simp [Plain]) v1
  set v2 := runB O [.nadd 42 37 32, .nload 38 42, .nconst 27 0] v1 with hv2
  have c := cell_lt hsv htv
  have v1_32 : v1.N 32 = tv := by rw [g1 32 (by omega) (by omega), hLR.t32]
  have q2 : v2.N 38 = v1.N (RMBa m A + sv * n + tv) ∧ v2.N 27 = 0 := by
    simp only [hv2, runB, eff]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    rw [c37, v1_32]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    exact ⟨trivial, trivial⟩
  have g2 : ∀ x, x ≠ 42 → x ≠ 38 → x ≠ 27 → v2.N x = v1.N x := fun x a b d => by
    simp only [hv2, runB, eff]; simp (disch := omega) only [Function.update_of_ne]
  have D0 : DS (n := n) (m := m) (A := A) (sv := sv) (tv := tv) (tl := tl) (hd := hd) u sR 0 v2 :=
    ⟨q2.2, by rw [g2 37 (by omega) (by omega) (by omega), c37],
      by rw [q2.1, g1 _ (by omega) (by omega)]; rfl,
      ⟨fun y p q => by
        unfold TmpR at p
        rw [g2 y (by omega) (by omega) (by omega), g1 y (by omega) (by omega)],
        by simp [hv2, runB, eff, R1]⟩, fun e he => absurd he (by omega)⟩
  obtain ⟨sD, t3, e3, hDs, ht3⟩ := for_rule O 2 3 27 13 IC42P.dBody 0 m (4 * n + 24)
    (DS (n := n) (m := m) (A := A) (sv := sv) (tv := tv) (tl := tl) (hd := hd) u sR)
    (fun k v h => by
      have hLv : Lay n m A sv tv tl hd w v := lay_frM_gen hLR (by omega) h.fr
      rw [hLv.z0, hLv.z1]; omega)
    (fun k v h => by rw [h.n27]; simp)
    (fun k v h => by
      have hLv : Lay n m A sv tv tl hd w v := lay_frM_gen hLR (by omega) h.fr
      rw [hLv.m13]; simp)
    (fun k v hk h => dbody_spec O u sR hL hF hsv htv htl hhd k hk v h) 0 v2 (by omega) D0
  refine ⟨sD, _, exec_seqs3 e1 e2 e3, hDs, ?_⟩
  simp at ht3 ⊢; first | omega | (ring_nf at *; omega) | nlinarith

end IC42P

end

-- ===== Solutions/IC33V2.lean =====
section

set_option autoImplicit false

namespace IC33P
open IdentifyControl ICRAM Code IC61P Matrix

def vec (m : ℕ) (s : Mem) (a : ℕ) : Fin m → ℝ := fun t => s.R (a + t.val)

variable {m : ℕ}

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

/-- the family after appending `x` at slot `r` -/
def app (U : ℕ → Fin m → ℝ) (r : ℕ) (x : Fin m → ℝ) : ℕ → Fin m → ℝ :=
  fun i => if i = r then x else U i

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

/-- the stored orthogonal vectors -/
def Uf (m k : ℕ) (s : Mem) : ℕ → Fin m → ℝ := fun j => vec m s (UB m k + j * m)

def RFr (m k : ℕ) (s s' : Mem) : Prop :=
  ∀ y, (y ≤ 1 ∨ 8 ≤ y) → (y < RRa m k ∨ RRa m k + m ≤ y) → s'.R y = s.R y

end IC33P

end

-- ===== Solutions/IC42L.lean =====
section

set_option autoImplicit false

/-! # A Gram–Schmidt layer of generic dimension `d`

The vector primitives of the Corollary 3.3 program (`reduceC`, `testC`, `appendC`) with the
dimension `d` in cell 4, the orthogonal vectors at `UBa + j·d` (cell 7) and the residual at `RRa`
(cell 9): a copy of `IC33V3`/`IC33V4` with the layout of Corollary 3.3 replaced by `GLy`. -/

namespace IC42
open IdentifyControl ICRAM Code IC61P Matrix IC33 IC33P

variable {d UBa RRa K : ℕ}

structure GLy (d UBa RRa : ℕ) (s : Mem) : Prop where
  z0 : s.N 2 = 0
  z1 : s.N 3 = 1
  hm : s.N 4 = d
  ub : s.N 7 = UBa
  rr : s.N 9 = RRa
  r0 : s.R 0 = 0
  r1 : s.R 1 = 1

/-- the stored orthogonal vectors -/
def GUf (d UBa : ℕ) (s : Mem) : ℕ → Fin d → ℝ := fun j => IC33P.vec d s (UBa + j * d)

def GRFr (d RRa : ℕ) (s s' : Mem) : Prop :=
  ∀ y, (y ≤ 1 ∨ 8 ≤ y) → (y < RRa ∨ RRa + d ≤ y) → s'.R y = s.R y

/-- the Gram–Schmidt state: `cnt` orthogonal nonzero vectors spanning `V` -/
structure GGS (d UBa RRa : ℕ) (s : Mem) (cnt : ℕ) (V : Submodule ℝ (Fin d → ℝ)) : Prop where
  lay : GLy d UBa RRa s
  c10 : s.N 10 = cnt
  c11 : s.N 11 = UBa + cnt * d
  orth : OrthoNZ (GUf d UBa s) cnt
  sp : spanU (GUf d UBa s) cnt = V

end IC42

end

-- ===== Solutions/IC33V4.lean =====
section

set_option autoImplicit false

namespace IC33P
open IdentifyControl ICRAM Code IC61P Matrix IC33

variable {m k : ℕ} (w : Fin m → ℝ) (xs : Fin (k + 1) → Fin m → ℝ)

/-- the Gram–Schmidt state: `cnt` orthogonal nonzero vectors spanning `V` -/
structure GS (s : Mem) (cnt : ℕ) (V : Submodule ℝ (Fin m → ℝ)) : Prop where
  lay : Lay w xs s
  c10 : s.N 10 = cnt
  c11 : s.N 11 = UB m k + cnt * m
  orth : OrthoNZ (Uf m k s) cnt
  sp : spanU (Uf m k s) cnt = V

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

end Greedy

/-! ### The matroid `A_X` -/

section AX
variable {m k : ℕ} (xs : Fin (k + 1) → Fin m → ℝ)

def Dv : Fin k → Fin m → ℝ := fun i => xs i.succ - xs 0

noncomputable def nu : Fin k ⊕ Fin m → Fin m → ℝ := Sum.elim (Dv xs) (fun e => Pi.single e 1)

def Sj (J : Finset (Fin m)) : Set (Fin k ⊕ Fin m) := Set.range Sum.inl ∪ Sum.inr '' (J : Set (Fin m))

end AX

end IC33

end

-- ===== Solutions/IC33V5.lean =====
section

set_option autoImplicit false

namespace IC33P
open IdentifyControl ICRAM Code IC61P Matrix IC33

variable {m k : ℕ} (w : Fin m → ℝ) (xs : Fin (k + 1) → Fin m → ℝ)

/-- the span of the first `j` difference vectors -/
noncomputable def Vd (j : ℕ) : Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ (Dv xs '' {i : Fin k | i.val < j})

structure DI (j : ℕ) (u : Mem) : Prop where
  n14 : u.N 14 = j
  n13 : u.N 13 = Bb m k + m + (j + 1) * m
  gs : ∃ cnt, cnt ≤ j ∧ GS w xs u cnt (Vd xs j)
  hi : ∀ x, 40 ≤ x → u.N x = 0

end IC33P

end

-- ===== Solutions/IC33V6.lean =====
section

set_option autoImplicit false

namespace IC33P
open IdentifyControl ICRAM Code IC61P Matrix IC33

variable {m k : ℕ} (w : Fin m → ℝ) (xs : Fin (k + 1) → Fin m → ℝ)

/-- the initial memory -/
noncomputable def mem33 : Mem :=
  ⟨fun i => (basisInput w xs).2.getD i 0, fun i => (basisInput w xs).1.getD i 0⟩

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

structure GI (r : ℕ) (u : Mem) : Prop where
  n26 : u.N 26 = r
  st : ∃ (P J : Finset (Fin m)) (cnt : ℕ), P.card = r ∧ GInvA (InAX xs) w P J ∧
    cnt ≤ k + J.card ∧ GS w xs u cnt (Submodule.span ℝ (nu xs '' Sj (k := k) J)) ∧
    Flg u (40 + m) P ∧ Flg u 40 J
  hi : ∀ x, 40 + m + m ≤ x → u.N x = 0

end IC33P

end

-- ===== Solutions/IC42S.lean =====
section

set_option autoImplicit false

/-! # The scan for the unprocessed element of maximum weight, generic bases

A copy of `IC33P.sbody_spec`/`IC33P.scan_spec` with the processed flags at `PB` (cell 25), the
weights at `WB` (cell 6) and the number of elements in cell 13. -/

namespace IC42
open IdentifyControl ICRAM Code IC61P IC33P

variable {m PB WB : ℕ} (w : Fin m → ℝ)

end IC42

end

-- ===== Solutions/IC42V8.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2: the incidence vector of an arc in the residual -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P IC42 IC46

end IC42P

end

-- ===== Solutions/IC42V9.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2: one round of the greedy algorithm -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P IC42 IC46 IC33 CombOpt.MatroidPolytope

variable {n m A sv tv : ℕ} {tl hd : ℕ → ℕ} {w : ℕ → ℝ}

/-- the arcs with a positive `D` flag -/
def Dset (m : ℕ) (dv : ℕ → ℕ) : Finset (Fin m) := Finset.univ.filter (fun e => 0 < dv e.val)

/-- the weights on `Fin m` -/
def cw (m : ℕ) (w : ℕ → ℝ) : Fin m → ℝ := fun e => w e.val

/-- the greedy invariant after `r` rounds -/
structure GI (G : Digraph (Fin n) (Fin m)) (dv : ℕ → ℕ) (r : ℕ) (u : Mem) : Prop where
  n26 : u.N 26 = r
  lay : Lay n m A sv tv tl hd w u
  df : ∀ e < m, u.N (DBa n m A + e) = dv e
  st : ∃ (P J : Finset (Fin m)) (cnt : ℕ), P.card = r ∧ GInvA (LinI (inc G) (Dset m dv)) (cw m w) P J ∧
    cnt ≤ J.card ∧
    GGS n (m + 16 + m) (RRa n m) u cnt (Submodule.span ℝ (inc G '' (J : Set (Fin m)))) ∧
    Flg u (PBa n m A) P ∧ Flg u (JBa n m A) J

end IC42P

end

-- ===== Solutions/IC42V10.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2: initialisation and the greedy phase -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P IC42 IC46 IC33 CombOpt.MatroidPolytope

variable {n m A sv tv : ℕ} {tl hd : ℕ → ℕ} {w : ℕ → ℝ}

lemma lay_frG {lo hi : ℕ} {u s : Mem} (h : Lay n m A sv tv tl hd w u) (hlo : RMBa m A ≤ lo)
    (hf : FrM lo hi u s) : Lay n m A sv tv tl hd w s :=
  lay_keep h (fun x hx => hf.1 x (layN_tmp hx) (Or.inl (by
      unfold LayN at hx; simp only [RMBa] at hlo; have := h.ha; omega)))
    (fun y _ => by rw [hf.2])
    (fun y h1 h2 => hf.1 y (by unfold TmpR; have := h.ha; omega) (Or.inl (by simp only [RMBa] at hlo; omega)))

structure ZI (u0 : Mem) (i : ℕ) (v : Mem) : Prop where
  n14 : v.N 14 = i
  fN : ∀ x, x ≠ 14 → x ≠ 30 → (x < JBa n m A ∨ JBa n m A + m + m ≤ x) → v.N x = u0.N x
  fR : v.R = u0.R
  z : ∀ e < i, v.N (JBa n m A + e) = 0 ∧ v.N (PBa n m A + e) = 0

end IC42P

end

-- ===== Solutions/IC42V11.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2: the output loop -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P IC42 IC46 IC33 CombOpt.MatroidPolytope

variable {n m A sv tv : ℕ} {tl hd : ℕ → ℕ} {w : ℕ → ℝ}

/-- the output flag of arc `e` -/
noncomputable def oval (J : Finset (Fin m)) (dv : ℕ → ℕ) (w : ℕ → ℝ) (e : Fin m) : ℕ :=
  if e ∈ J then 0 else if 0 < dv e.val then 1 else if w e.val < 0 then 1 else 0

structure OI (u0 : Mem) (J : Finset (Fin m)) (dv : ℕ → ℕ) (i : ℕ) (v : Mem) : Prop where
  n14 : v.N 14 = i
  fN : ∀ x, x ≠ 14 → x ≠ 30 → x ≠ 31 → x ≠ 37 → (x < OBa n m A ∨ OBa n m A + m ≤ x) → v.N x = u0.N x
  fR : ∀ y, y ≠ 9 → v.R y = u0.R y
  out : ∀ e : Fin m, e.val < i → v.N (OBa n m A + e.val) = oval J dv w e

end IC42P

end

-- ===== Solutions/IC42Main.lean =====
section

set_option autoImplicit false

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P IC42 IC46 IC33 CombOpt.MatroidPolytope

section Input
variable (G : DigraphInst) (s t : Fin G.n) (w : Fin G.arcs.length → ℝ)

/-- the initial memory -/
noncomputable def mem42 : Mem :=
  ⟨fun i => (graphInput G s t w).2.getD i 0, fun i => (graphInput G s t w).1.getD i 0⟩

lemma mem42_N0 : (mem42 G s t w).N 0 = G.n := by simp [mem42, graphInput]
lemma mem42_N1 : (mem42 G s t w).N 1 = G.arcs.length := by simp [mem42, graphInput]
lemma mem42_N2 : (mem42 G s t w).N 2 = s.val := by simp [mem42, graphInput]
lemma mem42_N3 : (mem42 G s t w).N 3 = t.val := by simp [mem42, graphInput]
lemma mem42_tl (e : Fin G.arcs.length) : (mem42 G s t w).N (4 + e.val) = (G.arcs.get e).1.val := by
  simp only [mem42, graphInput]
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simp),
    show 4 + e.val - [G.n, G.arcs.length, s.val, t.val].length = e.val by simp]
  simp [List.getD_eq_getElem?_getD]
lemma mem42_hd (e : Fin G.arcs.length) :
    (mem42 G s t w).N (4 + G.arcs.length + e.val) = (G.arcs.get e).2.val := by
  simp only [mem42, graphInput]
  rw [List.getD_append_right _ _ _ _ (by simp; omega),
    show 4 + G.arcs.length + e.val - ([G.n, G.arcs.length, s.val, t.val] ++
      G.arcs.map (fun p => p.1.val)).length = e.val by simp; omega]
  simp [List.getD_eq_getElem?_getD]
end Input

lemma dfl_pos (f c a b : ℕ) : 0 < dfl f c a b ↔ 0 < f ∧ (0 < c ∨ (0 < a ∧ 0 < b)) := by
  unfold dfl; split_ifs <;> omega

end IC42P

end

-- ===== Solutions/IC42CA.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2, phase A as a statement about the compiled program -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P IC42 IC46 IC33

lemma reach_rtg {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (G : Digraph V E)
    (u v : V) : Reach G u v ↔
      Relation.ReflTransGen (fun a b => ∃ f, G.tail f = a ∧ G.head f = b) u v := by
  constructor
  · rintro ⟨l, hl⟩
    induction l generalizing u with
    | nil => rw [isWalk_nil] at hl; subst hl; exact Relation.ReflTransGen.refl
    | cons a l ih =>
      obtain ⟨h1, h2⟩ := hl
      exact Relation.ReflTransGen.head ⟨a, h1, rfl⟩ (ih _ h2)
  · intro h
    induction h with
    | refl => exact Reach.refl G u
    | tail _ hbc ih =>
      obtain ⟨f, h1, h2⟩ := hbc
      subst h1 h2
      exact Reach.trans G ih (Reach.arc G f)

lemma codeAt_A : CodeAt P42 0 (compile 2 3 0 progA) := by
  have h : CodeAt P42 0 (compile 2 3 0 progA ++ compile 2 3 (0 + progA.size) progB) := by
    intro k _; rw [Nat.zero_add]; rfl
  exact h.left

end IC42P

namespace IdentifyControl
open ICRAM Code IC61P IC33P IC42 IC46 IC33 IC42P

theorem cor42_phaseA (G : DigraphInst) (s t : Fin G.n) (w : Fin G.arcs.length → ℝ) :
    ∃ (T : ℕ) (u : ICRAM.Mem),
      (step IC42P.P42 noOracle)^[T] (initState (graphInput G s t w).1 (graphInput G s t w).2) =
        ⟨IC42P.progA.size, u.R, u.N⟩ ∧
      T ≤ (40 * (G.arcs.length + G.n) + 200) + (4 * (G.n * G.n) + 5 * G.n + 10) +
        (G.n * (G.arcs.length * (9 * G.n + 14) + 8) + 3) +
        (G.arcs.length * (4 * G.n + 26) + 4 * G.n + 12) ∧
      IC42P.Lay G.n G.arcs.length (64 * (G.arcs.length + G.n)) s.val t.val
        (fun e => (graphInput G s t w).1.getD (4 + e) 0)
        (fun e => (graphInput G s t w).1.getD (4 + G.arcs.length + e) 0)
        (fun e => (graphInput G s t w).2.getD e 0) u ∧
      ∀ e : Fin G.arcs.length,
        0 < u.N (IC42P.DBa G.n G.arcs.length (64 * (G.arcs.length + G.n)) + e.val) ↔
          (Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
              s t ∧
            ((Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
                s (G.toDigraph.tail e) ∧
              Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
                (G.toDigraph.head e) t) ∨
             Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
                (G.toDigraph.head e) (G.toDigraph.tail e)))
 := by
  set O := noOracle
  have hn : 1 ≤ G.n := by have := s.2; omega
  obtain ⟨s1, t1, e1, hL1, ht1⟩ := pro_spec O (mem42 G s t w) G.n G.arcs.length (mem42_N0 G s t w)
    (mem42_N1 G s t w) hn
  set Gd := G.toDigraph with hGd
  have htl : ∀ e : Fin G.arcs.length, (mem42 G s t w).N (4 + e.val) = (Gd.tail e).val :=
    fun e => mem42_tl G s t w e
  have hhd : ∀ e : Fin G.arcs.length, (mem42 G s t w).N (4 + G.arcs.length + e.val) = (Gd.head e).val :=
    fun e => mem42_hd G s t w e
  obtain ⟨s2, t2, e2, hF2, hdiag, ht2⟩ := rinit_spec O s1 hL1
  obtain ⟨s3, t3, e3, hF3, hreach, h01, ht3⟩ := rounds_spec O Gd htl hhd s1 s2 hL1 hF2 hdiag
  have hsv : (mem42 G s t w).N 2 < G.n := by rw [mem42_N2]; exact s.2
  have htv : (mem42 G s t w).N 3 < G.n := by rw [mem42_N3]; exact t.2
  have htl' : ∀ e < G.arcs.length, (mem42 G s t w).N (4 + e) < G.n := fun e he => by
    rw [htl ⟨e, he⟩]; exact (Gd.tail _).2
  have hhd' : ∀ e < G.arcs.length, (mem42 G s t w).N (4 + G.arcs.length + e) < G.n := fun e he => by
    rw [hhd ⟨e, he⟩]; exact (Gd.head _).2
  obtain ⟨s4, t4, e4, hDS, ht4⟩ := dphase_spec O s1 s3 hL1 hF3 hsv htv htl' hhd'
  have hL4 := lay_frG (lay_frM hL1 hF3) (Nat.le_add_right _ _) hDS.fr
  have ex : Exec O 2 3 progA (mem42 G s t w) s4 (t1 + (t2 + (t3 + (t4 + 0)))) :=
    exec_seq' e1 (exec_seq' e2 (exec_seq' e3 (exec_seq' e4 (Exec.skip _))))
  have hrun := exec_compile O 2 3 progA _ _ _ ex P42 0 codeAt_A
  rw [zero_add] at hrun
  have hpos : ∀ a b : Fin G.n, 0 < rmv G.n G.arcs.length (64 * (G.arcs.length + G.n)) s3 a b ↔
      Reach Gd a b := fun a b => by
    rw [← hreach a b]; rcases h01 a b with h | h <;> simp [h]
  refine ⟨_, s4, hrun, by omega, ?_, fun e => ?_⟩
  · rw [mem42_N2, mem42_N3] at hL4; exact hL4
  · rw [hDS.fl e.val e.2, dfl_pos, mem42_N2, mem42_N3, htl e, hhd e, hpos, hpos, hpos, hpos,
      reach_rtg, reach_rtg, reach_rtg, reach_rtg]
    tauto

end IdentifyControl

end

open IdentifyControl

theorem solution (G : DigraphInst) (s t : Fin G.n) (w : Fin G.arcs.length → ℝ) :
    ∃ (T : ℕ) (u : ICRAM.Mem),
      (step IC42P.P42 noOracle)^[T] (initState (graphInput G s t w).1 (graphInput G s t w).2) =
        ⟨IC42P.progA.size, u.R, u.N⟩ ∧
      T ≤ (40 * (G.arcs.length + G.n) + 200) + (4 * (G.n * G.n) + 5 * G.n + 10) +
        (G.n * (G.arcs.length * (9 * G.n + 14) + 8) + 3) +
        (G.arcs.length * (4 * G.n + 26) + 4 * G.n + 12) ∧
      IC42P.Lay G.n G.arcs.length (64 * (G.arcs.length + G.n)) s.val t.val
        (fun e => (graphInput G s t w).1.getD (4 + e) 0)
        (fun e => (graphInput G s t w).1.getD (4 + G.arcs.length + e) 0)
        (fun e => (graphInput G s t w).2.getD e 0) u ∧
      ∀ e : Fin G.arcs.length,
        0 < u.N (IC42P.DBa G.n G.arcs.length (64 * (G.arcs.length + G.n)) + e.val) ↔
          (Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
              s t ∧
            ((Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
                s (G.toDigraph.tail e) ∧
              Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
                (G.toDigraph.head e) t) ∨
             Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
                (G.toDigraph.head e) (G.toDigraph.tail e)))
 :=
  IdentifyControl.cor42_phaseA G s t w
