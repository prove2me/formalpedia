-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.reach_main18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:58:42.327805+00:00
-- url     : https://prove2.me/submissions/b138d712-ccd0-4457-9d6f-b4e020c93a42

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Theorems.hex_bc.hex_5d.Thm_LindbladStructLearn_Mach_B_post18
import Theorems.hex_2f.hex_91.Thm_LindbladStructLearn_Mach_B_phase1P

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_succ (N : ℕ) (s s' : MState) :
    Reach P n evo (N + 1) s s' ↔ ∃ b ∈ branches P n evo s, b.1 ≠ 0 ∧ Reach P n evo N b.2 s' :=
  Iff.rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_det {s s' : MState} (h : branches P n evo s = [(1, s')]) (N : ℕ) (x : MState) :
    Reach P n evo (N + 1) s x ↔ Reach P n evo N s' x := by
  rw [reach_succ, h]; simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_halted {s : MState} (h : Halted s) : branches P n evo s = [(1, s)] := by
  unfold branches Halted at *
  simp [h]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_halted {s : MState} (h : Halted s) (N : ℕ) (x : MState) :
    Reach P n evo N s x ↔ x = s := by
  induction N with
  | zero => exact Iff.rfl
  | succ N ih => rw [reach_det (branches_halted h), ih]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_det_run (f : MState → MState) (m : ℕ) (s : MState)
    (h : ∀ i < m, branches P n evo (f^[i] s) = [(1, f^[i+1] s)]) (N : ℕ) (x : MState) :
    Reach P n evo (N + m) s x ↔ Reach P n evo N (f^[m] s) x := by
  induction m generalizing N with
  | zero => rfl
  | succ m ih =>
    rw [show N + (m + 1) = (N + 1) + m by ring, ih (fun i hi => h i (by omega)) (N + 1)]
    exact reach_det (h m (by omega)) N x
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_det (P : Program) (s : MState) (ins : Instr) (hpc : P[s.core.pc]? = some ins)
    (hdet : IsDet ins) (hout : s.output = none) :
    branches P n evo s = [(1, dstep P s)] := by
  unfold branches dstep
  simp only [hout, Option.isSome_none, Bool.false_eq_true, if_false]
  rw [hpc]
  cases ins <;> simp_all [IsDet]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.single {s : MState} {ins : Instr} (hpc : P[s.core.pc]? = some ins) (hdet : IsDet ins)
    (hout : s.output = none) : DetRun P 1 s (dstep P s) :=
  ⟨fun i hi => by
    have : i = 0 := by omega
    subst this; exact ⟨hout, ins, hpc, hdet⟩, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.reach {m : ℕ} {s s' : MState} (h : DetRun P m s s') (N : ℕ) (x : MState) :
    Reach P n evo (N + m) s x ↔ Reach P n evo N s' x := by
  rw [← h.2]
  apply reach_det_run (dstep P) m s
  intro i hi
  obtain ⟨hout, ins, hpc, hdet⟩ := h.1 i hi
  rw [Function.iterate_succ_apply']
  exact branches_det P _ ins hpc hdet hout
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma core_fetch {s : MState} {ins : RAMInstr} (h : P[s.core.pc]? = some (.core ins)) :
    (coreProgram P)[s.core.pc]? = some ins := by
  unfold coreProgram; rw [List.getElem?_map, h]; rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma dstep_core {s : MState} {ins : RAMInstr} (h : P[s.core.pc]? = some (.core ins)) :
    dstep P s = ⟨RAMStep (coreProgram P) s.core, s.intMem, s.output, s.durations, s.work + 1⟩ := by
  unfold dstep; rw [h]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma ds_pjle_t {s : MState} {q q' t : ℕ} (h : P[s.core.pc]? = some (.core (.pjle q q' t)))
    (hc : s.core.ptrs q ≤ s.core.ptrs q') :
    dstep P s = ⟨⟨t, s.core.regs, s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := by
  rw [dstep_core h]; unfold RAMStep; simp [core_fetch h, hc]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma ds_pjle_f {s : MState} {q q' t : ℕ} (h : P[s.core.pc]? = some (.core (.pjle q q' t)))
    (hc : ¬ s.core.ptrs q ≤ s.core.ptrs q') :
    dstep P s = ⟨⟨s.core.pc + 1, s.core.regs, s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := by
  rw [dstep_core h]; unfold RAMStep; simp [core_fetch h, hc]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_halt {s : MState} {a : ℕ} (h : P[s.core.pc]? = some (.halt a)) (hout : s.output = none) :
    branches P n evo s = [(1, haltSt s a)] := by
  unfold branches; simp only [hout, Option.isSome_none, Bool.false_eq_true, if_false]; rw [h]
  simp only [haltSt]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Plain.isDet {i : Instr} (h : Plain i) : IsDet i := by
  rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _ <;> simp_all [Plain, IsDet]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma dstep_plain {P : Program} {s : MState} {i : Instr} (hf : P[s.core.pc]? = some i)
    (hp : Plain i) : dstep P s = setpc (ains i s) (s.core.pc + 1) := by
  unfold dstep; rw [hf]
  rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
  · rcases ins <;> simp_all [Plain, ains, setpc, RAMStep, core_fetch hf]
  all_goals simp_all [Plain, ains, setpc]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma ains_setpc (i : Instr) (s : MState) (a : ℕ) : ains i (setpc s a) = setpc (ains i s) a := by
  rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
  · rcases ins <;> rfl
  all_goals rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma setpc_setpc (s : MState) (a b : ℕ) : setpc (setpc s a) b = setpc s b := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt.comp_length (st : Stmt) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]
  | loop x y b ih => simp [Stmt.comp, Stmt.len, ih]
  | ite x y a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Placed.left {base : ℕ} {l1 l2 : List Instr} (h : Placed P base (l1 ++ l2)) : Placed P base l1 := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Placed.right {base : ℕ} {l1 l2 : List Instr} (h : Placed P base (l1 ++ l2)) :
    Placed P (base + l1.length) l2 := by
  intro i hi
  rw [add_assoc, h (l1.length + i) (by simp; omega), List.getElem?_append_right (by omega)]
  simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Placed.head {base : ℕ} {i : Instr} {l : List Instr} (h : Placed P base (i :: l)) :
    P[base]? = some i := by
  have := h 0 (by simp); simpa using this
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma getElem?_cons_append_last {α : Type*} (a j : α) (l : List α) :
    (a :: (l ++ [j]))[1 + l.length]? = some j := by
  rw [add_comm, List.getElem?_cons_succ, List.getElem?_append_right le_rfl]; simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma getElem?_cons_append_mid {α : Type*} (a j : α) (l r : List α) :
    (a :: (l ++ j :: r))[1 + l.length]? = some j := by
  rw [add_comm, List.getElem?_cons_succ, List.getElem?_append_right le_rfl]; simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma pjle_t' {s : MState} {a x y t : ℕ} (hf : P[(setpc s a).core.pc]? = some (.core (.pjle x y t)))
    (hc : s.core.ptrs x ≤ s.core.ptrs y) : dstep P (setpc s a) = setpc (tick s) t := by
  rw [ds_pjle_t hf hc]; rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma pjle_f' {s : MState} {a x y t : ℕ} (hf : P[(setpc s a).core.pc]? = some (.core (.pjle x y t)))
    (hc : ¬ s.core.ptrs x ≤ s.core.ptrs y) : dstep P (setpc s a) = setpc (tick s) (a + 1) := by
  rw [ds_pjle_f hf hc]; rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
theorem Exec.detRun {st : Stmt} {s s' : MState} {m : ℕ} (h : Exec st s s' m) :
    ∀ base, Placed P base (st.comp base) → st.WF → s.output = none →
      DetRun P m (setpc s base) (setpc s' (base + st.len)) := by
  induction h with
  | ins i s hp =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some i := hP.head
    have := DetRun.single hf (Plain.isDet hwf) hout
    rw [dstep_plain hf hwf, ains_setpc, setpc_setpc] at this
    simpa [Stmt.len] using this
  | @seq a b s s1 s2 m1 m2 h1 h2 ih1 ih2 =>
    intro base hP hwf hout
    have hP1 := hP.left
    have hP2 := hP.right
    rw [Stmt.comp_length] at hP2
    have r1 := ih1 base hP1 hwf.1 hout
    have r2 := ih2 (base + a.len) hP2 hwf.2 (by rw [h1.output]; exact hout)
    have := r1.trans r2
    simpa [Stmt.len, add_assoc] using this
  | @loopDone x y b s hc =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have := DetRun.single hf trivial hout
    rw [pjle_t' hf hc] at this
    simpa [Stmt.len, add_assoc] using this
  | @loopStep x y b s s1 s2 m1 m2 hc h1 h2 ih1 ih2 =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_f' hf hc] at r0
    have hPb : Placed P (base + 1) (b.comp (base + 1)) := by
      have := (hP.left (l2 := [.core (.pjle 0 0 base)])).right (l1 := [_])
      simpa using this
    have r1 := ih1 (base + 1) hPb hwf (by simpa [tick] using hout)
    have hfj : P[(setpc s1 (base + 1 + b.len)).core.pc]? = some (.core (.pjle 0 0 base)) := by
      have := hP (1 + b.len) (by rw [Stmt.comp_length]; simp [Stmt.len]; omega)
      simp only [setpc_pc]; rw [← add_assoc] at this; rw [this]
      simp only [Stmt.comp, List.singleton_append, List.cons_append]
      rw [← Stmt.comp_length b (base + 1)]
      exact getElem?_cons_append_last _ _ _
    have hout1 : s1.output = none := by rw [h1.output]; simpa [tick] using hout
    have r2 := DetRun.single hfj trivial hout1
    rw [pjle_t' hfj le_rfl] at r2
    have r3 := ih2 base hP hwf (by simpa [tick] using hout1)
    have := ((r0.trans r1).trans (by simpa [setpc, tick] using r2)).trans r3
    simpa [add_comm, add_assoc, add_left_comm] using this
  | @iteT x y a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_t' hf hc] at r0
    have hPa : Placed P (base + b.len + 2) (a.comp (base + b.len + 2)) := by
      have := hP.right (l1 := [.core (.pjle x y (base + b.len + 2))] ++ b.comp (base + 1) ++
        [.core (.pjle 0 0 (base + a.len + b.len + 2))])
      have e : base + ([Instr.core (RAMInstr.pjle x y (base + b.len + 2))] ++ b.comp (base + 1) ++
          [Instr.core (RAMInstr.pjle 0 0 (base + a.len + b.len + 2))]).length = base + b.len + 2 := by
        simp [Stmt.comp_length]; ring
      rw [e] at this
      exact this
    have r1 := ih (base + b.len + 2) hPa hwf.1 (by simpa [tick] using hout)
    have := r0.trans r1
    simpa [Stmt.len, add_comm, add_assoc, add_left_comm] using this
  | @iteF x y a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_f' hf hc] at r0
    have hPb : Placed P (base + 1) (b.comp (base + 1)) := by
      have := ((hP.left (l2 := a.comp (base + b.len + 2))).left
        (l2 := [.core (.pjle 0 0 (base + a.len + b.len + 2))])).right (l1 := [_])
      simpa using this
    have r1 := ih (base + 1) hPb hwf.2 (by simpa [tick] using hout)
    have hfj : P[(setpc s1 (base + 1 + b.len)).core.pc]? =
        some (.core (.pjle 0 0 (base + a.len + b.len + 2))) := by
      have := hP (1 + b.len) (by rw [Stmt.comp_length]; simp [Stmt.len]; omega)
      simp only [setpc_pc]; rw [← add_assoc] at this; rw [this]
      simp only [Stmt.comp, List.singleton_append, List.cons_append, List.append_assoc,
        List.nil_append]
      rw [← Stmt.comp_length b (base + 1)]
      exact getElem?_cons_append_mid _ _ _ _
    have hout1 : s1.output = none := by rw [h1.output]; simpa [tick] using hout
    have r2 := DetRun.single hfj trivial hout1
    rw [pjle_t' hfj le_rfl] at r2
    have := (r0.trans r1).trans r2
    simpa [Stmt.len, setpc, tick, add_comm, add_assoc, add_left_comm] using this
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma S0_len (k : ℕ) : (S0 k).len = 71 := by
  simp [S0, seqs, tableEntries, Stmt.len, iload, pset, padd, istore, rconst, preal, rdiv]
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma S2_len (k : ℕ) : (S2 k).len = 95 := by
  simp [S2, body2, copyBody, validBody, within, beyond, inval, odoBody, seqs, Stmt.len, iload, pset,
    padd, istore, pinc, pdec, pcopy, skip]
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma S3_len (k : ℕ) : (S3 k).len = 106 := by
  simp [S3, body3, core3, sampBody, siteBody, caseE, seqs, Stmt.len, iload, pset, padd, psub, istore, pinc,
    rconst, rmul, radd, rsub, rstore, skip]
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt.exec_fin (st : Stmt) (h : st.NoLoop) (s : MState) : Exec st s (st.fin s) (st.steps s) := by
  induction st generalizing s with
  | ins i => exact Exec.ins i s h
  | seq a b iha ihb => exact Exec.seq (iha h.1 s) (ihb h.2 _)
  | loop x y b ih => exact absurd h id
  | ite x y a b iha ihb =>
    unfold Stmt.fin Stmt.steps
    split_ifs with hc
    · exact Exec.iteT hc (iha h.1 _)
    · exact Exec.iteF hc (ihb h.2 _)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma r_jt {t : MState} {a x y tg : ℕ} (hf : P[a]? = some (.core (.pjle x y tg)))
    (hc : t.core.ptrs x ≤ t.core.ptrs y) (hout : t.output = none) (N : ℕ) (z : MState) :
    Reach P n evo (N + 1) (setpc t a) z ↔ Reach P n evo N (setpc (tick t) tg) z := by
  have h := branches_det (n := n) (evo := evo) P (setpc t a) _ hf trivial hout
  rw [reach_det h, pjle_t' hf hc]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_add (b : ℕ) : ∀ (a : ℕ) (s x : MState),
    Reach P n evo (a + b) s x ↔ ∃ y, Reach P n evo a s y ∧ Reach P n evo b y x := by
  intro a
  induction a with
  | zero => intro s x; simp only [zero_add, Reach]; exact ⟨fun h => ⟨s, rfl, h⟩, fun ⟨y, hy, h⟩ => hy ▸ h⟩
  | succ a ih =>
    intro s x
    rw [show a + 1 + b = (a + b) + 1 by ring, reach_succ]
    constructor
    · rintro ⟨br, hbr, h0, hr⟩
      obtain ⟨y, h1, h2⟩ := (ih br.2 x).mp hr
      exact ⟨y, by rw [reach_succ]; exact ⟨br, hbr, h0, h1⟩, h2⟩
    · rintro ⟨y, h1, h2⟩
      rw [reach_succ] at h1
      obtain ⟨br, hbr, h0, hr⟩ := h1
      exact ⟨br, hbr, h0, (ih br.2 x).mpr ⟨y, hr, h2⟩⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Stmt2.comp_length (st : Stmt2) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]
  | loop x y b ih => simp [Stmt2.comp, Stmt2.len, ih]
  | ite x y a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
  | iteR r a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma jle_t' {s : MState} {a r t : ℕ} (hf : P[(setpc s a).core.pc]? = some (.core (.jle r t)))
    (hc : s.core.regs r ≤ 0) : dstep P (setpc s a) = setpc (tick s) t := by
  have hc' := core_fetch hf
  simp only [setpc_pc] at hc'
  rw [dstep_core hf]; unfold RAMStep; simp [hc', hc, setpc, tick]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma jle_f' {s : MState} {a r t : ℕ} (hf : P[(setpc s a).core.pc]? = some (.core (.jle r t)))
    (hc : ¬ s.core.regs r ≤ 0) : dstep P (setpc s a) = setpc (tick s) (a + 1) := by
  have hc' := core_fetch hf
  simp only [setpc_pc] at hc'
  rw [dstep_core hf]; unfold RAMStep; simp [hc', hc, setpc, tick]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
theorem Exec2.detRun {st : Stmt2} {s s' : MState} {m : ℕ} (h : Exec2 st s s' m) :
    ∀ base, Placed P base (st.comp base) → st.WF → s.output = none →
      DetRun P m (setpc s base) (setpc s' (base + st.len)) := by
  induction h with
  | ins i s hp =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some i := hP.head
    have := DetRun.single hf (Plain.isDet hwf) hout
    rw [dstep_plain hf hwf, ains_setpc, setpc_setpc] at this
    simpa [Stmt2.len] using this
  | @seq a b s s1 s2 m1 m2 h1 h2 ih1 ih2 =>
    intro base hP hwf hout
    have hP1 := hP.left
    have hP2 := hP.right
    rw [Stmt2.comp_length] at hP2
    have r1 := ih1 base hP1 hwf.1 hout
    have r2 := ih2 (base + a.len) hP2 hwf.2 (by rw [h1.output]; exact hout)
    have := r1.trans r2
    simpa [Stmt2.len, add_assoc] using this
  | @loopDone x y b s hc =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have := DetRun.single hf trivial hout
    rw [pjle_t' hf hc] at this
    simpa [Stmt2.len, add_assoc] using this
  | @loopStep x y b s s1 s2 m1 m2 hc h1 h2 ih1 ih2 =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_f' hf hc] at r0
    have hPb : Placed P (base + 1) (b.comp (base + 1)) := by
      have := (hP.left (l2 := [.core (.pjle 0 0 base)])).right (l1 := [_])
      simpa using this
    have r1 := ih1 (base + 1) hPb hwf (by simpa [tick] using hout)
    have hfj : P[(setpc s1 (base + 1 + b.len)).core.pc]? = some (.core (.pjle 0 0 base)) := by
      have := hP (1 + b.len) (by rw [Stmt2.comp_length]; simp [Stmt2.len]; omega)
      simp only [setpc_pc]; rw [← add_assoc] at this; rw [this]
      simp only [Stmt2.comp, List.singleton_append, List.cons_append]
      rw [← Stmt2.comp_length b (base + 1)]
      exact getElem?_cons_append_last _ _ _
    have hout1 : s1.output = none := by rw [h1.output]; simpa [tick] using hout
    have r2 := DetRun.single hfj trivial hout1
    rw [pjle_t' hfj le_rfl] at r2
    have r3 := ih2 base hP hwf (by simpa [tick] using hout1)
    have := ((r0.trans r1).trans (by simpa [setpc, tick] using r2)).trans r3
    simpa [add_comm, add_assoc, add_left_comm] using this
  | @iteT x y a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_t' hf hc] at r0
    have hPa : Placed P (base + b.len + 2) (a.comp (base + b.len + 2)) := by
      have := hP.right (l1 := [.core (.pjle x y (base + b.len + 2))] ++ b.comp (base + 1) ++
        [.core (.pjle 0 0 (base + a.len + b.len + 2))])
      have e : base + ([Instr.core (RAMInstr.pjle x y (base + b.len + 2))] ++ b.comp (base + 1) ++
          [Instr.core (RAMInstr.pjle 0 0 (base + a.len + b.len + 2))]).length = base + b.len + 2 := by
        simp [Stmt2.comp_length]; ring
      rw [e] at this
      exact this
    have r1 := ih (base + b.len + 2) hPa hwf.1 (by simpa [tick] using hout)
    have := r0.trans r1
    simpa [Stmt2.len, add_comm, add_assoc, add_left_comm] using this
  | @iteF x y a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_f' hf hc] at r0
    have hPb : Placed P (base + 1) (b.comp (base + 1)) := by
      have := ((hP.left (l2 := a.comp (base + b.len + 2))).left
        (l2 := [.core (.pjle 0 0 (base + a.len + b.len + 2))])).right (l1 := [_])
      simpa using this
    have r1 := ih (base + 1) hPb hwf.2 (by simpa [tick] using hout)
    have hfj : P[(setpc s1 (base + 1 + b.len)).core.pc]? =
        some (.core (.pjle 0 0 (base + a.len + b.len + 2))) := by
      have := hP (1 + b.len) (by rw [Stmt2.comp_length]; simp [Stmt2.len]; omega)
      simp only [setpc_pc]; rw [← add_assoc] at this; rw [this]
      simp only [Stmt2.comp, List.singleton_append, List.cons_append, List.append_assoc,
        List.nil_append]
      rw [← Stmt2.comp_length b (base + 1)]
      exact getElem?_cons_append_mid _ _ _ _
    have hout1 : s1.output = none := by rw [h1.output]; simpa [tick] using hout
    have r2 := DetRun.single hfj trivial hout1
    rw [pjle_t' hfj le_rfl] at r2
    have := (r0.trans r1).trans r2
    simpa [Stmt2.len, setpc, tick, add_comm, add_assoc, add_left_comm] using this

  | @iteRT r a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.jle r (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [jle_t' hf hc] at r0
    have hPa : Placed P (base + b.len + 2) (a.comp (base + b.len + 2)) := by
      have := hP.right (l1 := [.core (.jle r (base + b.len + 2))] ++ b.comp (base + 1) ++
        [.core (.pjle 0 0 (base + a.len + b.len + 2))])
      have e : base + ([Instr.core (RAMInstr.jle r (base + b.len + 2))] ++ b.comp (base + 1) ++
          [Instr.core (RAMInstr.pjle 0 0 (base + a.len + b.len + 2))]).length = base + b.len + 2 := by
        simp [Stmt2.comp_length]; ring
      rw [e] at this
      exact this
    have r1 := ih (base + b.len + 2) hPa hwf.1 (by simpa [tick] using hout)
    have := r0.trans r1
    simpa [Stmt2.len, add_comm, add_assoc, add_left_comm] using this
  | @iteRF r a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.jle r (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [jle_f' hf hc] at r0
    have hPb : Placed P (base + 1) (b.comp (base + 1)) := by
      have := ((hP.left (l2 := a.comp (base + b.len + 2))).left
        (l2 := [.core (.pjle 0 0 (base + a.len + b.len + 2))])).right (l1 := [_])
      simpa using this
    have r1 := ih (base + 1) hPb hwf.2 (by simpa [tick] using hout)
    have hfj : P[(setpc s1 (base + 1 + b.len)).core.pc]? =
        some (.core (.pjle 0 0 (base + a.len + b.len + 2))) := by
      have := hP (1 + b.len) (by rw [Stmt2.comp_length]; simp [Stmt2.len]; omega)
      simp only [setpc_pc]; rw [← add_assoc] at this; rw [this]
      simp only [Stmt2.comp, List.singleton_append, List.cons_append, List.append_assoc,
        List.nil_append]
      rw [← Stmt2.comp_length b (base + 1)]
      exact getElem?_cons_append_mid _ _ _ _
    have hout1 : s1.output = none := by rw [h1.output]; simpa [tick] using hout
    have r2 := DetRun.single hfj trivial hout1
    rw [pjle_t' hfj le_rfl] at r2
    have := (r0.trans r1).trans r2
    simpa [Stmt2.len, setpc, tick, add_comm, add_assoc, add_left_comm] using this
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt2.exec_fin (st : Stmt2) (h : st.NoLoop) (s : MState) : Exec2 st s (st.fin s) (st.steps s) := by
  induction st generalizing s with
  | ins i => exact Exec2.ins i s h
  | seq a b iha ihb => exact Exec2.seq (iha h.1 s) (ihb h.2 _)
  | loop x y b ih => exact absurd h id
  | ite x y a b iha ihb =>
    unfold Stmt2.fin Stmt2.steps
    split_ifs with hc
    · exact Exec2.iteT hc (iha h.1 _)
    · exact Exec2.iteF hc (ihb h.2 _)
  | iteR r a b iha ihb =>
    unfold Stmt2.fin Stmt2.steps
    split_ifs with hc
    · exact Exec2.iteRT hc (iha h.1 _)
    · exact Exec2.iteRF hc (ihb h.2 _)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma loop_rule2 {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      ∃ s1 m, Exec2 b (tick s) s1 m ∧ m ≤ cost ∧ Inv (j + 1) (tick s1))
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) :
    ∀ s, Inv 0 s → ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ T * (cost + 2) + 1 := by
  suffices H : ∀ r j, j + r = T → ∀ s, Inv j s →
      ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ r * (cost + 2) + 1 by
    intro s hs; exact H T 0 (by ring) s hs
  intro r
  induction r with
  | zero =>
    intro j hj s hs
    simp only [add_zero] at hj; subst hj
    exact ⟨s, 1, hs, Exec2.loopDone (hend s hs), by simp⟩
  | succ r ih =>
    intro j hj s hs
    obtain ⟨hc, s1, m, hb, hm, hinv⟩ := hstep j (by omega) s hs
    obtain ⟨sT, m', hT, he, hm'⟩ := ih (j + 1) (by omega) (tick s1) hinv
    refine ⟨sT, m + m' + 2, hT, Exec2.loopStep hc hb he, ?_⟩
    nlinarith
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.fin {st : Stmt2} (h : st.NoLoop) (s : MState) :
    Runs st s (fun s' => s' = st.fin s) (st.steps s) :=
  ⟨st.fin s, st.steps s, st.exec_fin h s, le_rfl, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma Runs.loop {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      Runs b (tick s) (fun s1 => Inv (j + 1) (tick s1)) cost)
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) (s : MState) (h0 : Inv 0 s) :
    Runs (.loop x y b) s (fun s' => ∃ sT, Inv T sT ∧ s' = tick sT) (T * (cost + 2) + 1) := by
  obtain ⟨sT, m, hT, he, hm⟩ := loop_rule2 Inv T cost (fun j hj s hs => by
    obtain ⟨hc, s1, m, he, hm, hi⟩ := hstep j hj s hs
    exact ⟨hc, s1, m, he, hm, hi⟩) hend s h0
  exact ⟨tick sT, m, he, hm, sT, hT, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_ptrs (s : MState) : (tick s).core.ptrs = s.core.ptrs := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_mem (s : MState) : (tick s).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma prog_length (k : ℕ) : (A1.prog k).length = 298 := by
  simp [A1.prog, Stmt.comp_length, A1.S0_len, A1.S2_len, A1.S3_len, A1.S1, A1.a1, A1.a2, A1.a3]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma len_A (k : ℕ) (ins : Instr) : (((A1.prog k).take 297).set 0 ins).length = 297 := by
  rw [List.length_set, List.length_take, prog_length]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma roundCode_length (k : ℕ) : (roundCode k).length = (RPre k).len + 6 + RPostX.len + 1 := by
  simp [roundCode, Stmt2.comp_length, coinCode]; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma placed_mid {P : Program} (A code B : List Instr) (hP : P = A ++ code ++ B) (base : ℕ) (hb : base = A.length) :
    Placed P base code := by
  intro i hi; subst hP hb
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma prog55_eq (k : ℕ) : prog55 k = (((A1.prog k).take 297).set 0 (.core (.pjle 0 0 (aPRE k)))) ++
    (COPY.comp 297 ++ [.halt 12] ++ roundCode k ++ (PRE k).comp (aPRE k) ++ [.core (.pjle 0 0 71)]) := by
  simp [prog55]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma prog55_agrees (k : ℕ) : A1.Agrees (prog55 k) k := by
  intro i h1 h2
  rw [prog55_eq, List.getElem?_append_left (by rw [len_A]; exact h2), List.getElem?_set_ne (by omega),
    List.getElem?_take_of_lt h2]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma placed_COPY (k : ℕ) : Placed (prog55 k) 297 (COPY.comp 297) :=
  placed_mid (((A1.prog k).take 297).set 0 (.core (.pjle 0 0 (aPRE k)))) _ ([.halt 12] ++ roundCode k ++ (PRE k).comp (aPRE k) ++ [.core (.pjle 0 0 71)])
    (by simp [prog55]) 297 (by rw [len_A])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma placed_PRE (k : ℕ) : Placed (prog55 k) (aPRE k) ((PRE k).comp (aPRE k)) :=
  placed_mid (((A1.prog k).take 297).set 0 (.core (.pjle 0 0 (aPRE k))) ++ COPY.comp 297 ++ [.halt 12] ++
    roundCode k) ((PRE k).comp (aPRE k)) [.core (.pjle 0 0 71)] (by simp [prog55]) (aPRE k)
    (by simp only [List.length_append, len_A, Stmt2.comp_length, roundCode_length, aPRE, aJ, aPost, aCoin, aR, aH,
      List.length_singleton]; omega)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma prog55_jmp71 (k : ℕ) : (prog55 k)[aPRE k + (PRE k).len]? = some (.core (.pjle 0 0 71)) := by
  have := placed_mid (P := prog55 k) (((A1.prog k).take 297).set 0 (.core (.pjle 0 0 (aPRE k))) ++ COPY.comp 297 ++
    [.halt 12] ++ roundCode k ++ (PRE k).comp (aPRE k)) [.core (.pjle 0 0 71)] [] (by simp [prog55])
    (aPRE k + (PRE k).len)
    (by simp only [List.length_append, len_A, Stmt2.comp_length, roundCode_length, aPRE, aJ, aPost, aCoin, aR, aH,
      List.length_singleton]; omega)
  have h0 := this 0 (by simp)
  simpa using h0
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma getElem?_set_ne' {α : Type} (l : List α) (z i : ℕ) (a : α) (h : i ≠ z) : (l.set z a)[i]? = l[i]? := by
  rw [List.getElem?_set]; simp [Ne.symm h]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma coreProgram_set (Q : Program) (z : ℕ) (a : Instr) (i : ℕ) (h : i ≠ z) :
    (coreProgram (Q.set z a))[i]? = (coreProgram Q)[i]? := by
  unfold coreProgram
  rw [List.getElem?_map, List.getElem?_map, getElem?_set_ne' _ _ _ _ h]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma ramStep_eq (R R' : RAMProgram) (c : RAMConfig) (h : R[c.pc]? = R'[c.pc]?) : RAMStep R c = RAMStep R' c := by
  unfold RAMStep; rw [h]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_set_ne (Q : Program) (z : ℕ) (a : Instr) (s : MState) (h : s.core.pc ≠ z) :
    branches (Q.set z a) n evo s = branches Q n evo s := by
  have h1 := getElem?_set_ne' Q z s.core.pc a h
  have h2 := ramStep_eq (coreProgram (Q.set z a)) (coreProgram Q) s.core (coreProgram_set Q z a _ h)
  unfold branches
  simp only [h1, h2]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}

lemma branches_halted_succ (P : Program) (s : MState) (hout : s.output = none) :
    ∀ b ∈ branches P n evo s, Halted b.2 → b.2.core.pc = s.core.pc + 1 := by
  intro b hb hH
  unfold branches at hb
  simp only [hout, Option.isSome_none, Bool.false_eq_true, if_false] at hb
  unfold Halted at hH
  revert hb
  rcases hP : P[s.core.pc]? with _ | ins
  · simp; intro hb; rw [hb] at hH; simp [hout] at hH
  · rcases ins with c | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [hP]
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rcases hb with hb | hb <;> (rw [hb] at hH; simp [hout] at hH)
    · split_ifs
      · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
      · intro hb; simp only [List.mem_map] at hb
        obtain ⟨w, _, rfl⟩ := hb
        simp [hout] at hH
    · intro hb; simp at hb; rw [hb]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma setpc_self (s : MState) : setpc s s.core.pc = s := by
  cases s; rename_i c i o d w; cases c; rfl
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma resume_halt (s : MState) (a tg : ℕ) (hout : s.output = none) :
    resume tg (haltSt s a) = setpc (tick s) tg := by
  cases s; rename_i c i o d w; cases c; simp_all [resume, haltSt, setpc, tick]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
theorem sim_reach (Q : Program) (z a tg : ℕ) (hz : Q[z]? = some (.core (.pjle 0 0 tg))) :
    ∀ N (s s' : MState), s.output = none → Reach Q n evo N s s' →
      (Reach (Q.set z (.halt a)) n evo N s s' ∧ (Halted s' → s'.core.pc ≠ z + 1)) ∨
      ∃ i < N, ∃ u, Reach (Q.set z (.halt a)) n evo i s u ∧ u.output = none ∧ u.core.pc = z ∧
        Reach Q n evo (N - (i + 1)) (setpc (tick u) tg) s' := by
  intro N
  induction N with
  | zero =>
    intro s s' hs hr
    have : s' = s := hr
    subst this
    left; refine ⟨rfl, fun h => ?_⟩
    unfold Halted at h; rw [hs] at h; cases h
  | succ N ih =>
    intro s s' hs hr
    by_cases hpc : s.core.pc = z
    · right
      refine ⟨0, by omega, s, rfl, hs, hpc, ?_⟩
      rw [← setpc_self s, hpc] at hr
      rw [r_jt hz le_rfl hs] at hr
      rw [show N + 1 - (0 + 1) = N by omega]
      convert hr using 2
    · rw [reach_succ] at hr
      obtain ⟨b, hb, hb0, hr⟩ := hr
      have hbP : b ∈ branches (Q.set z (.halt a)) n evo s := by rw [branches_set_ne Q z _ s hpc]; exact hb
      by_cases hb2 : b.2.output = none
      · rcases ih b.2 s' hb2 hr with ⟨h1, h2⟩ | ⟨i, hi, u, h1, h2, h3, h4⟩
        · left; exact ⟨⟨b, hbP, hb0, h1⟩, h2⟩
        · right
          refine ⟨i + 1, by omega, u, ⟨b, hbP, hb0, h1⟩, h2, h3, ?_⟩
          rw [show N + 1 - (i + 1 + 1) = N - (i + 1) by omega]; exact h4
      · have hH : Halted b.2 := by unfold Halted; cases h : b.2.output <;> simp_all
        have hpc2 := branches_halted_succ Q s hs b hb hH
        rw [reach_halted hH] at hr
        subst hr
        left
        refine ⟨⟨b, hbP, hb0, (reach_halted hH N _).2 rfl⟩, fun _ => by omega⟩
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma len55 (k : ℕ) : (prog55 k).length = aPRE k + (PRE k).len + 1 := by
  simp only [prog55, List.length_append, len_A, Stmt2.comp_length, roundCode_length, List.length_singleton,
    aPRE, aJ, aPost, aCoin, aR, aH]; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma aH_lt_aJ (k : ℕ) : aH < aJ k := by unfold aJ aPost aCoin aR; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma aJ_lt_aT (k : ℕ) : aJ k < aT13 k := by rw [aT13, len55]; unfold aPRE; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma aH_gt (k : ℕ) : 297 < aH := by
  unfold aH; have : 0 < COPY.len := by simp [COPY, sq, Stmt2.len]
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma placed_transfer {P P' : Program} {base : ℕ} {code : List Instr} (h : Placed P' base code)
    (he : ∀ i < code.length, P[base + i]? = P'[base + i]?) : Placed P base code := by
  intro i hi; rw [he i hi]; exact h i hi
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l1 (k : ℕ) : (s1 k).length = PRE13a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma pj_det {P : Program} {t : MState} {a x y tg : ℕ} (hf : P[a]? = some (.core (.pjle x y tg)))
    (hc : t.core.ptrs x ≤ t.core.ptrs y) (hout : t.output = none) :
    DetRun P 1 (setpc t a) (setpc (tick t) tg) := by
  have hf' : P[(setpc t a).core.pc]? = some (.core (.pjle x y tg)) := by simpa using hf
  have h := DetRun.single hf' trivial (by simpa using hout)
  rwa [pjle_t' hf' hc] at h
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma jle_det_f {P : Program} {t : MState} {a r tg : ℕ} (hf : P[a]? = some (.core (.jle r tg)))
    (hc : ¬ t.core.regs r ≤ 0) (hout : t.output = none) :
    DetRun P 1 (setpc t a) (setpc (tick t) (a + 1)) := by
  have hf' : P[(setpc t a).core.pc]? = some (.core (.jle r tg)) := by simpa using hf
  have h := DetRun.single hf' trivial (by simpa using hout)
  rwa [jle_f' hf' hc] at h
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
variable {n k : ℕ}
lemma halted_of_out {s : MState} {p : ℤ} (h : s.output = some p) : Halted s := by
  unfold Halted; rw [h]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
variable {n k : ℕ}

theorem reach_split (Q : Program) (z tg : ℕ) (hz : Q[z]? = some (.core (.pjle 0 0 tg)))
    (evo : ℝ → Super (Qubits n) (Qubits n)) (W : ℕ) (V : MState) (hV : V.output = none)
    (Good : MState → Prop) (hG : ∀ y, Reach (Q.set z (.halt 12)) n evo W V y → Good y)
    (hGh : ∀ y, Good y → Halted y ∧ y.core.pc = z + 1) (N : ℕ) (hW : W ≤ N) (s : MState)
    (hs : Reach Q n evo N V s) :
    ∃ y, Good y ∧ ∃ i ≤ W, Reach Q n evo (N - i) (resume tg y) s := by
  have hzl : z < Q.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hz; cases hz
  have hPz : (Q.set z (.halt 12))[z]? = some (.halt 12) := by rw [List.getElem?_set_self hzl]
  rcases sim_reach Q z 12 tg hz N V s hV hs with ⟨h1, h2⟩ | ⟨i, hi, u, hu, huo, hupc, hrest⟩
  · exfalso
    obtain ⟨y, hy1, hy2⟩ := (reach_add (N - W) W V s).1 (by rw [show W + (N - W) = N by omega]; exact h1)
    have hy := hGh y (hG y hy1)
    rw [(reach_halted hy.1 _ _).1 hy2] at h1 h2
    exact h2 hy.1 hy.2
  · -- the halt step
    have hb := branches_halt (P := Q.set z (.halt 12)) (n := n) (evo := evo) (s := u) (a := 12)
      (by rw [hupc]; exact hPz) huo
    have hy1 : Reach (Q.set z (.halt 12)) n evo (i + 1) V (haltSt u 12) :=
      (reach_add 1 i V _).2 ⟨u, hu, by rw [reach_succ, hb]; exact ⟨_, List.mem_singleton_self _, one_ne_zero, rfl⟩⟩
    have hHalt : Halted (haltSt u 12) := by unfold Halted haltSt; rfl
    have hiW : i + 1 ≤ W := by
      by_contra hc
      obtain ⟨y, hy1', hy2'⟩ := (reach_add (i - W) W V u).1 (by rw [show W + (i - W) = i by omega]; exact hu)
      have hy := hGh y (hG y hy1')
      rw [(reach_halted hy.1 _ _).1 hy2'] at huo
      unfold Halted at hy; rw [huo] at hy; exact absurd hy.1 (by simp)
    have hyW : Reach (Q.set z (.halt 12)) n evo W V (haltSt u 12) := by
      rw [show W = (i + 1) + (W - (i + 1)) by omega]
      exact (reach_add (W - (i + 1)) (i + 1) V _).2 ⟨_, hy1, (reach_halted hHalt _ _).2 rfl⟩
    refine ⟨haltSt u 12, hG _ hyW, i + 1, hiW, ?_⟩
    rw [resume_halt u 12 tg huo]
    rw [show N - (i + 1) = N - (i + 1) from rfl]
    exact hrest
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma prog18_eq (k : ℕ) : prog18 k = M18 k ++ tail18 k := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma M18_len (k : ℕ) : (M18 k).length = aT18 k := by
  unfold M18; rw [List.length_set, List.length_set]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma aJ_lt_aT18 (k : ℕ) : aJ k < aT18 k := aJ_lt_aT k
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma get18 (k i : ℕ) (hi : i < aT18 k) (h0 : i ≠ 0) (hH : i ≠ aH) :
    (prog18 k)[i]? = (prog55 k)[i]? := by
  rw [prog18_eq, List.getElem?_append_left (by rw [M18_len]; exact hi)]
  unfold M18
  rw [List.getElem?_set_ne (Ne.symm hH), List.getElem?_set_ne (Ne.symm h0)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma getA18 (k i : ℕ) (hi : i < aT18 k) (h0 : i ≠ 0) (hH : i ≠ aH) :
    (paux18 k)[i]? = (prog55 k)[i]? := by
  unfold paux18; rw [List.getElem?_set_ne (Ne.symm hH), get18 k i hi h0 hH]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma prog18_len (k : ℕ) : aT18 k ≤ (prog18 k).length := by
  rw [prog18_eq, List.length_append, M18_len]; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma prog18_get_mod (k : ℕ) :
    (prog18 k)[0]? = some (.core (.pjle 0 0 (aT18 k))) ∧
    (prog18 k)[aH]? = some (.core (.pjle 0 0 (aI18 k))) := by
  have hl : (prog55 k).length = aT18 k := rfl
  have h2 := aJ_lt_aT18 k
  have h3 := aH_lt_aJ k
  have h4 := aH_gt k
  refine ⟨?_, ?_⟩
  · rw [prog18_eq, List.getElem?_append_left (by rw [M18_len]; omega)]
    unfold M18
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by rw [hl]; omega)]
  · rw [prog18_eq, List.getElem?_append_left (by rw [M18_len]; omega)]
    unfold M18
    rw [List.getElem?_set_self (by rw [List.length_set, hl]; omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma paux18_halt (k : ℕ) : (paux18 k)[aH]? = some (.halt 12) := by
  unfold paux18
  rw [List.getElem?_set_self (by have := prog18_len k; have := aH_lt_aJ k; have := aJ_lt_aT18 k; omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma paux18_agrees (k : ℕ) : A1.Agrees (paux18 k) k := by
  intro i h1 h2
  rw [getA18 k i (by have := aJ_lt_aT18 k; have := aH_lt_aJ k; have := aH_gt k; omega) (by omega)
    (by have := aH_gt k; omega)]
  exact prog55_agrees k i h1 h2
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma paux18_PRE (k : ℕ) : Placed (paux18 k) (aPRE k) ((PRE k).comp (aPRE k)) := by
  refine placed_transfer (placed_PRE k) fun i hi => ?_
  rw [Stmt2.comp_length] at hi
  have := aJ_lt_aT18 k; have := aH_lt_aJ k; have := len55 k
  rw [getA18 k _ (by rw [aT18]; omega) (by unfold aPRE at *; omega) (by unfold aPRE at *; omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma paux18_jmp71 (k : ℕ) : (paux18 k)[aPRE k + (PRE k).len]? = some (.core (.pjle 0 0 71)) := by
  have := aJ_lt_aT18 k; have := aH_lt_aJ k; have := len55 k
  rw [getA18 k _ (by rw [aT18]; omega) (by unfold aPRE at *; omega) (by unfold aPRE at *; omega)]
  exact prog55_jmp71 k
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma paux18_COPY (k : ℕ) : Placed (paux18 k) 297 (COPY.comp 297) := by
  refine placed_transfer (placed_COPY k) fun i hi => ?_
  rw [Stmt2.comp_length] at hi
  have := aJ_lt_aT18 k; have := aH_lt_aJ k
  have e : aH = 297 + COPY.len := rfl
  rw [getA18 k _ (by omega) (by omega) (by omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma tail18_eq (k : ℕ) :
    tail18 k = t1 k ++ t2 k ++ t3 k ++ t4 k ++ t5 ++ t6 k ++ t7 k ++ t8 k ++ t9 k ++ t10 k := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma tail18_placed (k : ℕ) (pre code post : List Instr) (h : tail18 k = pre ++ code ++ post)
    (b : ℕ) (hb : aT18 k + pre.length = b) : Placed (prog18 k) b code := by
  subst hb
  refine placed_mid (M18 k ++ pre) code post ?_ _ ?_
  · rw [prog18_eq, h, List.append_assoc, List.append_assoc, List.append_assoc]
  · rw [List.length_append, M18_len]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma tail18_get (k : ℕ) (pre code post : List Instr) (h : tail18 k = pre ++ code ++ post)
    (i b : ℕ) (hb : aT18 k + pre.length + i = b) (c : Instr) (hc : code[i]? = some c) :
    (prog18 k)[b]? = some c := by
  have hi : i < code.length := (List.getElem?_eq_some_iff.1 hc).1
  have := tail18_placed k pre code post h _ rfl i hi
  rw [← hb, this, hc]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m1 (k : ℕ) : (t1 k).length = PRE18a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m2 (k : ℕ) : (t2 k).length = 1 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m3 (k : ℕ) : (t3 k).length = (PRE18b k).len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma pl_PRE18a (k : ℕ) : Placed (prog18 k) (aT18 k) (PRE18a.comp (aT18 k)) :=
  tail18_placed k [] (t1 k) (t2 k ++ t3 k ++ t4 k ++ t5 ++ t6 k ++ t7 k ++ t8 k ++ t9 k ++ t10 k)
    (by simp only [tail18_eq, List.append_assoc, List.nil_append]) _ (by rw [List.length_nil, Nat.add_zero])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma pl_jle18 (k : ℕ) : (prog18 k)[aT18 k + PRE18a.len]? = some (.core (.jle 304 (aZ18 k))) :=
  tail18_get k (t1 k) (t2 k) (t3 k ++ t4 k ++ t5 ++ t6 k ++ t7 k ++ t8 k ++ t9 k ++ t10 k)
    (by simp only [tail18_eq, List.append_assoc]) 0 _ (by rw [m1, Nat.add_zero]) _ rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma pl_PRE18b (k : ℕ) :
    Placed (prog18 k) (aT18 k + PRE18a.len + 1) ((PRE18b k).comp (aT18 k + PRE18a.len + 1)) :=
  tail18_placed k (t1 k ++ t2 k) (t3 k) (t4 k ++ t5 ++ t6 k ++ t7 k ++ t8 k ++ t9 k ++ t10 k)
    (by simp only [tail18_eq, List.append_assoc]) _
    (by rw [List.length_append, m1, m2]; omega)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma pl_jPRE18 (k : ℕ) :
    (prog18 k)[aT18 k + PRE18a.len + 1 + (PRE18b k).len]? = some (.core (.pjle 0 0 (aPRE k))) :=
  tail18_get k (t1 k ++ t2 k ++ t3 k) (t4 k) (t5 ++ t6 k ++ t7 k ++ t8 k ++ t9 k ++ t10 k)
    (by simp only [tail18_eq, List.append_assoc]) 0 _
    (by rw [List.length_append, List.length_append, m1, m2, m3]; omega) _ rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.zero (j : ℕ) : WordRep (ι := ι) j (fun _ => 0) := ⟨fun _ => 0, fun _ => by simp⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.add {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y + G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  exact ⟨fun w => c w + d w, fun Y => by beta_reduce; rw [hc, hd, Finset.sum_add_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.neg {j : ℕ} {F : Finset ι → ℂ} (hF : WordRep j F) : WordRep j (fun Y => -F Y) := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨fun w => -c w, fun Y => by beta_reduce; rw [hc, Finset.sum_neg_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.sub {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y - G Y) := by
  have := hF.add hG.neg; simpa [sub_eq_add_neg] using this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.mul {i j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep i F) (hG : WordRep j G) :
    WordRep (i + j) (fun Y => F Y * G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  refine ⟨fun w => c (fun l => w (Fin.castAdd j l)) * d (fun l => w (Fin.natAdd i l)), fun Y => ?_⟩
  beta_reduce
  rw [hc, hd, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ => Fin.append p.1 p.2)
    (fun w _ => ((fun l => w (Fin.castAdd j l)), (fun l => w (Fin.natAdd i l)))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro l
    refine Fin.addCases (fun a => ?_) (fun b => ?_) l
    · rw [Fin.append_left]; exact hp.1 a
    · rw [Fin.append_right]; exact hp.2 b
  · intro w hw
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hw ⊢
    exact ⟨fun l => hw _, fun l => hw _⟩
  · intro p _
    ext l <;> simp
  · intro w _
    exact Fin.append_castAdd_natAdd
  · intro p _
    simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
@[simp] lemma toFinset_snoc (l : List V) (f : V) : (l ++ [f]).toFinset = insert f l.toFinset := by
  ext x; simp [or_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
lemma setpc_self (s : MState) (a : ℕ) (h : s.core.pc = a) : setpc s a = s := by
  obtain ⟨⟨pc, r, p, m⟩, i, o, d, w⟩ := s
  simp only at h; subst h; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_mem18 (s : MState) (a : ℕ) : (setpc s a).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_intMem18 (s : MState) (a : ℕ) : (setpc s a).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_durations18 (s : MState) (a : ℕ) : (setpc s a).durations = s.durations := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511 LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma Rt_ge2 (k d : ℕ) (β : ℝ) (hβ0 : 0 < β) (hβ : β ≤ 1 / (1000 * Real.exp 6 * (2 * (k : ℝ) * d + 1) ^ 8)) :
    2 ≤ Rt18 k d β := by
  have hD : (0 : ℝ) ≤ ((k * d : ℕ) : ℝ) := by positivity
  have hA : (1 : ℝ) ≤ 2 * (k : ℝ) * d + 1 := by
    have h := (show (0 : ℝ) ≤ (k : ℝ) * d by positivity); nlinarith
  have he : (1 : ℝ) ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  have hp : (1 : ℝ) ≤ (2 * (k : ℝ) * d + 1) ^ 7 := one_le_pow₀ hA
  have hb : β * (1000 * (2 * (k : ℝ) * d + 1)) ≤ 1 := by
    have h1 : β * (1000 * Real.exp 6 * (2 * (k : ℝ) * d + 1) ^ 8) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hβ; linarith
    have h2 : 1000 * (2 * (k : ℝ) * d + 1) ≤ 1000 * Real.exp 6 * (2 * (k : ℝ) * d + 1) ^ 8 := by
      rw [show (2 * (k : ℝ) * d + 1) ^ 8 = (2 * (k : ℝ) * d + 1) * (2 * (k : ℝ) * d + 1) ^ 7 by ring]
      nlinarith [mul_le_mul he hp zero_le_one (by positivity)]
    nlinarith
  have hkd : ((k * d : ℕ) : ℝ) = (k : ℝ) * d := by push_cast; ring
  unfold Rt18 rho18
  rw [hkd, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  have hkd0 : (0 : ℝ) ≤ (k : ℝ) * d := by positivity
  nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
lemma s18_int (n d : ℕ) (β ε δ : ℝ) :
    (s18 n d β ε δ).intMem = fun z => if z = 0 then (n : ℤ) else if z = 1 then (d : ℤ) else 0 := by
  funext z
  simp only [s18, listInput, initState]
  by_cases h0 : z = 0
  · subst h0; simp
  · by_cases h1 : z = 1
    · subst h1; simp
    · by_cases hz : 0 ≤ z
      · rw [if_pos hz, if_neg h0, if_neg h1]
        have : 2 ≤ z.toNat := by omega
        simp [List.getD, List.getElem?_eq_none (show [(n : ℤ), (d : ℤ)].length ≤ z.toNat by simp; omega)]
      · rw [if_neg hz, if_neg h0, if_neg h1]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
lemma PRE18a_noLoop : PRE18a.NoLoop := by simp [PRE18a, sq, Stmt2.NoLoop, Plain, ps, rld, pin, rcn, rsu]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
lemma PRE18b_noLoop (k : ℕ) : (PRE18b k).NoLoop := by simp [PRE18b, sq, Stmt2.NoLoop, Plain, ps, rld, pin, rcn, rsu, rmu, rst]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
lemma PRE18a_wf : PRE18a.WF := by simp [PRE18a, sq, Stmt2.WF, Plain, ps, rld, pin, rcn, rsu]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
lemma PRE18b_wf (k : ℕ) : (PRE18b k).WF := by simp [PRE18b, sq, Stmt2.WF, Plain, ps, rld, pin, rcn, rsu, rmu, rst]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
lemma PRE18a_fin (y : MState) :
    let u := PRE18a.fin y
    u.core.regs 300 = y.core.mem 0 ∧ u.core.regs 301 = y.core.mem 1 ∧ u.core.regs 302 = y.core.mem 2 ∧
    u.core.regs 304 = 1 - y.core.mem 1 ∧
    u.core.ptrs 10 = y.core.ptrs 10 ∧ u.core.mem = y.core.mem ∧ u.intMem = y.intMem ∧
    u.output = y.output ∧ u.durations = y.durations ∧ PRE18a.steps y = 8 := by
  simp only [PRE18a, sq, Stmt2.fin, Stmt2.steps, ps, rld, pin, rcn, rsu, ains_pset, ains_load, ains_pinc,
    ains_const, ains_sub, tick_eq, Function.update_apply]
  simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
lemma PRE18b_fin (k : ℕ) (y : MState) :
    let u := (PRE18b k).fin y
    u.core.mem = Function.update (Function.update (Function.update y.core.mem 1 (y.core.regs 300)) 2
      (y.core.regs 301 * (1 / (5 * 4 ^ k)))) 3 (y.core.regs 302) ∧
    u.core.ptrs 10 = y.core.ptrs 10 ∧ u.intMem = y.intMem ∧
    u.output = y.output ∧ u.durations = y.durations ∧ (PRE18b k).steps y = 8 := by
  simp only [PRE18b, sq, Stmt2.fin, Stmt2.steps, ps, rst, pin, rcn, rmu, ains_pset, ains_store, ains_pinc,
    ains_const, ains_mul, tick_eq, Function.update_apply]
  refine ⟨?_, by simp, by simp, by simp, by simp, by simp⟩
  funext z
  simp only [Function.update_apply]
  split_ifs <;> simp_all
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
theorem start_main18 (k n d : ℕ) (β ε δ : ℝ) (h1 : ε < 1) :
    ∃ m x, DetRun (prog18 k) m (s18 n d β ε δ) (setpc x (aPRE k)) ∧ m ≤ 20 ∧
      x.output = none ∧ x.durations = [] ∧ x.core.ptrs 10 = 0 ∧
      x.intMem = (fun z => if z = 0 then (n : ℤ) else if z = 1 then (d : ℤ) else 0) ∧
      x.core.mem 1 = β ∧ x.core.mem 2 = ε / (5 * 4 ^ k) ∧ x.core.mem 3 = δ ∧ x.work = m := by
  set s0 := s18 n d β ε δ
  have e0 : setpc s0 0 = s0 := rfl
  have d0 := pj_det (P := prog18 k) (t := s0) (prog18_get_mod k).1 le_rfl rfl
  rw [e0] at d0
  set y := tick s0
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := PRE18a_fin y
  have d1 := (PRE18a.exec_fin PRE18a_noLoop y).detRun (P := prog18 k) (aT18 k) (pl_PRE18a k) PRE18a_wf rfl
  set y1 := PRE18a.fin y
  have y1o : y1.output = none := by rw [a8]; rfl
  have d2 := jle_det_f (P := prog18 k) (t := y1) (pl_jle18 k) (by rw [a4]; show ¬ 1 - ε ≤ 0; linarith) y1o
  set y2 := tick y1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := PRE18b_fin k y2
  have d3 := ((PRE18b k).exec_fin (PRE18b_noLoop k) y2).detRun (P := prog18 k) (aT18 k + PRE18a.len + 1)
    (pl_PRE18b k) (PRE18b_wf k) y1o
  set u := (PRE18b k).fin y2
  have uo : u.output = none := by rw [b4]; exact y1o
  have d4 := pj_det (P := prog18 k) (t := u) (pl_jPRE18 k) le_rfl uo
  have hd := (((d0.trans d1).trans d2).trans d3).trans d4
  refine ⟨_, tick u, hd, ?_, uo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a10, b6]; norm_num
  · rw [tick_durations, b5]; show y1.durations = []; rw [a9]; rfl
  · rw [tick_ptrs, b2]; show y1.core.ptrs 10 = 0; rw [a5]; rfl
  · rw [tick_intMem, b3]; show y1.intMem = _; rw [a7]; exact s18_int n d β ε δ
  · rw [tick_mem, b1]; simp [Function.update_apply]; show y1.core.regs 300 = β; rw [a1]; rfl
  · rw [tick_mem, b1]; simp [Function.update_apply]; show y1.core.regs 301 * _ = _; rw [a2]
    show (ε : ℝ) * ((4 ^ k)⁻¹ * 5⁻¹) = _; field_simp
  · rw [tick_mem, b1]; simp [Function.update_apply]; show y1.core.regs 302 = δ; rw [a3]; rfl
  · have := hd.work; simp only [setpc] at this; rw [this]; show (0 : ℕ) + _ = _; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
open LindbladStructLearn.Gibbs
variable {n k : ℕ}
open Classical in
set_option maxHeartbeats 16000000 in
theorem reach_main18 (hn : 1 ≤ n) (hk : 1 ≤ k) (d : ℕ) (β ε δ : ℝ) (hβ0 : 0 < β)
    (hβ : β ≤ 1 / (1000 * Real.exp 6 * (2 * (k : ℝ) * d + 1) ^ 8)) (hε : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) (evo : ℝ → Super (Qubits n) (Qubits n))
    (N : ℕ) (hNt : Ntot18 k n d β ε δ ≤ N) (s : MState) (hs : Reach (prog18 k) n evo N (s18 n d β ε δ) s) :
    Halted s ∧ s.work ≤ Ntot18 k n d β ε δ ∧
      s.durations = List.replicate (Mval k n β (ε / (5 * 4 ^ k)) δ) β := by
  set η : ℝ := ε / (5 * 4 ^ k) with hηdef
  have hη : 0 < η := by rw [hηdef]; positivity
  have htη : 0 < β * η := by positivity
  have hR := Rt_ge2 k d β hβ0 hβ
  obtain ⟨m0, x, d0r, hm0, xo, xd, x10, xI, x1, x2, x3, xw⟩ := start_main18 k n d β ε δ hε1
  obtain ⟨HG, -, hreach, hfacts⟩ := phase1P (P := paux18 k) k n d (paux18_agrees k) (paux18_PRE k)
    (paux18_jmp71 k) (paux18_COPY k) (paux18_halt k) hk hn β η δ hβ0 htη hδ evo (Mval k n β η δ) rfl x xo xd
    x10 xI x1 x2 x3
  set W1 := phase1Cost k n β η δ
  have hNt' : Ntot18 k n d β ε δ = 20 + W1 + Npost18 k n d β ε := rfl
  obtain ⟨N1, rfl⟩ : ∃ N1, N = N1 + m0 := ⟨N - m0, by omega⟩
  rw [d0r.reach] at hs
  obtain ⟨y, ⟨G, rfl⟩, i, hi, hrest⟩ := reach_split (prog18 k) aH (aI18 k) (prog18_get_mod k).2 evo W1
    (setpc x (aPRE k)) (by simpa using xo) (fun y => ∃ G, y = HG G) (fun y hy => hreach W1 le_rfl y hy)
    (fun y ⟨G, hG⟩ => by rw [hG]; exact ⟨halted_of_out (hfacts G).1.out, (hfacts G).1.pc⟩) N1 (by omega) s hs
  obtain ⟨f1, f2, f3, -⟩ := hfacts G
  obtain ⟨c, u, du, hc, uo, upc, ud, -, -⟩ := post18 hn hk d β ε δ hβ0 hε hε1 hR (HG G) f1
  obtain ⟨N2, hN2⟩ : ∃ N2, N1 - i = (N2 + 1) + c := ⟨N1 - i - c - 1, by omega⟩
  rw [hN2, du.reach, reach_succ, branches_halt upc uo] at hrest
  obtain ⟨b, hbm, -, hb2⟩ := hrest
  rw [List.mem_singleton] at hbm; subst hbm
  have hs' := (reach_halted (by unfold Halted haltSt; rfl) _ _).1 hb2
  subst hs'
  refine ⟨by unfold Halted haltSt; rfl, ?_, ?_⟩
  · have hu : u.work = (HG G).work + c := by rw [du.work]; rfl
    show u.work + 1 ≤ _
    rw [hNt', hu]
    have := f3
    rw [xw] at this
    omega
  · show u.durations = _
    rw [ud]; exact f2
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
open LindbladStructLearn.Gibbs
open Classical in
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (d : ℕ) (β ε δ : ℝ) (hβ0 : 0 < β)
    (hβ : β ≤ 1 / (1000 * Real.exp 6 * (2 * (k : ℝ) * d + 1) ^ 8)) (hε : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) (evo : ℝ → Super (Qubits n) (Qubits n))
    (N : ℕ) (hNt : Ntot18 k n d β ε δ ≤ N) (s : MState) (hs : Reach (prog18 k) n evo N (s18 n d β ε δ) s),
    Halted s ∧ s.work ≤ Ntot18 k n d β ε δ ∧
      s.durations = List.replicate (Mval k n β (ε / (5 * 4 ^ k)) δ) β :=
  @LindbladStructLearn.Mach.B.reach_main18
end LindbladStructLearn.Mach.B
