-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.INIT13_run_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:52:45.577729+00:00
-- url     : https://prove2.me/submissions/1b1a7853-f3eb-4c66-a232-f3f561b98b44

import Mathlib
import Definitions.hex_29.hex_b2.Def_LindbladStructLearn_adjTermCoeff
import Definitions.hex_55.hex_39.Def_LindbladStructLearn_adjTermPauli
import Definitions.hex_f9.hex_c1.Def_LindbladStructLearn_Admissible
import Definitions.hex_5e.hex_0a.Def_LindbladStructLearn_alg1Input
import Definitions.hex_3a.hex_46.Def_LindbladStructLearn_Alg1Learner
import Definitions.hex_3b.hex_85.Def_LindbladStructLearn_alg1Sample
import Definitions.hex_e7.hex_6e.Def_LindbladStructLearn_alg2Law
import Definitions.hex_1f.hex_70.Def_LindbladStructLearn_alg2Rounds
import Definitions.hex_50.hex_ab.Def_LindbladStructLearn_alg2Step
import Definitions.hex_a9.hex_2e.Def_LindbladStructLearn_alg2Weight
import Definitions.hex_f8.hex_31.Def_LindbladStructLearn_alg3Law
import Definitions.hex_0b.hex_f5.Def_LindbladStructLearn_alg4Iter
import Definitions.hex_ae.hex_1d.Def_LindbladStructLearn_Amat
import Definitions.hex_83.hex_eb.Def_LindbladStructLearn_ApproxDegLe
import Definitions.hex_d9.hex_a9.Def_LindbladStructLearn_b1Norm
import Definitions.hex_e7.hex_81.Def_LindbladStructLearn_boolChar
import Definitions.hex_ef.hex_de.Def_LindbladStructLearn_bornAmp
import Definitions.hex_28.hex_df.Def_LindbladStructLearn_branches
import Definitions.hex_1d.hex_a7.Def_LindbladStructLearn_chi
import Definitions.hex_77.hex_23.Def_LindbladStructLearn_confuses
import Definitions.hex_b4.hex_01.Def_LindbladStructLearn_coreProgram
import Definitions.hex_22.hex_fb.Def_LindbladStructLearn_decode
import Definitions.hex_dc.hex_46.Def_LindbladStructLearn_decodeLindblad
import Definitions.hex_da.hex_27.Def_LindbladStructLearn_deg
import Definitions.hex_5e.hex_73.Def_LindbladStructLearn_Eell
import Definitions.hex_a4.hex_e8.Def_LindbladStructLearn_eigenProj
import Definitions.hex_1b.hex_53.Def_LindbladStructLearn_Etrunc
import Definitions.hex_89.hex_c1.Def_LindbladStructLearn_expVec
import Definitions.hex_36.hex_da.Def_LindbladStructLearn_ext
import Definitions.hex_a0.hex_67.Def_LindbladStructLearn_FinDist_bind
import Definitions.hex_91.hex_40.Def_LindbladStructLearn_FinDist_expect
import Definitions.hex_40.hex_3c.Def_LindbladStructLearn_FinDist
import Definitions.hex_77.hex_5c.Def_LindbladStructLearn_FinDist_uniform
import Definitions.hex_f9.hex_d0.Def_LindbladStructLearn_Fvec
import Definitions.hex_c2.hex_c9.Def_LindbladStructLearn_goalInput
import Definitions.hex_ef.hex_86.Def_LindbladStructLearn_Halted
import Definitions.hex_45.hex_10.Def_LindbladStructLearn_Idx
import Definitions.hex_7b.hex_00.Def_LindbladStructLearn_initState
import Definitions.hex_7e.hex_6c.Def_LindbladStructLearn_Instr
import Definitions.hex_d5.hex_51.Def_LindbladStructLearn_IsChannel
import Definitions.hex_7e.hex_ca.Def_LindbladStructLearn_IsKLocal
import Definitions.hex_68.hex_1d.Def_LindbladStructLearn_IsLindbladParams
import Definitions.hex_2a.hex_67.Def_LindbladStructLearn_letterMul
import Definitions.hex_1a.hex_35.Def_LindbladStructLearn_letterPhase
import Definitions.hex_a5.hex_7b.Def_LindbladStructLearn_lindbladAdj
import Definitions.hex_de.hex_0e.Def_LindbladStructLearn_lindbladSuper
import Definitions.hex_32.hex_65.Def_LindbladStructLearn_locFourier
import Definitions.hex_54.hex_e8.Def_LindbladStructLearn_mass
import Definitions.hex_3c.hex_7d.Def_LindbladStructLearn_MState
import Definitions.hex_17.hex_f1.Def_LindbladStructLearn_ntr
import Definitions.hex_54.hex_11.Def_LindbladStructLearn_oneEigenProj
import Definitions.hex_7c.hex_c8.Def_LindbladStructLearn_pairSupport
import Definitions.hex_ac.hex_97.Def_LindbladStructLearn_pauliAvg
import Definitions.hex_0c.hex_e0.Def_LindbladStructLearn_pauliPhase
import Definitions.hex_b8.hex_b3.Def_LindbladStructLearn_pauliProd
import Definitions.hex_59.hex_91.Def_LindbladStructLearn_paulisOn
import Definitions.hex_6f.hex_b4.Def_LindbladStructLearn_Program
import Definitions.hex_05.hex_2b.Def_LindbladStructLearn_Reach
import Definitions.hex_53.hex_79.Def_LindbladStructLearn_recordPair
import Definitions.hex_6a.hex_c6.Def_LindbladStructLearn_restrict
import Definitions.hex_52.hex_3c.Def_LindbladStructLearn_roundVec
import Definitions.hex_2d.hex_da.Def_LindbladStructLearn_Supplement_HamiltonianF
import Definitions.hex_a0.hex_9c.Def_LindbladStructLearn_Supplement_HamiltonianModel
import Definitions.hex_e2.hex_13.Def_LindbladStructLearn_Supplement_Learner
import Definitions.hex_ec.hex_cc.Def_LindbladStructLearn_Supplement_Session
import Definitions.hex_66.hex_9e.Def_LindbladStructLearn_toIdx
import Definitions.hex_0b.hex_93.Def_LindbladStructLearn_Vmat
import Definitions.hex_1e.hex_69.Def_LindbladTolerant_Testing_lindblad_model
import Definitions.hex_3e.hex_e8.Def_LindbladTolerant_Testing_matrix_model
import Definitions.hex_49.hex_66.Def_LindbladTolerant_Testing_protocols
import Definitions.hex_fd.hex_07.Def_LindbladTolerant_Testing_quantum_instruments
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13


set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.trans {m1 m2 : ℕ} {s1 s2 s3 : MState} (h1 : DetRun P m1 s1 s2)
    (h2 : DetRun P m2 s2 s3) : DetRun P (m1 + m2) s1 s3 := by
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  refine ⟨fun i hi => ?_, ?_⟩
  · by_cases hi1 : i < m1
    · exact h1a i hi1
    · have := h2a (i - m1) (by omega)
      rw [← h1b, ← Function.iterate_add_apply, show i - m1 + m1 = i by omega] at this
      exact this
  · rw [add_comm, Function.iterate_add_apply, h1b, h2b]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma dstep_work {s : MState} {ins : Instr} (hpc : P[s.core.pc]? = some ins) (hdet : IsDet ins) :
    (dstep P s).work = s.work + 1 := by
  unfold dstep; rw [hpc]
  cases ins <;> simp_all [IsDet]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma dstep_output {s : MState} {ins : Instr} (hpc : P[s.core.pc]? = some ins) (hdet : IsDet ins) :
    (dstep P s).output = s.output := by
  unfold dstep; rw [hpc]
  cases ins <;> simp_all [IsDet]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma dstep_durations {s : MState} {ins : Instr} (hpc : P[s.core.pc]? = some ins) (hdet : IsDet ins) :
    (dstep P s).durations = s.durations := by
  unfold dstep; rw [hpc]
  cases ins <;> simp_all [IsDet]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma iter_props (s : MState) (m : ℕ)
    (h1 : ∀ i < m, ((dstep P)^[i] s).output = none ∧
      ∃ ins, P[((dstep P)^[i] s).core.pc]? = some ins ∧ IsDet ins) :
    ((dstep P)^[m] s).work = s.work + m ∧ ((dstep P)^[m] s).durations = s.durations ∧
      ((dstep P)^[m] s).output = s.output := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨ha, hb, hc⟩ := ih (fun i hi => h1 i (by omega))
    obtain ⟨_, ins, hpc, hdet⟩ := h1 m (by omega)
    rw [Function.iterate_succ_apply', dstep_work hpc hdet, dstep_durations hpc hdet,
      dstep_output hpc hdet, ha, hb, hc]
    exact ⟨by ring, rfl, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.work {m : ℕ} {s s' : MState} (h : DetRun P m s s') : s'.work = s.work + m := by
  rw [← h.2]; exact (iter_props s m h.1).1
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.durations {m : ℕ} {s s' : MState} (h : DetRun P m s s') :
    s'.durations = s.durations := by
  rw [← h.2]; exact (iter_props s m h.1).2.1
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.output {m : ℕ} {s s' : MState} (h : DetRun P m s s') :
    s'.output = s.output := by
  rw [← h.2]; exact (iter_props s m h.1).2.2
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma setpc_pc (s : MState) (a : ℕ) : (setpc s a).core.pc = a := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma setpc_ptrs (s : MState) (a : ℕ) : (setpc s a).core.ptrs = s.core.ptrs := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma setpc_output (s : MState) (a : ℕ) : (setpc s a).output = s.output := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma ains_output (i : Instr) (s : MState) : (ains i s).output = s.output := by
  rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
  · rcases ins <;> rfl
  all_goals rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Exec.output {st : Stmt} {s s' : MState} {m : ℕ} (h : Exec st s s' m) : s'.output = s.output := by
  induction h with
  | ins i s _ => exact ains_output i s
  | seq _ _ ih1 ih2 => rw [ih2, ih1]
  | loopDone _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2]; exact ih1
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Exec.work {st : Stmt} {s s' : MState} {m : ℕ} (h : Exec st s s' m) : s'.work = s.work + m := by
  induction h with
  | ins i s hp =>
    rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
    · rcases ins <;> first | rfl | exact absurd hp id
    all_goals first | rfl | exact absurd hp id
  | seq _ _ ih1 ih2 => rw [ih2, ih1]; ring
  | loopDone _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2]; simp only [tick] at ih1 ⊢; rw [ih1]; ring
  | iteT _ _ ih => rw [ih]; simp only [tick]; ring
  | iteF _ _ ih => simp only [tick]; rw [ih]; simp only [tick]; ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Exec.durations {st : Stmt} {s s' : MState} {m : ℕ} (h : Exec st s s' m) :
    s'.durations = s.durations := by
  induction h with
  | ins i s hp =>
    rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
    · rcases ins <;> first | rfl | exact absurd hp id
    all_goals first | rfl | exact absurd hp id
  | seq _ _ ih1 ih2 => rw [ih2, ih1]
  | loopDone _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2]; exact ih1
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
end LindbladStructLearn.Mach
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
@[simp] lemma cset_output (s : MState) (d : ℕ) (c : ℤ) : (cset s d c).output = s.output := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma tick_output (s : MState) : (tick s).output = s.output := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma ains_output' (i : Instr) (s : MState) : (ains i s).output = s.output := ains_output i s
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Same.trans {s t u : MState} (h1 : Same s t) (h2 : Same t u) : Same s u :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Same.tick {s t : MState} (h : Same s t) : Same s (tick t) := h
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma tick_core (s : MState) : (tick s).core = s.core := rfl
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma tick_intMem (s : MState) : (tick s).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma tick_work (s : MState) : (tick s).work = s.work + 1 := rfl
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma tick_durations (s : MState) : (tick s).durations = s.durations := rfl
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma RegFix.trans {s t u : MState} {S : Finset ℕ} (h1 : RegFix s t S) (h2 : RegFix t u S) : RegFix s u S :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    fun q hq => (h2.2.2.2 q hq).trans (h1.2.2.2 q hq)⟩
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma RegFix.tick {s t : MState} {S : Finset ℕ} (h : RegFix s t S) : RegFix s (tick t) S := h
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Exec2.output {st : Stmt2} {s s' : MState} {m : ℕ} (h : Exec2 st s s' m) : s'.output = s.output := by
  induction h with
  | ins i s _ => exact ains_output i s
  | seq _ _ ih1 ih2 => rw [ih2, ih1]
  | loopDone _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2]; exact ih1
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
  | iteRT _ _ ih => exact ih
  | iteRF _ _ ih => exact ih
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Exec2.work {st : Stmt2} {s s' : MState} {m : ℕ} (h : Exec2 st s s' m) : s'.work = s.work + m := by
  induction h with
  | ins i s hp =>
    rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
    · rcases ins <;> first | rfl | exact absurd hp id
    all_goals first | rfl | exact absurd hp id
  | seq _ _ ih1 ih2 => rw [ih2, ih1]; ring
  | loopDone _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2]; simp only [tick] at ih1 ⊢; rw [ih1]; ring
  | iteT _ _ ih => rw [ih]; simp only [tick]; ring
  | iteF _ _ ih => simp only [tick]; rw [ih]; simp only [tick]; ring
  | iteRT _ _ ih => rw [ih]; simp only [tick]; ring
  | iteRF _ _ ih => simp only [tick]; rw [ih]; simp only [tick]; ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Exec2.durations {st : Stmt2} {s s' : MState} {m : ℕ} (h : Exec2 st s s' m) :
    s'.durations = s.durations := by
  induction h with
  | ins i s hp =>
    rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
    · rcases ins <;> first | rfl | exact absurd hp id
    all_goals first | rfl | exact absurd hp id
  | seq _ _ ih1 ih2 => rw [ih2, ih1]
  | loopDone _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2]; exact ih1
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
  | iteRT _ _ ih => exact ih
  | iteRF _ _ ih => exact ih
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
/-- loop rule with an indexed invariant -/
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
variable (s : MState)
@[simp] lemma ains_pset (q : ℕ) (c : ℤ) : ains (.core (.pset q c)) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs q c, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_pcopy (q q' : ℕ) : ains (.core (.pcopy q q')) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs q (s.core.ptrs q'), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_pinc (q : ℕ) : ains (.core (.pinc q)) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs q (s.core.ptrs q + 1), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_pdec (q : ℕ) : ains (.core (.pdec q)) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs q (s.core.ptrs q - 1), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_padd (d a b : ℕ) : ains (.pointerAdd d a b) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs d (s.core.ptrs a + s.core.ptrs b), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_psub (d a b : ℕ) : ains (.pointerSub d a b) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs d (s.core.ptrs a - s.core.ptrs b), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_iload (d a : ℕ) : ains (.integerLoad d a) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs d (s.intMem (s.core.ptrs a)), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_load (d q : ℕ) : ains (.core (.load d q)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.mem (s.core.ptrs q)), s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_store (q i : ℕ) : ains (.core (.store q i)) s =
    ⟨⟨s.core.pc, s.core.regs, s.core.ptrs, Function.update s.core.mem (s.core.ptrs q) (s.core.regs i)⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_const (d : ℕ) (c : ℝ) : ains (.core (.const d c)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d c, s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_add (d a b : ℕ) : ains (.core (.add d a b)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.regs a + s.core.regs b), s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_sub (d a b : ℕ) : ains (.core (.sub d a b)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.regs a - s.core.regs b), s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_mul (d a b : ℕ) : ains (.core (.mul d a b)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.regs a * s.core.regs b), s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_div (d a b : ℕ) : ains (.core (.div d a b)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.regs a / s.core.regs b), s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_istore (a b : ℕ) : ains (.integerStore a b) s =
    ⟨s.core, Function.update s.intMem (s.core.ptrs a) (s.core.ptrs b), s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma tick_eq : tick s = ⟨s.core, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma ains_p2r (s : MState) (d a : ℕ) : ains (.pointerReal d a) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.ptrs a : ℝ), s.core.ptrs, s.core.mem⟩, s.intMem, s.output,
      s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.mono {st : Stmt2} {s : MState} {Q Q' : MState → Prop} {c c' : ℕ} (h : Runs st s Q c)
    (hQ : ∀ s', Q s' → Q' s') (hc : c ≤ c') : Runs st s Q' c' := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', m, he, hm.trans hc, hQ s' hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.seq {a b : Stmt2} {s : MState} {Q R : MState → Prop} {c1 c2 : ℕ} (ha : Runs a s Q c1)
    (hb : ∀ s', Q s' → Runs b s' R c2) : Runs (.seq a b) s R (c1 + c2) := by
  obtain ⟨s1, m1, he1, hm1, hq1⟩ := ha
  obtain ⟨s2, m2, he2, hm2, hq2⟩ := hb s1 hq1
  exact ⟨s2, m1 + m2, Exec2.seq he1 he2, by omega, hq2⟩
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
lemma Runs.of_fin {st : Stmt2} (h : st.NoLoop) {s : MState} {Q : MState → Prop} {c : ℕ}
    (hQ : Q (st.fin s)) (hc : st.steps s ≤ c) : Runs st s Q c :=
  (Runs.fin h s).mono (fun s' e => e ▸ hQ) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- loop rule in `Runs` form: an indexed invariant `Inv j` for `j ≤ T` -/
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
lemma Runs.output {st : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ} (h : Runs st s Q c) :
    Runs st s (fun s' => Q s' ∧ s'.output = s.output ∧ s'.durations = s.durations ∧
      s.work ≤ s'.work ∧ s'.work ≤ s.work + c) c := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', m, he, hm, hq, he.output, he.durations, by rw [he.work]; omega, by rw [he.work]; omega⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- counting loop `loop x y b` with `p_x = N` and counter `p_y = j` -/
lemma Runs.forLoop {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (N cost : ℕ)
    (hc : ∀ j s, Inv j s → s.core.ptrs x = N ∧ s.core.ptrs y = j)
    (hstep : ∀ j < N, ∀ s, Inv j s → Runs b (tick s) (fun s1 => Inv (j + 1) (tick s1)) cost)
    (s : MState) (h0 : Inv 0 s) :
    Runs (.loop x y b) s (fun s' => ∃ sT, Inv N sT ∧ s' = tick sT) (N * (cost + 2) + 1) := by
  refine Runs.loop Inv N cost (fun j hj s hs => ⟨?_, hstep j hj s hs⟩) (fun s hs => ?_) s h0
  · obtain ⟨h1, h2⟩ := hc j s hs; rw [h1, h2]; push_cast; omega
  · obtain ⟨h1, h2⟩ := hc N s hs; rw [h1, h2]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_seq {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ}
    (h : Runs b (ains i s) Q c) : Runs (.seq (.ins i) b) s Q (c + 1) := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', 1 + m, Exec2.seq (Exec2.ins i s hp) he, by omega, hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins {i : Instr} (hp : Plain i) {s : MState} {Q : MState → Prop} (h : Q (ains i s)) :
    Runs (.ins i) s Q 1 := ⟨ains i s, 1, Exec2.ins i s hp, le_rfl, h⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_ptrs (s : MState) : (tick s).core.ptrs = s.core.ptrs := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_regs (s : MState) : (tick s).core.regs = s.core.regs := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_mem (s : MState) : (tick s).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_intMem (s : MState) : (tick s).intMem = s.intMem := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_durations (s : MState) : (tick s).durations = s.durations := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.tick {s t : MState} {S : Set ℕ} (h : FrP s t S) : FrP s (Mach.tick t) S :=
  ⟨h.intMem, h.mem, h.regs, h.ptrs, h.output, h.durations⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.trans {s t u : MState} {S : Set ℕ} (h1 : FrP s t S) (h2 : FrP t u S) : FrP s u S :=
  ⟨h2.intMem.trans h1.intMem, h2.mem.trans h1.mem, h2.regs.trans h1.regs,
    fun q hq => (h2.ptrs q hq).trans (h1.ptrs q hq), h2.output.trans h1.output, h2.durations.trans h1.durations⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.mono {s t : MState} {S S' : Set ℕ} (h : FrP s t S) (hS : S ⊆ S') : FrP s t S' :=
  ⟨h.intMem, h.mem, h.regs, fun q hq => h.ptrs q (fun h' => hq (hS h')), h.output, h.durations⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt2.steps_le_msteps (st : Stmt2) (s : MState) : st.steps s ≤ st.msteps := by
  induction st generalizing s with
  | ins i => simp [Stmt2.steps, Stmt2.msteps]
  | seq a b iha ihb => simp only [Stmt2.steps, Stmt2.msteps]; exact Nat.add_le_add (iha s) (ihb _)
  | loop x y b ih => simp [Stmt2.steps, Stmt2.msteps]
  | ite x y a b iha ihb =>
    simp only [Stmt2.steps, Stmt2.msteps]
    split_ifs
    · exact (Nat.add_le_add_right (iha _) 1).trans (le_max_left _ _)
    · exact (Nat.add_le_add_right (ihb _) 2).trans (le_max_right _ _)
  | iteR r a b iha ihb =>
    simp only [Stmt2.steps, Stmt2.msteps]
    split_ifs
    · exact (Nat.add_le_add_right (iha _) 1).trans (le_max_left _ _)
    · exact (Nat.add_le_add_right (ihb _) 2).trans (le_max_right _ _)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_pred {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ}
    (h : Runs b (ains i s) Q (c - 1)) (hc : 1 ≤ c) : Runs (.seq (.ins i) b) s Q c :=
  (Runs.ins_seq hp h).mono (fun _ h => h) (by omega)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.seq_pred {a b : Stmt2} {s : MState} {Q R : MState → Prop} {c1 c : ℕ} (ha : Runs a s Q c1)
    (hb : ∀ s', Q s' → Runs b s' R (c - c1)) (hc : c1 ≤ c) : Runs (.seq a b) s R c :=
  (Runs.seq ha hb).mono (fun _ h => h) (by omega)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma p_lt_recA (p : ℤ) (j : ℕ) : p < recA k p j := by
  unfold recA; have : (0 : ℤ) ≤ j * (3 * k + 3) := by positivity
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma PreOut.tick {k n M T : ℕ} {t : ℝ} {x u : MState} (h : PreOut k n M T t x u) : PreOut k n M T t x (tick u) :=
  { out := h.out, dur := h.dur, mem := h.mem, p0 := h.p0, p1 := h.p1, p2 := h.p2, p3 := h.p3, p4 := h.p4,
    p10 := h.p10, p11 := h.p11, p18 := h.p18, p43 := h.p43, p45 := h.p45, p46 := h.p46, p47 := h.p47,
    p250 := h.p250, r0 := h.r0, r4 := h.r4, r5 := h.r5, r6 := h.r6, int := h.int }
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma PB.mono {X : Op (Qubits n)} {m m' : ℕ} {B B' : ℝ} (h : PB X m B) (hm : m ≤ m') (hB : B ≤ B') :
    PB X m' B' := by
  obtain ⟨c, hX, hb, hs⟩ := h
  exact ⟨c, hX, hb.trans hB, fun R hR => (hs R hR).trans hm⟩
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma PB.add {X Y : Op (Qubits n)} {m : ℕ} {B B' : ℝ} (h : PB X m B) (h' : PB Y m B') :
    PB (X + Y) m (B + B') := by
  obtain ⟨c, hX, hb, hs⟩ := h
  obtain ⟨d, hY, hb', hs'⟩ := h'
  refine ⟨c + d, ?_, ?_, ?_⟩
  · rw [hX, hY, ← Finset.sum_add_distrib]; simp [add_smul]
  · calc ∑ R, ‖(c + d) R‖ ≤ ∑ R, (‖c R‖ + ‖d R‖) :=
          Finset.sum_le_sum fun R _ => norm_add_le _ _
      _ = _ := Finset.sum_add_distrib
      _ ≤ B + B' := add_le_add hb hb'
  · intro R hR
    by_cases hc : c R = 0
    · have : d R ≠ 0 := by simpa [hc] using hR
      exact hs' R this
    · exact hs R hc
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma letBody13_fin (s : MState) :
    let u := letBody13.fin s
    u.intMem = s.intMem ∧ u.core.mem = s.core.mem ∧ u.core.regs = s.core.regs ∧ u.output = s.output ∧
    u.durations = s.durations ∧
    (∀ q, q ≠ 303 → q ≠ 305 → q ≠ 306 → q ≠ 307 → q ≠ 308 → u.core.ptrs q = s.core.ptrs q) ∧
    u.core.ptrs 303 = s.core.ptrs 303 + 1 ∧
    u.core.ptrs 307 = (if s.intMem (s.core.ptrs 300 + s.core.ptrs 46 + 1 + s.core.ptrs 303 + s.core.ptrs 46) ≤
      s.core.ptrs 10 then s.core.ptrs 307 else 0) ∧
    u.core.ptrs 308 = (if s.intMem (s.core.ptrs 300 + s.core.ptrs 46 + 1 + s.core.ptrs 303) ≤
      s.core.ptrs 10 then s.core.ptrs 308 else 1) := by
  intro u
  simp only [u, letBody13, sq, Stmt2.fin]
  by_cases h1 : s.intMem (s.core.ptrs 300 + s.core.ptrs 46 + 1 + s.core.ptrs 303) ≤ s.core.ptrs 10 <;>
  by_cases h2 : s.intMem (s.core.ptrs 300 + s.core.ptrs 46 + 1 + s.core.ptrs 303 + s.core.ptrs 46) ≤ s.core.ptrs 10 <;>
  simp [Stmt2.fin, Function.update_apply, h1, h2]
  all_goals (intro q a b c d e; split_ifs <;> simp_all)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma letBody13_steps (s : MState) : letBody13.steps s ≤ 13 :=
  (Stmt2.steps_le_msteps _ s).trans (by simp [letBody13, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma letBody13_noLoop : letBody13.NoLoop := by
  simp [letBody13, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
open Classical in
theorem letLoop_run (k : ℕ) (y : MState) (b : ℤ) (N : ℕ) (h300 : y.core.ptrs 300 = b)
    (h46 : y.core.ptrs 46 = k) (h10 : y.core.ptrs 10 = 0) (h304 : y.core.ptrs 304 = N)
    (h303 : y.core.ptrs 303 = 0) (h307 : y.core.ptrs 307 = 1) (h308 : y.core.ptrs 308 = 0) :
    Runs (.loop 304 303 letBody13) y (fun u => u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧
      u.core.regs = y.core.regs ∧ u.output = y.output ∧ u.durations = y.durations ∧
      (∀ q, q ≠ 303 → q ≠ 305 → q ≠ 306 → q ≠ 307 → q ≠ 308 → u.core.ptrs q = y.core.ptrs q) ∧
      u.core.ptrs 307 = (if ∀ r : ℕ, r < N → y.intMem (b + 1 + 2 * k + r) ≤ 0 then 1 else 0) ∧
      u.core.ptrs 308 = (if ∃ r : ℕ, r < N ∧ ¬ y.intMem (b + 1 + k + r) ≤ 0 then 1 else 0)) (N * (13 + 2) + 1) := by
  let Inv : ℕ → MState → Prop := fun r s => s.intMem = y.intMem ∧ s.core.mem = y.core.mem ∧
      s.core.regs = y.core.regs ∧ s.output = y.output ∧ s.durations = y.durations ∧
      (∀ q, q ≠ 303 → q ≠ 305 → q ≠ 306 → q ≠ 307 → q ≠ 308 → s.core.ptrs q = y.core.ptrs q) ∧
      s.core.ptrs 303 = r ∧
      s.core.ptrs 307 = (if ∀ r' : ℕ, r' < r → y.intMem (b + 1 + 2 * k + r') ≤ 0 then 1 else 0) ∧
      s.core.ptrs 308 = (if ∃ r' : ℕ, r' < r ∧ ¬ y.intMem (b + 1 + k + r') ≤ 0 then 1 else 0)
  refine (Runs.forLoop (x := 304) (y := 303) Inv N 13 (fun r s hs => ⟨?_, hs.2.2.2.2.2.2.1⟩)
    (fun r hr s hs => ?_) y ⟨rfl, rfl, rfl, rfl, rfl, fun q _ _ _ _ _ => rfl, by rw [h303]; simp,
      by rw [h307]; simp, by rw [h308]; simp⟩).mono ?_ le_rfl
  · rw [hs.2.2.2.2.2.1 304 (by decide) (by decide) (by decide) (by decide) (by decide), h304]
  · obtain ⟨yi, ym, yr, yo, yd, yp, y303, y307, y308⟩ := hs
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := letBody13_fin (tick s)
    refine Runs.of_fin letBody13_noLoop ?_ (letBody13_steps _)
    have e300 : (tick s).core.ptrs 300 = b := by
      rw [tick_ptrs, yp 300 (by decide) (by decide) (by decide) (by decide) (by decide), h300]
    have e46 : (tick s).core.ptrs 46 = k := by
      rw [tick_ptrs, yp 46 (by decide) (by decide) (by decide) (by decide) (by decide), h46]
    have e10 : (tick s).core.ptrs 10 = 0 := by
      rw [tick_ptrs, yp 10 (by decide) (by decide) (by decide) (by decide) (by decide), h10]
    have e303 : (tick s).core.ptrs 303 = r := by rw [tick_ptrs, y303]
    rw [e300, e46, e10, e303, tick_intMem, yi] at c8 c9
    have a2 : b + (k : ℤ) + 1 + (r : ℤ) + k = b + 1 + 2 * k + r := by ring
    have a1 : b + (k : ℤ) + 1 + r = b + 1 + k + r := by ring
    rw [a2] at c8; rw [a1] at c9
    refine ⟨by rw [tick_intMem, c1, tick_intMem, yi], by rw [tick_mem, c2, tick_mem, ym],
      by rw [tick_regs, c3, tick_regs, yr], by rw [tick_output, c4, tick_output, yo],
      by rw [tick_durations, c5, tick_durations, yd], fun q a1 a2 a3 a4 a5 => ?_, ?_, ?_, ?_⟩
    · rw [tick_ptrs, c6 q a1 a2 a3 a4 a5, tick_ptrs, yp q a1 a2 a3 a4 a5]
    · rw [tick_ptrs, c7, e303]; push_cast; rfl
    · rw [tick_ptrs, c8, tick_ptrs, y307]
      by_cases hc : y.intMem (b + 1 + 2 * k + r) ≤ 0
      · rw [if_pos hc]
        by_cases hall : ∀ r' : ℕ, r' < r → y.intMem (b + 1 + 2 * k + r') ≤ 0
        · rw [if_pos hall, if_pos]
          intro r' hr'
          rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with h' | h'
          · exact hall r' h'
          · rw [h']; exact hc
        · rw [if_neg hall, if_neg]
          intro h; exact hall fun r' hr' => h r' (by omega)
      · rw [if_neg hc, if_neg]
        intro h; exact hc (h r (by omega))
    · rw [tick_ptrs, c9, tick_ptrs, y308]
      by_cases hc : y.intMem (b + 1 + k + r) ≤ 0
      · rw [if_pos hc]
        by_cases hex : ∃ r' : ℕ, r' < r ∧ ¬ y.intMem (b + 1 + k + r') ≤ 0
        · rw [if_pos hex, if_pos]
          obtain ⟨r', hr', h⟩ := hex; exact ⟨r', by omega, h⟩
        · rw [if_neg hex, if_neg]
          rintro ⟨r', hr', h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with h' | h'
          · exact hex ⟨r', h', h⟩
          · rw [h'] at h; exact h hc
      · rw [if_neg hc, if_pos]
        exact ⟨r, by omega, hc⟩
  · rintro u ⟨sT, ⟨yi, ym, yr, yo, yd, yp, -, y307, y308⟩, rfl⟩
    exact ⟨yi, ym, yr, yo, yd, yp, y307, y308⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma restI13_noLoop : restI13.NoLoop := by
  simp [restI13, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma restI13_steps (s : MState) : restI13.steps s ≤ 20 :=
  (Stmt2.steps_le_msteps _ s).trans (by simp [restI13, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma restI13_fin (s : MState) :
    let u := restI13.fin s
    let f : ℝ := if s.core.ptrs 307 ≤ s.core.ptrs 10 then 0 else if s.core.ptrs 308 ≤ s.core.ptrs 10 then 0 else 2
    u.intMem = s.intMem ∧ u.output = s.output ∧ u.durations = s.durations ∧
    (∀ q, q ≠ 300 → q ≠ 301 → q ≠ 302 → q ≠ 305 → u.core.ptrs q = s.core.ptrs q) ∧
    u.core.ptrs 300 = s.core.ptrs 300 + s.core.ptrs 18 ∧ u.core.ptrs 301 = s.core.ptrs 301 - 3 ∧
    u.core.ptrs 302 = s.core.ptrs 302 + 1 ∧
    (∀ q, q ≠ 309 → u.core.regs q = s.core.regs q) ∧
    u.core.mem = Function.update (Function.update (Function.update (Function.update (Function.update s.core.mem
      (s.core.ptrs 301) f) (s.core.ptrs 301 - 1) (s.core.regs 310)) (s.core.ptrs 301 - 2) (s.core.regs 310))
      (s.core.ptrs 300 + s.core.ptrs 18 - 2) (s.core.regs 310))
      (s.core.ptrs 300 + s.core.ptrs 18 - 1) (s.core.regs 310) := by
  intro u f
  simp only [u, restI13, sq, Stmt2.fin]
  by_cases h1 : s.core.ptrs 307 ≤ s.core.ptrs 10 <;>
  by_cases h2 : s.core.ptrs 308 ≤ s.core.ptrs 10 <;>
  simp [Stmt2.fin, Function.update_apply, h1, h2, f, sub_sub] <;> norm_num <;>
  (refine ⟨fun q a b c d => by split_ifs <;> simp_all, fun q a b => absurd b a, ?_⟩
   rw [show s.core.ptrs 300 + s.core.ptrs 18 - 2 + 1 = s.core.ptrs 300 + s.core.ptrs 18 - 1 by ring])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma initBody13_eq' : initBody13 = .seq (.ins (.integerLoad 304 300)) (.seq (.ins (.core (.pset 307 1)))
    (.seq (.ins (.core (.pset 308 0))) (.seq (.ins (.core (.pset 303 0)))
    (.seq (.loop 304 303 letBody13) restI13)))) := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma INIT13_eq : INIT13 = .seq (.ins (.core (.pcopy 300 12))) (.seq (.ins (.core (.pinc 300)))
    (.seq (.ins (.core (.pset 301 (-2)))) (.seq (.ins (.core (.pset 302 0))) (.seq (.ins (.core (.const 310 0)))
    (.seq (.ins (.core (.const 311 2))) (.seq (.loop 14 302 initBody13) sufI13)))))) := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma sufI13_noLoop : sufI13.NoLoop := by
  simp [sufI13, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma sufI13_steps (s : MState) : sufI13.steps s ≤ 5 :=
  (Stmt2.steps_le_msteps _ s).trans (by simp [sufI13, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma sufI13_fin (s : MState) :
    let u := sufI13.fin s
    u.intMem = Function.update s.intMem (-1) 0 ∧ u.output = s.output ∧ u.durations = s.durations ∧
    (∀ q, q ≠ 305 → q ≠ 309 → u.core.ptrs q = s.core.ptrs q) ∧
    u.core.mem = Function.update s.core.mem (-1) (1 / 4) := by
  intro u
  simp only [u, sufI13, sq, Stmt2.fin]
  simp [Stmt2.fin, Function.update_apply]
  intro q a b; split_ifs <;> simp_all
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma pre4_facts (y : MState) :
    let s := pre4 y
    s.intMem = y.intMem ∧ s.core.mem = y.core.mem ∧ s.core.regs = y.core.regs ∧ s.output = y.output ∧
    s.durations = y.durations ∧
    (∀ q, q ≠ 303 → q ≠ 304 → q ≠ 307 → q ≠ 308 → s.core.ptrs q = y.core.ptrs q) ∧
    s.core.ptrs 304 = y.intMem (y.core.ptrs 300) ∧ s.core.ptrs 303 = 0 ∧ s.core.ptrs 307 = 1 ∧
    s.core.ptrs 308 = 0 := by
  intro s
  simp [s, pre4, Function.update_apply]
  intro q a b c d; simp [a, b, c, d]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma pre6_facts (x : MState) :
    let s := pre6 x
    s.intMem = x.intMem ∧ s.core.mem = x.core.mem ∧ s.output = x.output ∧ s.durations = x.durations ∧
    (∀ q, q < 300 → s.core.ptrs q = x.core.ptrs q) ∧ s.core.ptrs 300 = x.core.ptrs 12 + 1 ∧
    s.core.ptrs 301 = -2 ∧ s.core.ptrs 302 = 0 ∧ s.core.regs 310 = 0 := by
  intro s
  simp [s, pre6, Function.update_apply]
  intro q hq
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma recA_mono (k : ℕ) (p : ℤ) (i j : ℕ) (h : i < j) : recA k p i + 3 * k + 3 ≤ recA k p j := by
  unfold recA
  have : (i : ℤ) + 1 ≤ j := by exact_mod_cast h
  nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
open Classical in
theorem initBody13_run (k K : ℕ) (x : MState) (p : ℤ) (hp : 36 ≤ p)
    (h18 : x.core.ptrs 18 = 3 * k + 3) (h46 : x.core.ptrs 46 = k) (h10 : x.core.ptrs 10 = 0)
    (hs : ∀ jr < K, 0 ≤ x.intMem (recA k p jr) ∧ x.intMem (recA k p jr) ≤ k + 1)
    (jr : ℕ) (hjr : jr < K) (y : MState) (hy : InvI k x p jr y) :
    Runs initBody13 (tick y) (fun s1 => InvI k x p (jr + 1) (tick s1)) (25 + (k + 1) * 15) := by
  obtain ⟨yi, yo, yd, yp, y300, y301, y302, y310, ymem, yfr⟩ := hy
  obtain ⟨hS0, hS1⟩ := hs jr hjr
  set S := x.intMem (recA k p jr) with hSdef
  set N := S.toNat with hNdef
  have hNS : (N : ℤ) = S := Int.toNat_of_nonneg hS0
  have hNk : N ≤ k + 1 := by omega
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := pre4_facts (tick y)
  rw [initBody13_eq']
  refine Runs.ins_pred (i := .integerLoad 304 300) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 307 1)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 308 0)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 303 0)) trivial ?_ (by omega)
  show Runs _ (pre4 (tick y)) _ _
  have hNk' : N * (13 + 2) ≤ (k + 1) * 15 := by nlinarith
  refine Runs.seq_pred (letLoop_run k (pre4 (tick y)) (recA k p jr) N ?_ ?_ ?_ ?_ c8 c9 c10) ?_ (by omega)
  · rw [c6 300 (by decide) (by decide) (by decide) (by decide), tick_ptrs, y300]
  · rw [c6 46 (by decide) (by decide) (by decide) (by decide), tick_ptrs, yp 46 (by decide), h46]
  · rw [c6 10 (by decide) (by decide) (by decide) (by decide), tick_ptrs, yp 10 (by decide), h10]
  · rw [c7, tick_intMem, tick_ptrs, y300, yi, hNS]
  rintro s' ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩
  refine Runs.of_fin restI13_noLoop ?_ ((restI13_steps _).trans (by omega))
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := restI13_fin s'
  have f300 : s'.core.ptrs 300 = recA k p jr := by
    rw [d6 300 (by decide) (by decide) (by decide) (by decide) (by decide),
      c6 300 (by decide) (by decide) (by decide) (by decide), tick_ptrs, y300]
  have f18 : s'.core.ptrs 18 = 3 * k + 3 := by
    rw [d6 18 (by decide) (by decide) (by decide) (by decide) (by decide),
      c6 18 (by decide) (by decide) (by decide) (by decide), tick_ptrs, yp 18 (by decide), h18]
  have f301 : s'.core.ptrs 301 = bkA jr := by
    rw [d6 301 (by decide) (by decide) (by decide) (by decide) (by decide),
      c6 301 (by decide) (by decide) (by decide) (by decide), tick_ptrs, y301]
  have f302 : s'.core.ptrs 302 = jr := by
    rw [d6 302 (by decide) (by decide) (by decide) (by decide) (by decide),
      c6 302 (by decide) (by decide) (by decide) (by decide), tick_ptrs, y302]
  have f10 : s'.core.ptrs 10 = 0 := by
    rw [d6 10 (by decide) (by decide) (by decide) (by decide) (by decide),
      c6 10 (by decide) (by decide) (by decide) (by decide), tick_ptrs, yp 10 (by decide), h10]
  have f310 : s'.core.regs 310 = 0 := by rw [d3, c3, tick_regs, y310]
  have fim : (pre4 (tick y)).intMem = x.intMem := by rw [c1, tick_intMem, yi]
  rw [fim] at d7 d8
  have hfac : (if s'.core.ptrs 307 ≤ s'.core.ptrs 10 then (0 : ℝ) else
      if s'.core.ptrs 308 ≤ s'.core.ptrs 10 then 0 else 2) = facM k x.intMem (recA k p jr) := by
    rw [f10, d7, d8]
    unfold facM
    rw [← hSdef, ← hNS]
    simp only [Nat.cast_lt]
    by_cases hA : ∀ r : ℕ, r < N → x.intMem (recA k p jr + 1 + 2 * k + r) ≤ 0 <;>
    by_cases hB : ∃ r : ℕ, r < N ∧ ¬ x.intMem (recA k p jr + 1 + k + r) ≤ 0 <;>
    simp only [hA, hB, if_true, if_false] <;> norm_num <;> simp_all
  have hmem : (restI13.fin s').core.mem = Function.update (Function.update (Function.update
      (Function.update (Function.update y.core.mem (bkA jr) (facM k x.intMem (recA k p jr)))
      (bkA jr - 1) 0) (bkA jr - 2) 0) (recA k p jr + 3 * k + 1) 0) (recA k p jr + 3 * k + 2) 0 := by
    rw [e9, hfac, f301, f300, f18, f310, d2, c2, tick_mem]
    congr 2 <;> ring
  have dis := fun i => recA_mono k p i jr
  have pj := p_lt_recA (k := k) p jr
  have pi := fun i => p_lt_recA (k := k) p i
  refine ⟨?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun z hz => ?_⟩
  · rw [tick_intMem, e1, d1, c1, tick_intMem, yi]
  · rw [tick_output, e2, d4, c4, tick_output, yo]
  · rw [tick_durations, e3, d5, c5, tick_durations, yd]
  · rw [tick_ptrs, e4 q (by omega) (by omega) (by omega) (by omega),
      d6 q (by omega) (by omega) (by omega) (by omega) (by omega),
      c6 q (by omega) (by omega) (by omega) (by omega), tick_ptrs, yp q hq]
  · rw [tick_ptrs, e5, f300, f18]; unfold recA; push_cast; ring
  · rw [tick_ptrs, e6, f301]; unfold bkA; push_cast; ring
  · rw [tick_ptrs, e7, f302]; push_cast; ring
  · rw [tick_regs, e8 310 (by decide), f310]
  · rw [tick_mem, hmem]
    have hb := ymem
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have d := dis i hi
      have pii := pi i
      obtain ⟨m1, m2, m3, m4, m5⟩ := ymem i hi
      simp only [bkA] at *
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Function.update_apply] <;>
        (repeat rw [if_neg (by omega)]) <;> assumption
    · simp only [bkA] at *
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Function.update_apply] <;>
        (repeat rw [if_neg (by omega)]) <;> simp
  · rw [tick_mem, hmem]
    have hj := hz jr (by omega)
    have hlt : ∀ i < jr, z ≠ bkA i ∧ z ≠ bkA i - 1 ∧ z ≠ bkA i - 2 ∧
        z ≠ recA k p i + 3 * k + 1 ∧ z ≠ recA k p i + 3 * k + 2 := fun i hi => hz i (by omega)
    obtain ⟨n1, n2, n3, n4, n5⟩ := hj
    simp only [Function.update_apply, if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5]
    exact yfr z hlt
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
theorem INIT13_run_le (k K : ℕ) (x : MState) (p : ℤ) (h12 : x.core.ptrs 12 = p) (hp : 36 ≤ p)
    (h14 : x.core.ptrs 14 = K) (h18 : x.core.ptrs 18 = 3 * k + 3) (h46 : x.core.ptrs 46 = k)
    (h10 : x.core.ptrs 10 = 0)
    (hs : ∀ jr < K, 0 ≤ x.intMem (recA k p jr) ∧ x.intMem (recA k p jr) ≤ k + 1)
    (c : ℕ) (hc : 12 + K * (27 + (k + 1) * 15) ≤ c) :
    Runs INIT13 x (fun u =>
      u.intMem = Function.update x.intMem (-1) 0 ∧ u.output = x.output ∧ u.durations = x.durations ∧
      (∀ q, q < 300 → u.core.ptrs q = x.core.ptrs q) ∧
      u.core.mem (-1) = 1 / 4 ∧
      (∀ jr < K, u.core.mem (bkA jr) = facM k x.intMem (recA k p jr) ∧ u.core.mem (bkA jr - 1) = 0 ∧
        u.core.mem (bkA jr - 2) = 0 ∧ u.core.mem (recA k p jr + 3 * k + 1) = 0 ∧
        u.core.mem (recA k p jr + 3 * k + 2) = 0) ∧
      (∀ z, z ≠ -1 → (∀ jr < K, z ≠ bkA jr ∧ z ≠ bkA jr - 1 ∧ z ≠ bkA jr - 2 ∧
          z ≠ recA k p jr + 3 * k + 1 ∧ z ≠ recA k p jr + 3 * k + 2) → u.core.mem z = x.core.mem z))
      c := by
  have eK : K * (25 + (k + 1) * 15 + 2) = K * (27 + (k + 1) * 15) := by ring
  rw [INIT13_eq]
  refine Runs.ins_pred (i := .core (.pcopy 300 12)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pinc 300)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 301 (-2))) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 302 0)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.const 310 0)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.const 311 2)) trivial ?_ (by omega)
  show Runs _ (pre6 x) _ _
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := pre6_facts x
  refine Runs.seq_pred (Runs.forLoop (x := 14) (y := 302) (InvI k x p) K (25 + (k + 1) * 15)
    (fun j s hI => ⟨by rw [hI.2.2.2.1 14 (by decide), h14], hI.2.2.2.2.2.2.1⟩)
    (fun j hj s hI => initBody13_run k K x p hp h18 h46 h10 hs j hj s hI) (pre6 x) ?_) ?_ (by omega)
  · refine ⟨a1, a3, a4, a5, by rw [a6, h12]; unfold recA; simp, by rw [a7]; unfold bkA; simp, by rw [a8]; simp,
      a9, fun i hi => absurd hi (Nat.not_lt_zero _), fun z _ => by rw [a2]⟩
  rintro s' ⟨sT, ⟨yi, yo, yd, yp, -, -, -, -, ymem, yfr⟩, rfl⟩
  refine Runs.of_fin sufI13_noLoop ?_ ((sufI13_steps _).trans (by omega))
  obtain ⟨e1, e2, e3, e4, e5⟩ := sufI13_fin (tick sT)
  refine ⟨by rw [e1, tick_intMem, yi], by rw [e2, tick_output, yo], by rw [e3, tick_durations, yd],
    fun q hq => by rw [e4 q (by omega) (by omega), tick_ptrs, yp q hq], by rw [e5]; simp,
    fun jr hjr => ?_, fun z hz1 hz => ?_⟩
  · have pj := p_lt_recA (k := k) p jr
    obtain ⟨m1, m2, m3, m4, m5⟩ := ymem jr hjr
    rw [e5, tick_mem]
    simp only [bkA] at *
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [Function.update_apply, if_neg (by omega)] <;> assumption
  · rw [e5, tick_mem, Function.update_apply, if_neg hz1]
    exact yfr z hz
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
theorem _root_.solution :
    ∀ (k K : ℕ) (x : MState) (p : ℤ) (h12 : x.core.ptrs 12 = p) (hp : 36 ≤ p)
    (h14 : x.core.ptrs 14 = K) (h18 : x.core.ptrs 18 = 3 * k + 3) (h46 : x.core.ptrs 46 = k)
    (h10 : x.core.ptrs 10 = 0)
    (hs : ∀ jr < K, 0 ≤ x.intMem (recA k p jr) ∧ x.intMem (recA k p jr) ≤ k + 1)
    (c : ℕ) (hc : 12 + K * (27 + (k + 1) * 15) ≤ c),
    Runs INIT13 x (fun u =>
      u.intMem = Function.update x.intMem (-1) 0 ∧ u.output = x.output ∧ u.durations = x.durations ∧
      (∀ q, q < 300 → u.core.ptrs q = x.core.ptrs q) ∧
      u.core.mem (-1) = 1 / 4 ∧
      (∀ jr < K, u.core.mem (bkA jr) = facM k x.intMem (recA k p jr) ∧ u.core.mem (bkA jr - 1) = 0 ∧
        u.core.mem (bkA jr - 2) = 0 ∧ u.core.mem (recA k p jr + 3 * k + 1) = 0 ∧
        u.core.mem (recA k p jr + 3 * k + 2) = 0) ∧
      (∀ z, z ≠ -1 → (∀ jr < K, z ≠ bkA jr ∧ z ≠ bkA jr - 1 ∧ z ≠ bkA jr - 2 ∧
          z ≠ recA k p jr + 3 * k + 1 ∧ z ≠ recA k p jr + 3 * k + 2) → u.core.mem z = x.core.mem z))
      c :=
  @LindbladStructLearn.Mach.B.INIT13_run_le
end LindbladStructLearn.Mach.B
