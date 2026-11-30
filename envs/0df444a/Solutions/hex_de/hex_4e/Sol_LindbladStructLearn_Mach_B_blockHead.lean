-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.blockHead
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:15:06.103588+00:00
-- url     : https://prove2.me/submissions/12d96533-1826-4e06-ac1b-fab874714c49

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
lemma phexp_le (a b : Fin 4) : phexp a b ≤ 3 := by
  unfold phexp; split_ifs <;> norm_num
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma tbl_fin (d x y base : ℕ) (s : MState) (hd : d ≠ 175) :
    (tbl d x y base).fin s = ains (.integerLoad d 175) (ains (.pointerAdd 175 175 base)
      (ains (.pointerAdd 175 175 y) (ains (.pointerAdd 175 175 175) (ains (.pointerAdd 175 x x) s)))) := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma tbl_val (d x y base : ℕ) (s : MState) (hd : d ≠ 175) (hx : x ≠ 175) (hy : y ≠ 175) (hb : base ≠ 175) :
    let t := (tbl d x y base).fin s
    t.intMem = s.intMem ∧ t.core.mem = s.core.mem ∧ t.core.regs = s.core.regs ∧ t.output = s.output ∧
    t.durations = s.durations ∧
    t.core.ptrs = Function.update (Function.update s.core.ptrs 175
      (s.core.ptrs base + 4 * s.core.ptrs x + s.core.ptrs y)) d
      (s.intMem (s.core.ptrs base + 4 * s.core.ptrs x + s.core.ptrs y)) ∧
    (tbl d x y base).steps s = 5 := by
  intro t
  simp only [t, tbl_fin d x y base s hd]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, by simp [tbl, sq, Stmt2.steps]⟩
  simp only [ains_iload, ains_padd, Function.update_apply, ↓reduceIte, if_neg hx, if_neg hy, if_neg hb]
  funext q
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | (simp_all; ring_nf) | omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma red1_fin (e : ℕ) (s : MState) (he : e ≠ 47) (he0 : e ≠ 0) (h47 : s.core.ptrs 47 = 4) :
    let t := (Stmt2.ite 47 e (psb e e 47) skp).fin s
    t.intMem = s.intMem ∧ t.core.mem = s.core.mem ∧ t.core.regs = s.core.regs ∧ t.output = s.output ∧
    t.durations = s.durations ∧
    t.core.ptrs = Function.update s.core.ptrs e (if 4 ≤ s.core.ptrs e then s.core.ptrs e - 4 else s.core.ptrs e) := by
  intro t
  by_cases h : 4 ≤ s.core.ptrs e
  · have c : s.core.ptrs 47 ≤ s.core.ptrs e := by rw [h47]; exact h
    simp only [t, Stmt2.fin, if_pos c, psb, ains_psub, tick_eq]
    refine ⟨by trivial, by trivial, by trivial, by trivial, by trivial, ?_⟩
    rw [if_pos h, h47]
  · have c : ¬ s.core.ptrs 47 ≤ s.core.ptrs e := by rw [h47]; exact h
    simp only [t, Stmt2.fin, if_neg c, skp, pcp, ains_pcopy, tick_eq, Function.update_eq_self]
    refine ⟨by trivial, by trivial, by trivial, by trivial, by trivial, ?_⟩
    rw [if_neg h, Function.update_eq_self]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma red4_fin (e : ℕ) (s : MState) (he : e ≠ 47) (he0 : e ≠ 0) (h47 : s.core.ptrs 47 = 4)
    (h0 : 0 ≤ s.core.ptrs e) (h16 : s.core.ptrs e < 16) :
    let t := (red4 e).fin s
    t.intMem = s.intMem ∧ t.core.mem = s.core.mem ∧ t.core.regs = s.core.regs ∧ t.output = s.output ∧
    t.durations = s.durations ∧ t.core.ptrs = Function.update s.core.ptrs e (s.core.ptrs e % 4) ∧
    (red4 e).steps s ≤ 9 := by
  intro t
  have hs : (red4 e).steps s ≤ 9 := (Stmt2.steps_le_msteps _ _).trans (by simp [red4, sq, Stmt2.msteps])
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := red1_fin e s he he0 h47
  set s1 := (Stmt2.ite 47 e (psb e e 47) skp).fin s
  have s1_47 : s1.core.ptrs 47 = 4 := by rw [a6, Function.update_apply, if_neg (Ne.symm he), h47]
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := red1_fin e s1 he he0 s1_47
  set s2 := (Stmt2.ite 47 e (psb e e 47) skp).fin s1
  have s2_47 : s2.core.ptrs 47 = 4 := by rw [b6, Function.update_apply, if_neg (Ne.symm he), s1_47]
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := red1_fin e s2 he he0 s2_47
  have ht : t = (Stmt2.ite 47 e (psb e e 47) skp).fin s2 := rfl
  rw [ht]
  refine ⟨c1.trans (b1.trans a1), c2.trans (b2.trans a2), c3.trans (b3.trans a3), c4.trans (b4.trans a4),
    c5.trans (b5.trans a5), ?_, hs⟩
  rw [c6, b6, a6]
  funext q
  simp only [Function.update_apply]
  split_ifs <;> subst_vars <;> omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma ipv_eq (e : ℤ) (h0 : 0 ≤ e) (h3 : e ≤ 3) :
    ((ipv e).1 : ℂ) + (ipv e).2 * Complex.I = Complex.I ^ e.toNat := by
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega) with h | h | h | h <;> subst h <;>
    simp [ipv, pow_two, pow_three]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma ipow_fin (e a b : ℕ) (s : MState) (hab : a ≠ b) (h10 : s.core.ptrs 10 = 0) (h11 : s.core.ptrs 11 = 1)
    (h45 : s.core.ptrs 45 = 2) :
    let t := (ipow e a b).fin s
    t.intMem = s.intMem ∧ t.core.mem = s.core.mem ∧ t.core.ptrs = s.core.ptrs ∧ t.output = s.output ∧
    t.durations = s.durations ∧
    t.core.regs = Function.update (Function.update s.core.regs a (ipv (s.core.ptrs e)).1) b
      (ipv (s.core.ptrs e)).2 ∧ (ipow e a b).steps s ≤ 9 := by
  intro t
  have hs : (ipow e a b).steps s ≤ 9 := (Stmt2.steps_le_msteps _ _).trans (by simp [ipow, sq, Stmt2.msteps])
  by_cases c0 : s.core.ptrs e ≤ 0
  · have c : s.core.ptrs e ≤ s.core.ptrs 10 := by rw [h10]; exact c0
    simp only [t, ipow, Stmt2.fin, if_pos c, sq, rcn, ains_const, tick_eq]
    exact ⟨by trivial, by trivial, by trivial, by trivial, by trivial, by simp [ipv, c0], hs⟩
  by_cases c1 : s.core.ptrs e ≤ 1
  · have c : ¬ s.core.ptrs e ≤ s.core.ptrs 10 := by rw [h10]; exact c0
    have c' : s.core.ptrs e ≤ s.core.ptrs 11 := by rw [h11]; exact c1
    simp only [t, ipow, Stmt2.fin, if_neg c, tick_eq]
    simp only [if_pos c', sq, Stmt2.fin, rcn, ains_const, tick_eq]
    exact ⟨by trivial, by trivial, by trivial, by trivial, by trivial, by simp [ipv, c0, c1], hs⟩
  by_cases c2 : s.core.ptrs e ≤ 2
  · have c : ¬ s.core.ptrs e ≤ s.core.ptrs 10 := by rw [h10]; exact c0
    have c' : ¬ s.core.ptrs e ≤ s.core.ptrs 11 := by rw [h11]; exact c1
    have c'' : s.core.ptrs e ≤ s.core.ptrs 45 := by rw [h45]; exact c2
    simp only [t, ipow, Stmt2.fin, if_neg c, tick_eq]
    simp only [if_neg c', tick_eq, if_pos c'', sq, Stmt2.fin, rcn, ains_const]
    exact ⟨by trivial, by trivial, by trivial, by trivial, by trivial, by simp [ipv, c0, c1, c2], hs⟩
  · have c : ¬ s.core.ptrs e ≤ s.core.ptrs 10 := by rw [h10]; exact c0
    have c' : ¬ s.core.ptrs e ≤ s.core.ptrs 11 := by rw [h11]; exact c1
    have c'' : ¬ s.core.ptrs e ≤ s.core.ptrs 45 := by rw [h45]; exact c2
    simp only [t, ipow, Stmt2.fin, if_neg c, tick_eq]
    simp only [if_neg c', tick_eq, if_neg c'', sq, Stmt2.fin, rcn, ains_const]
    exact ⟨by trivial, by trivial, by trivial, by trivial, by trivial, by simp [ipv, c0, c1, c2], hs⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma addE_fin (e v : ℕ) (s : MState) (he : e ≠ 47) (he0 : e ≠ 0) (hev : e ≠ v) (h47 : s.core.ptrs 47 = 4)
    (h0 : 0 ≤ s.core.ptrs e + s.core.ptrs v) (h16 : s.core.ptrs e + s.core.ptrs v < 16) :
    let t := (addE e v).fin s
    t.intMem = s.intMem ∧ t.core.mem = s.core.mem ∧ t.core.regs = s.core.regs ∧ t.output = s.output ∧
    t.durations = s.durations ∧
    t.core.ptrs = Function.update s.core.ptrs e ((s.core.ptrs e + s.core.ptrs v) % 4) ∧ (addE e v).steps s ≤ 10 := by
  intro t
  set s1 := ains (.pointerAdd e e v) s with hs1
  have h1e : s1.core.ptrs e = s.core.ptrs e + s.core.ptrs v := by simp [hs1]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := red4_fin e s1 he he0 (by simp [hs1, Function.update_apply, Ne.symm he, h47])
    (by rw [h1e]; exact h0) (by rw [h1e]; exact h16)
  have ht : t = (red4 e).fin s1 := rfl
  have hst : (addE e v).steps s = 1 + (red4 e).steps s1 := rfl
  rw [ht]
  refine ⟨a1, a2, a3, a4, a5, ?_, by rw [hst]; omega⟩
  rw [a6, h1e]; simp [hs1]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma tbl_noLoop (d x y base : ℕ) : (tbl d x y base).NoLoop := by simp [tbl, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma addE_noLoop (e v : ℕ) : (addE e v).NoLoop := by simp [addE, red4, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma tab_mul (im : ℤ → ℤ) (h : Tab im) (x y : Fin 4) :
    im (4 + 4 * (x : ℤ) + (y : ℤ)) = ((letterMul x y : ℕ) : ℤ) := by
  have := (h x y).1; push_cast at this; exact this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma tab_ph (im : ℤ → ℤ) (h : Tab im) (x y : Fin 4) :
    im (20 + 4 * (x : ℤ) + (y : ℤ)) = (phexp x y : ℤ) := by
  have := (h x y).2; push_cast at this; exact this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma phexp_le (x y : Fin 4) : phexp x y ≤ 3 := by
  unfold phexp; split_ifs <;> omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 16000000 in
lemma initBody_run (k : ℕ) (y : MState) (hT : TabE k y) (a b R : Fin 4)
    (ha : y.intMem (y.core.ptrs 173 + k) = a) (hb : y.intMem (y.core.ptrs 173 + k + k) = b)
    (hR : y.intMem (y.core.ptrs 165 + y.intMem (y.core.ptrs 173)) = R)
    (he0 : 0 ≤ y.core.ptrs 168) (he3 : y.core.ptrs 168 ≤ 3) :
    Runs initBody y (fun t => t.core.mem = y.core.mem ∧ t.core.regs = y.core.regs ∧ t.output = y.output ∧
      t.durations = y.durations ∧ (∀ q, q ∉ initScr → t.core.ptrs q = y.core.ptrs q) ∧
      t.intMem = Function.update (Function.update (Function.update y.intMem
        (y.core.ptrs 72 + y.intMem (y.core.ptrs 173)) (letterMul (letterMul b R) a : ℕ))
        (y.core.ptrs 73 + y.intMem (y.core.ptrs 173)) 1) (y.core.ptrs 133 + y.core.ptrs 167)
        (y.intMem (y.core.ptrs 173)) ∧
      t.core.ptrs 168 = (y.core.ptrs 168 + phexp b R + phexp (letterMul b R) a) % 4 ∧
      t.core.ptrs 167 = y.core.ptrs 167 + 1 ∧ t.core.ptrs 172 = y.core.ptrs 172 + 1 ∧
      t.core.ptrs 173 = y.core.ptrs 173 + 1) 70 := by
  have hNL : initBody.NoLoop := by simp [initBody, sq, Stmt2.NoLoop, Plain, tbl_noLoop, addE_noLoop]
  refine Runs.of_fin hNL ?_ ((Stmt2.steps_le_msteps _ _).trans (by simp [initBody, tbl, addE, red4, sq,
    Stmt2.msteps]))
  set i := y.intMem (y.core.ptrs 173) with hi
  set s7 := ains (.integerLoad 179 174) (ains (.pointerAdd 174 165 176) (ains (.integerLoad 178 174)
    (ains (.pointerAdd 174 174 46) (ains (.integerLoad 177 174) (ains (.pointerAdd 174 173 46)
    (ains (.integerLoad 176 173) y)))))) with hs7
  have s7i : s7.intMem = y.intMem := rfl
  have s7p : ∀ q, q < 174 ∨ 179 < q → s7.core.ptrs q = y.core.ptrs q := by
    intro q hq; simp only [hs7, ains_iload, ains_padd, Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
  have s7_176 : s7.core.ptrs 176 = i := by simp [hs7, Function.update_apply]; rfl
  have s7_177 : s7.core.ptrs 177 = a := by simp [hs7, Function.update_apply, hT.p46, ha]
  have s7_178 : s7.core.ptrs 178 = b := by simp [hs7, Function.update_apply, hT.p46, hb]
  have s7_179 : s7.core.ptrs 179 = R := by
    simp only [hs7, ains_iload, ains_padd, Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]; exact hR
  obtain ⟨u1i, u1m, u1r, u1o, u1d, u1p, -⟩ := tbl_val 180 178 179 170 s7 (by decide) (by decide) (by decide)
    (by decide)
  set s8 := (tbl 180 178 179 170).fin s7 with hs8
  have s8_180 : s8.core.ptrs 180 = letterMul b R := by
    rw [u1p]; simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]
    rw [s7_178, s7_179, s7p 170 (by omega), hT.p170, s7i, tab_mul _ hT.tab]
  have s8p : ∀ q, q ≠ 175 → q ≠ 180 → s8.core.ptrs q = s7.core.ptrs q := by
    intro q h1 h2; rw [u1p]; simp [Function.update_apply, h1, h2]
  obtain ⟨u2i, u2m, u2r, u2o, u2d, u2p, -⟩ := tbl_val 181 180 177 170 s8 (by decide) (by decide) (by decide)
    (by decide)
  set s9 := (tbl 181 180 177 170).fin s8 with hs9
  have s9p : ∀ q, q ≠ 175 → q ≠ 181 → s9.core.ptrs q = s8.core.ptrs q := by
    intro q h1 h2; rw [u2p]; simp [Function.update_apply, h1, h2]
  have s9_181 : s9.core.ptrs 181 = letterMul (letterMul b R) a := by
    rw [u2p]; simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]
    rw [s8_180, s8p 177 (by decide) (by decide), s7_177, s8p 170 (by decide) (by decide), s7p 170 (by omega),
      hT.p170, u1i, s7i, tab_mul _ hT.tab]
  obtain ⟨u3i, u3m, u3r, u3o, u3d, u3p, -⟩ := tbl_val 182 178 179 171 s9 (by decide) (by decide) (by decide)
    (by decide)
  set s10 := (tbl 182 178 179 171).fin s9 with hs10
  have s10_182 : s10.core.ptrs 182 = phexp b R := by
    rw [u3p]; simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]
    rw [s9p 178 (by decide) (by decide), s8p 178 (by decide) (by decide), s7_178, s9p 179 (by decide) (by decide),
      s8p 179 (by decide) (by decide), s7_179, s9p 171 (by decide) (by decide), s8p 171 (by decide) (by decide),
      s7p 171 (by omega), hT.p171, u2i, u1i, s7i, tab_ph _ hT.tab]
  have s10p : ∀ q, q ≠ 175 → q ≠ 180 → q ≠ 181 → q ≠ 182 → s10.core.ptrs q = s7.core.ptrs q := by
    intro q h1 h2 h3 h4; rw [u3p]; simp [Function.update_apply, h1, h4]; rw [s9p q h1 h3, s8p q h1 h2]
  have s10_168 : s10.core.ptrs 168 = y.core.ptrs 168 := by
    rw [s10p 168 (by decide) (by decide) (by decide) (by decide), s7p 168 (by omega)]
  have hpb := phexp_le b R
  have hpa := phexp_le (letterMul b R) a
  obtain ⟨v1i, v1m, v1r, v1o, v1d, v1p, -⟩ := addE_fin 168 182 s10 (by decide) (by decide) (by decide)
    (by rw [s10p 47 (by decide) (by decide) (by decide) (by decide), s7p 47 (by omega), hT.p47])
    (by rw [s10_168, s10_182]; omega) (by rw [s10_168, s10_182]; omega)
  set s11 := (addE 168 182).fin s10 with hs11
  obtain ⟨u4i, u4m, u4r, u4o, u4d, u4p, -⟩ := tbl_val 182 180 177 171 s11 (by decide) (by decide) (by decide)
    (by decide)
  set s12 := (tbl 182 180 177 171).fin s11 with hs12
  have s11p : ∀ q, q ≠ 168 → s11.core.ptrs q = s10.core.ptrs q := by
    intro q h; rw [v1p]; simp [Function.update_apply, h]
  have s12_182 : s12.core.ptrs 182 = phexp (letterMul b R) a := by
    rw [u4p]; simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]
    rw [s11p 180 (by decide), u3p, s11p 177 (by decide), u3p, s11p 171 (by decide), u3p]
    simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]
    rw [s9p 180 (by decide) (by decide), s8_180, s9p 177 (by decide) (by decide), s8p 177 (by decide) (by decide),
      s7_177, s9p 171 (by decide) (by decide), s8p 171 (by decide) (by decide), s7p 171 (by omega), hT.p171,
      v1i, u3i, u2i, u1i, s7i, tab_ph _ hT.tab]
  have s12_168 : s12.core.ptrs 168 = (y.core.ptrs 168 + phexp b R) % 4 := by
    rw [u4p]; simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]; rw [v1p]
    simp [s10_168, s10_182]
  obtain ⟨v2i, v2m, v2r, v2o, v2d, v2p, -⟩ := addE_fin 168 182 s12 (by decide) (by decide) (by decide)
    (by rw [u4p]; simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]
        rw [s11p 47 (by decide), s10p 47 (by decide) (by decide) (by decide) (by decide), s7p 47 (by omega), hT.p47])
    (by rw [s12_168, s12_182]; omega) (by rw [s12_168, s12_182]; omega)
  set s13 := (addE 168 182).fin s12 with hs13
  have e : initBody.fin y = (pin 172).fin ((pin 173).fin ((pin 167).fin ((ist 174 176).fin ((pad 174 133 167).fin
      ((ist 174 11).fin ((pad 174 73 176).fin ((ist 174 181).fin ((pad 174 72 176).fin s13)))))))) := rfl
  rw [e]
  have s13p : ∀ q, q ≠ 168 → q ≠ 175 → q ≠ 182 → s13.core.ptrs q = s11.core.ptrs q := by
    intro q h1 h2 h3; rw [v2p]; simp only [Function.update_apply, if_neg h1]; rw [u4p]
    simp [Function.update_apply, h2, h3]
  have s13y : ∀ q, q < 168 ∨ (168 < q ∧ q < 174) ∨ 182 < q → s13.core.ptrs q = y.core.ptrs q := by
    intro q hq
    rw [s13p q (by omega) (by omega) (by omega), s11p q (by omega), s10p q (by omega) (by omega) (by omega)
      (by omega), s7p q (by omega)]
  have s13_181 : s13.core.ptrs 181 = letterMul (letterMul b R) a := by
    rw [s13p 181 (by decide) (by decide) (by decide), s11p 181 (by decide), u3p]
    simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]; exact s9_181
  have s13_176 : s13.core.ptrs 176 = i := by
    rw [s13p 176 (by decide) (by decide) (by decide), s11p 176 (by decide), s10p 176 (by decide) (by decide)
      (by decide) (by decide), s7_176]
  have s13_168 : s13.core.ptrs 168 = (y.core.ptrs 168 + phexp b R + phexp (letterMul b R) a) % 4 := by
    rw [v2p]; simp only [Function.update_apply, ↓reduceIte]; rw [s12_168, s12_182]; omega
  have s13i : s13.intMem = y.intMem := by rw [v2i, u4i, v1i, u3i, u2i, u1i, s7i]
  have s13m : s13.core.mem = y.core.mem := by rw [v2m, u4m, v1m, u3m, u2m, u1m]; rfl
  have s13r : s13.core.regs = y.core.regs := by rw [v2r, u4r, v1r, u3r, u2r, u1r]; rfl
  have s13o : s13.output = y.output := by rw [v2o, u4o, v1o, u3o, u2o, u1o]; rfl
  have s13d : s13.durations = y.durations := by rw [v2d, u4d, v1d, u3d, u2d, u1d]; rfl
  simp only [pin, pad, ist, Stmt2.fin, ains_pinc, ains_padd, ains_istore]
  refine ⟨s13m, s13r, s13o, s13d, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [initScr, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), s13y q (by omega)]
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]
    rw [s13i, s13y 72 (by omega), s13y 73 (by omega), s13y 133 (by omega), s13y 167 (by omega), s13y 11 (by omega),
      hT.p11, s13_181, s13_176]
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]; exact s13_168
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]; rw [s13y 167 (by omega)]
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]; rw [s13y 172 (by omega)]
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]; rw [s13y 173 (by omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 8000000 in
lemma init_loop (k s : ℕ) (x : MState) (hT : TabE k x) (site : ℕ → ℤ) (a b R : ℕ → Fin 4)
    (h169 : x.core.ptrs 169 = s) (h172 : x.core.ptrs 172 = 0)
    (hsite : ∀ r < s, x.intMem (x.core.ptrs 173 + r) = site r)
    (ha : ∀ r < s, x.intMem (x.core.ptrs 173 + r + k) = a r)
    (hb : ∀ r < s, x.intMem (x.core.ptrs 173 + r + k + k) = b r)
    (hR : ∀ r < s, x.intMem (x.core.ptrs 165 + site r) = R r)
    (he0 : 0 ≤ x.core.ptrs 168) (he3 : x.core.ptrs 168 ≤ 3)
    -- the cells written never coincide with the cells read
    (hW : ∀ r < s, ∀ z, (z = x.core.ptrs 72 + site r ∨ z = x.core.ptrs 73 + site r ∨
      z = x.core.ptrs 133 + x.core.ptrs 167 + r) →
      (∀ r' < s, z ≠ x.core.ptrs 173 + r' ∧ z ≠ x.core.ptrs 173 + r' + k ∧ z ≠ x.core.ptrs 173 + r' + k + k ∧
        z ≠ x.core.ptrs 165 + site r') ∧ (z < 4 ∨ 36 ≤ z))
    (hdist : ∀ r r', r < s → r' < s → r ≠ r' → site r ≠ site r')
    (hQI : ∀ r r', r < s → r' < s → x.core.ptrs 72 + site r ≠ x.core.ptrs 73 + site r' ∧
      x.core.ptrs 72 + site r ≠ x.core.ptrs 133 + x.core.ptrs 167 + r' ∧
      x.core.ptrs 73 + site r ≠ x.core.ptrs 133 + x.core.ptrs 167 + r') :
    Runs (.loop 169 172 initBody) x (fun y => ∃ sT, initInv k x site a b R s sT ∧ y = tick sT) (s * 72 + 1) := by
  refine Runs.forLoop (x := 169) (y := 172) (initInv k x site a b R) s 70
    (fun r y hy => ⟨by rw [hy.2.2.2.2.1 169 (by simp [initScr]), h169], hy.2.2.2.2.2.1⟩) (fun r hr y hy => ?_) x
    ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, by simp [h172], by simp, by simp, by simp [e0sum]; omega,
      fun r' hr' => absurd hr' (by omega), fun _ _ => rfl⟩
  obtain ⟨ym, yr, yo, yd, yp, y172, y173, y167, y168, yW, yZ⟩ := hy
  -- reads are unchanged
  have rd : ∀ z, (∀ r' < s, z ≠ x.core.ptrs 72 + site r' ∧ z ≠ x.core.ptrs 73 + site r' ∧
      z ≠ x.core.ptrs 133 + x.core.ptrs 167 + r') → y.intMem z = x.intMem z := fun z hz =>
    yZ z (fun r' hr' => hz r' (by omega))
  have rdA : ∀ z, (∀ r' < s, ∀ w, (w = x.core.ptrs 72 + site r' ∨ w = x.core.ptrs 73 + site r' ∨
      w = x.core.ptrs 133 + x.core.ptrs 167 + r') → z ≠ w) → y.intMem z = x.intMem z := fun z hz =>
    rd z (fun r' hr' => ⟨hz r' hr' _ (Or.inl rfl), hz r' hr' _ (Or.inr (Or.inl rfl)), hz r' hr' _ (Or.inr (Or.inr rfl))⟩)
  have tabR : ∀ z : ℤ, 4 ≤ z → z < 36 → y.intMem z = x.intMem z := fun z h1 h2 =>
    rdA z (fun r' hr' w hw => by have := (hW r' hr' w hw).2; omega)
  have hTy : TabE k (tick y) := {
    tab := fun u v => by
      simp only [tick_intMem]
      have hu := u.isLt
      have hv := v.isLt
      rw [tabR _ (by omega) (by omega), tabR _ (by omega) (by omega)]
      exact hT.tab u v
    p46 := by simp only [tick_ptrs]; rw [yp 46 (by simp [initScr])]; exact hT.p46
    p170 := by simp only [tick_ptrs]; rw [yp 170 (by simp [initScr])]; exact hT.p170
    p171 := by simp only [tick_ptrs]; rw [yp 171 (by simp [initScr])]; exact hT.p171
    p47 := by simp only [tick_ptrs]; rw [yp 47 (by simp [initScr])]; exact hT.p47
    p11 := by simp only [tick_ptrs]; rw [yp 11 (by simp [initScr])]; exact hT.p11
    p10 := by simp only [tick_ptrs]; rw [yp 10 (by simp [initScr])]; exact hT.p10
    p45 := by simp only [tick_ptrs]; rw [yp 45 (by simp [initScr])]; exact hT.p45 }
  have noW : ∀ z, (∀ r' < s, ∀ w, (w = x.core.ptrs 72 + site r' ∨ w = x.core.ptrs 73 + site r' ∨
      w = x.core.ptrs 133 + x.core.ptrs 167 + r') → z ≠ w) → y.intMem z = x.intMem z := rdA
  have rS : y.intMem (x.core.ptrs 173 + r) = site r := by
    rw [noW _ (fun r' hr' w hw => by have := ((hW r' hr' w hw).1 r hr).1; exact Ne.symm this), hsite r hr]
  have y165 : y.core.ptrs 165 = x.core.ptrs 165 := yp 165 (by simp [initScr])
  have hib := initBody_run k (tick y) hTy (a r) (b r) (R r)
    (by simp only [tick_ptrs, tick_intMem, y173]
        rw [noW _ (fun r' hr' w hw => by have := ((hW r' hr' w hw).1 r hr).2.1; exact Ne.symm this), ha r hr])
    (by simp only [tick_ptrs, tick_intMem, y173]
        rw [noW _ (fun r' hr' w hw => by have := ((hW r' hr' w hw).1 r hr).2.2.1; exact Ne.symm this), hb r hr])
    (by simp only [tick_ptrs, tick_intMem, y173, y165, rS]
        rw [noW _ (fun r' hr' w hw => by have := ((hW r' hr' w hw).1 r hr).2.2.2; exact Ne.symm this), hR r hr])
    (by simp only [tick_ptrs, y168]; omega) (by simp only [tick_ptrs, y168]; omega)
  refine hib.mono (fun t ht => ?_) le_rfl
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := ht
  simp only [tick_ptrs, tick_intMem, tick_mem, tick_regs, tick_output, tick_durations, y173, rS, y167] at *
  have y72 : y.core.ptrs 72 = x.core.ptrs 72 := yp 72 (by simp [initScr])
  have y73 : y.core.ptrs 73 = x.core.ptrs 73 := yp 73 (by simp [initScr])
  have y133 : y.core.ptrs 133 = x.core.ptrs 133 := yp 133 (by simp [initScr])
  rw [y72, y73, y133, show x.core.ptrs 133 + (x.core.ptrs 167 + ↑r) = x.core.ptrs 133 + x.core.ptrs 167 + ↑r by ring]
    at t6
  refine ⟨t1.trans ym, t2.trans yr, t3.trans yo, t4.trans yd, fun q hq => (t5 q hq).trans (yp q hq), ?_, ?_, ?_, ?_,
    fun r' hr' => ?_, fun z hz => ?_⟩
  · show t.core.ptrs 172 = _; rw [t9, y172]; push_cast; ring
  · show t.core.ptrs 173 = _; rw [t10]; push_cast; ring
  · show t.core.ptrs 167 = _; rw [t8]; push_cast; ring
  · show t.core.ptrs 168 = _; rw [t7, y168]; simp only [e0sum, Finset.sum_range_succ]; push_cast; omega
  · show t.intMem _ = _ ∧ t.intMem _ = _ ∧ t.intMem _ = _
    rw [t6]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hr') with h | h
    · obtain ⟨e1, e2, e3⟩ := yW r' h
      obtain ⟨q1, q2, q3⟩ := hQI r' r (by omega) hr
      obtain ⟨p1, p2, p3⟩ := hQI r r' hr (by omega)
      have ds := hdist r r' hr (by omega) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.update_apply, if_neg q2, Function.update_apply, if_neg q1, Function.update_apply,
          if_neg (by intro h'; apply ds; linarith), e1]
      · rw [Function.update_apply, if_neg q3, Function.update_apply, if_neg (by intro h'; apply ds; linarith),
          Function.update_apply, if_neg (Ne.symm p1), e2]
      · rw [Function.update_apply, if_neg (by omega), Function.update_apply, if_neg (Ne.symm p3),
          Function.update_apply, if_neg (Ne.symm p2), e3]
    · subst h
      obtain ⟨q1, q2, q3⟩ := hQI r' r' hr hr
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.update_apply, if_neg q2, Function.update_apply, if_neg q1, Function.update_apply, if_pos rfl]
      · rw [Function.update_apply, if_neg q3, Function.update_apply, if_pos rfl]
      · rw [Function.update_apply, if_pos (by ring)]
  · show t.intMem z = _
    obtain ⟨z1, z2, z3⟩ := hz r (by omega)
    rw [t6, Function.update_apply, if_neg z3, Function.update_apply, if_neg z2,
      Function.update_apply, if_neg z1]
    exact yZ z (fun r' hr' => hz r' (by omega))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn
open LindbladStructLearn.Mach.R (siteCnt newSites)
open LindbladStructLearn.Mach.A1 (phexp letterPhase_eq)

/-! ### math glue for the RE refinement -/
variable {n k : ℕ}
lemma prod_sites (b : Pauli n × Pauli n) (site : ℕ → Fin n) (sb : ℕ)
    (hinj : Set.InjOn site (Finset.range sb)) (himg : (Finset.range sb).image site = pairSupport b)
    (F : Fin n → ℂ) (hF : ∀ i, b.1 i = 0 → b.2 i = 0 → F i = 1) :
    ∏ i, F i = ∏ r ∈ Finset.range sb, F (site r) := by
  rw [← Finset.prod_subset (Finset.subset_univ (pairSupport b)) (fun i _ hi => ?_), ← himg,
    Finset.prod_image (fun r hr r' hr' e => hinj hr hr' e)]
  simp only [pairSupport, support, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
    not_not] at hi
  exact hF i hi.1 hi.2
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn
open LindbladStructLearn.Mach.R (siteCnt newSites)
open LindbladStructLearn.Mach.A1 (phexp letterPhase_eq)

/-! ### math glue for the RE refinement -/
variable {n k : ℕ}
lemma lp0l (q : Fin 4) : letterPhase 0 q = 1 := by fin_cases q <;> rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn
open LindbladStructLearn.Mach.R (siteCnt newSites)
open LindbladStructLearn.Mach.A1 (phexp letterPhase_eq)

/-! ### math glue for the RE refinement -/
variable {n k : ℕ}
lemma lpl0 (q : Fin 4) : letterPhase q 0 = 1 := by fin_cases q <;> rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn
open LindbladStructLearn.Mach.R (siteCnt newSites)
open LindbladStructLearn.Mach.A1 (phexp letterPhase_eq)

/-! ### math glue for the RE refinement -/
variable {n k : ℕ}
lemma lm0l (q : Fin 4) : letterMul 0 q = q := by fin_cases q <;> rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn
open LindbladStructLearn.Mach.R (siteCnt newSites)
open LindbladStructLearn.Mach.A1 (phexp letterPhase_eq)

/-! ### math glue for the RE refinement -/
variable {n k : ℕ}
lemma lml0 (q : Fin 4) : letterMul q 0 = q := by fin_cases q <;> rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn
open LindbladStructLearn.Mach.R (siteCnt newSites)
open LindbladStructLearn.Mach.A1 (phexp letterPhase_eq)

/-! ### math glue for the RE refinement -/
variable {n k : ℕ}
lemma phase2_sites (b : Pauli n × Pauli n) (site : ℕ → Fin n) (sb : ℕ)
    (hinj : Set.InjOn site (Finset.range sb)) (himg : (Finset.range sb).image site = pairSupport b)
    (X Y Z W : Pauli n) (hF : ∀ i, b.1 i = 0 → b.2 i = 0 →
      letterPhase (X i) (Y i) * letterPhase (Z i) (W i) = 1) :
    pauliPhase X Y * pauliPhase Z W =
      Complex.I ^ (∑ r ∈ Finset.range sb, (phexp (X (site r)) (Y (site r)) + phexp (Z (site r)) (W (site r)))) := by
  unfold pauliPhase
  rw [← Finset.prod_mul_distrib, prod_sites b site sb hinj himg _ hF, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl (fun r _ => ?_)
  rw [letterPhase_eq, letterPhase_eq, pow_add]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn
open LindbladStructLearn.Mach.R (siteCnt newSites)
open LindbladStructLearn.Mach.A1 (phexp letterPhase_eq)

/-! ### math glue for the RE refinement -/
variable {n k : ℕ}
lemma I_pow_mod4 (e : ℕ) : Complex.I ^ e = Complex.I ^ (e % 4) := by
  conv_lhs => rw [← Nat.div_add_mod e 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn
open LindbladStructLearn.Mach.R (siteCnt newSites)
open LindbladStructLearn.Mach.A1 (phexp letterPhase_eq)

/-! ### math glue for the RE refinement -/
variable {n k : ℕ}
lemma sort_sites (S : Finset (Fin n)) (site : ℕ → Fin n) (sb : ℕ)
    (hmono : ∀ r r', r < r' → r' < sb → site r < site r') (himg : (Finset.range sb).image site = S) :
    S.sort (· ≤ ·) = (List.range sb).map site := by
  have hnd : ((List.range sb).map site).Nodup := by
    refine List.Nodup.map_on (fun r hr r' hr' e => ?_) List.nodup_range
    simp only [List.mem_range] at hr hr'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact absurd e (hmono r r' h hr').ne
    · exact absurd e (hmono r' r h hr).ne'
  have hS : ((List.range sb).map site).toFinset = S := by
    rw [← himg]; ext i; simp
  rw [← hS]
  refine (List.toFinset_sort _ hnd).2 ?_
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun {r r'} hr hr' h => ?_) (List.pairwise_lt_range (n := sb))
  simp only [List.mem_range] at hr'
  exact (hmono r r' h hr').le
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
variable {n k : ℕ}
lemma TabE_of (k : ℕ) (y y' : MState) (h : TabE k y) (hi : y'.intMem = y.intMem)
    (hp : ∀ p, p = 46 ∨ p = 170 ∨ p = 171 ∨ p = 47 ∨ p = 11 ∨ p = 10 ∨ p = 45 → y'.core.ptrs p = y.core.ptrs p) :
    TabE k y' :=
  ⟨by rw [hi]; exact h.tab, by rw [hp 46 (by omega)]; exact h.p46, by rw [hp 170 (by omega)]; exact h.p170,
    by rw [hp 171 (by omega)]; exact h.p171, by rw [hp 47 (by omega)]; exact h.p47,
    by rw [hp 11 (by omega)]; exact h.p11, by rw [hp 10 (by omega)]; exact h.p10, by rw [hp 45 (by omega)]; exact h.p45⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
open LindbladStructLearn.Mach.A1 (phexp)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
variable {n k : ℕ}
set_option maxHeartbeats 16000000 in
lemma blockHead (M0 : ℤ → ℤ) (cap : ℕ) (NC LB BPJ CB A72 A133 : ℤ) (BG BG' : ℕ)
    (P : Pauli n × Pauli n) (hP1 : P.1 ≠ 0) (hPk : (pairSupport P).card ≤ k) (ρ : Pauli n) (y : MState)
    (rec blk st0' : ℤ) (ℓ : ℕ) (f : ℝ) (siteP : ℕ → Fin n)
    (hS : SCtx n k NC LB BPJ CB A72 A133 BG BG' y) (hfr : ∀ z, ROr A72 A133 n cap z → y.intMem z = M0 z)
    (hclean : ∀ i : Fin n, y.intMem (A72 + (i : ℕ)) = 0 ∧ y.intMem (A72 + n + (i : ℕ)) = 0)
    (hrec : RecSites k M0 rec P siteP) (hrecRO : ∀ i : ℕ, i ≤ 3 * k + 2 → ROr A72 A133 n cap (rec + i))
    (h0 : y.core.ptrs 0 = n) (h160 : y.core.ptrs 160 = rec) (h163 : y.core.ptrs 163 = blk)
    (h169 : y.core.ptrs 169 = (pairSupport P).card) (h156 : y.core.ptrs 156 = st0')
    (hℓ : M0 blk = ℓ) (hf : y.core.mem blk = f) (hρ : ∀ j : Fin n, M0 (blk + 1 + (j : ℕ)) = ((ρ j : ℕ) : ℤ))
    (hbRO : ∀ i : ℕ, i ≤ n → ROr A72 A133 n cap (blk + i))
    (hA72 : 36 ≤ A72) (hA : A72 + 2 * n ≤ A133) (hcapk : k ≤ cap)
    (REST : Stmt2) (Q : MState → Prop) (c : ℕ)
    (hcont : ∀ y1, HeadOut y M0 A72 A133 cap P ρ blk st0' ℓ f y1 → Runs REST y1 Q c) :
    Runs (.seq (ild 164 163) (.seq (rld 82 163) (.seq (pcp 165 163) (.seq (pin 165)
    (.seq (pad 166 165 0) (.seq (ps 167 0) (.seq (ps 168 0) (.seq (ps 172 0) (.seq (pcp 173 160) (.seq (pin 173)
    (.seq (.loop 169 172 initBody) (.seq (ipow 168 83 84) (.seq (pcp 185 156) (.seq (ps 225 0) REST))))))))))))))
    y Q (10 + (k * 72 + 1) + 9 + 2 + c) := by
  obtain ⟨hmono, himg, hsz, hcells⟩ := hrec
  set sb := (pairSupport P).card with hsb
  refine Runs.ins_pred (i := .integerLoad 164 163) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.load 82 163)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pcopy 165 163)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pinc 165)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .pointerAdd 166 165 0) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 167 0)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 168 0)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 172 0)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pcopy 173 160)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pinc 173)) trivial ?_ (by omega)
  obtain ⟨x10, hx10⟩ : ∃ x, x = ains (.core (.pinc 173)) (ains (.core (.pcopy 173 160)) (ains (.core (.pset 172 0))
      (ains (.core (.pset 168 0)) (ains (.core (.pset 167 0)) (ains (.pointerAdd 166 165 0) (ains (.core (.pinc 165))
      (ains (.core (.pcopy 165 163)) (ains (.core (.load 82 163)) (ains (.integerLoad 164 163) y))))))))) := ⟨_, rfl⟩
  rw [← hx10]
  have x10i : x10.intMem = y.intMem := by rw [hx10]; simp
  have x10m : x10.core.mem = y.core.mem := by rw [hx10]; simp
  have x10o : x10.output = y.output := by rw [hx10]; simp
  have x10d : x10.durations = y.durations := by rw [hx10]; simp
  have x10r : ∀ q, q ≠ 82 → x10.core.regs q = y.core.regs q := by
    intro q hq; rw [hx10]; simp [Function.update_apply, hq]
  have x10r82 : x10.core.regs 82 = f := by rw [hx10]; simp [Function.update_apply, h163, hf]
  have x10p : ∀ p, p < 164 ∨ p = 169 ∨ p = 170 ∨ p = 171 ∨ 173 < p → x10.core.ptrs p = y.core.ptrs p := by
    intro p hp; rw [hx10]; simp only [ains_iload, ains_load, ains_padd, ains_pinc, ains_pcopy, ains_pset,
      Function.update_apply]
    repeat rw [if_neg (by omega)]
  have x10_164 : x10.core.ptrs 164 = ℓ := by
    rw [hx10]; simp [Function.update_apply, h163]
    have := hbRO 0 (by omega); simp at this; rw [hfr _ this, hℓ]
  have x10_165 : x10.core.ptrs 165 = blk + 1 := by rw [hx10]; simp [Function.update_apply, h163]
  have x10_166 : x10.core.ptrs 166 = blk + 1 + n := by rw [hx10]; simp [Function.update_apply, h163, h0]
  have x10_167 : x10.core.ptrs 167 = 0 := by rw [hx10]; simp [Function.update_apply]
  have x10_168 : x10.core.ptrs 168 = 0 := by rw [hx10]; simp [Function.update_apply]
  have x10_172 : x10.core.ptrs 172 = 0 := by rw [hx10]; simp [Function.update_apply]
  have x10_173 : x10.core.ptrs 173 = rec + 1 := by rw [hx10]; simp [Function.update_apply, h160]
  have hsite_lt : ∀ r, ((siteP r : ℕ) : ℤ) < n := fun r => by exact_mod_cast (siteP r).isLt
  have hsite_nn : ∀ r, (0 : ℤ) ≤ ((siteP r : ℕ) : ℤ) := fun r => by positivity
  have p72x : x10.core.ptrs 72 = A72 := by rw [x10p 72 (by omega), hS.p72]
  have p73x : x10.core.ptrs 73 = A72 + n := by rw [x10p 73 (by omega), hS.p73]
  have p133x : x10.core.ptrs 133 = A133 := by rw [x10p 133 (by omega), hS.p133]
  have hrd : ∀ i : ℕ, i ≤ 3 * k + 2 → x10.intMem (rec + i) = M0 (rec + i) := fun i hi => by
    rw [x10i, hfr _ (hrecRO i hi)]
  -- written cells are not read-only
  have hWr : ∀ r < sb, ∀ z, (z = x10.core.ptrs 72 + ((siteP r : ℕ) : ℤ) ∨ z = x10.core.ptrs 73 + ((siteP r : ℕ) : ℤ) ∨
      z = x10.core.ptrs 133 + x10.core.ptrs 167 + r) → ¬ ROr A72 A133 n cap z ∧ 36 ≤ z := by
    intro r hr z hz
    rw [p72x, p73x, p133x, x10_167] at hz
    have := hsite_lt r; have := hsite_nn r
    unfold ROr
    rcases hz with h | h | h <;> constructor <;> omega
  have hinit := init_loop k sb x10
    (TabE_of k y x10 hS.tab x10i (fun p hp => x10p p (by omega)))
    (fun r => ((siteP r : ℕ) : ℤ)) (fun r => P.1 (siteP r)) (fun r => P.2 (siteP r)) (fun r => ρ (siteP r))
    (by rw [x10p 169 (by omega), h169]) x10_172
    (fun r hr => by
      rw [x10_173, show rec + 1 + (r : ℤ) = rec + ((1 + r : ℕ) : ℤ) by push_cast; ring, hrd _ (by omega)]
      push_cast; rw [← add_assoc]; exact (hcells r hr).1)
    (fun r hr => by
      rw [x10_173, show rec + 1 + (r : ℤ) + k = rec + ((1 + r + k : ℕ) : ℤ) by push_cast; ring, hrd _ (by omega)]
      push_cast; rw [show rec + (1 + (r : ℤ) + k) = rec + 1 + r + k by ring]; exact (hcells r hr).2.1)
    (fun r hr => by
      rw [x10_173, show rec + 1 + (r : ℤ) + k + k = rec + ((1 + r + k + k : ℕ) : ℤ) by push_cast; ring,
        hrd _ (by omega)]
      push_cast; rw [show rec + (1 + (r : ℤ) + k + k) = rec + 1 + r + k + k by ring]; exact (hcells r hr).2.2)
    (fun r hr => by
      rw [x10_165, x10i, show blk + 1 + ((siteP r : ℕ) : ℤ) = blk + ((1 + (siteP r : ℕ) : ℕ) : ℤ) by push_cast; ring,
        hfr _ (hbRO _ (by have := (siteP r).isLt; omega))]
      push_cast; rw [← add_assoc]; exact hρ (siteP r))
    (by rw [x10_168]) (by rw [x10_168]; norm_num)
    (fun r hr z hz => by
      obtain ⟨hno, h36⟩ := hWr r hr z hz
      refine ⟨fun r' hr' => ⟨fun e => hno ?_, fun e => hno ?_, fun e => hno ?_, fun e => hno ?_⟩, Or.inr h36⟩
      · rw [e, x10_173, show rec + 1 + (r' : ℤ) = rec + ((1 + r' : ℕ) : ℤ) by push_cast; ring]
        exact hrecRO _ (by omega)
      · rw [e, x10_173, show rec + 1 + (r' : ℤ) + k = rec + ((1 + r' + k : ℕ) : ℤ) by push_cast; ring]
        exact hrecRO _ (by omega)
      · rw [e, x10_173, show rec + 1 + (r' : ℤ) + k + k = rec + ((1 + r' + k + k : ℕ) : ℤ) by push_cast; ring]
        exact hrecRO _ (by omega)
      · rw [e, x10_165, show blk + 1 + ((siteP r' : ℕ) : ℤ) = blk + ((1 + (siteP r' : ℕ) : ℕ) : ℤ) by push_cast; ring]
        exact hbRO _ (by have := (siteP r').isLt; omega))
    (fun r r' hr hr' hne => by
      intro e
      have e' : siteP r = siteP r' := Fin.ext (by exact_mod_cast e)
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact (hmono r r' h hr').ne e'
      · exact (hmono r' r h hr).ne e'.symm)
    (fun r r' hr hr' => by
      rw [p72x, p73x, p133x, x10_167]; have := hsite_lt r; have := hsite_nn r; have := hsite_lt r'
      have := hsite_nn r'
      refine ⟨by omega, by omega, by omega⟩)
  refine Runs.seq_pred hinit (fun x11 hx11 => ?_) (by omega)
  obtain ⟨sT, hI, rfl⟩ := hx11
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11⟩ := hI
  have sT10 : (tick sT).core.ptrs 10 = 0 := by
    show sT.core.ptrs 10 = 0; rw [i5 10 (by simp [initScr]), x10p 10 (by omega)]; exact hS.tab.p10
  have sT11 : (tick sT).core.ptrs 11 = 1 := by
    show sT.core.ptrs 11 = 1; rw [i5 11 (by simp [initScr]), x10p 11 (by omega)]; exact hS.tab.p11
  have sT45 : (tick sT).core.ptrs 45 = 2 := by
    show sT.core.ptrs 45 = 2; rw [i5 45 (by simp [initScr]), x10p 45 (by omega)]; exact hS.tab.p45
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := ipow_fin 168 83 84 (tick sT) (by decide) sT10 sT11 sT45
  have ipNL : (ipow 168 83 84).NoLoop := by simp [ipow, Stmt2.NoLoop, sq, Plain]
  refine Runs.seq_pred (Runs.fin ipNL (tick sT)) (fun x12 hx12 => ?_) (by omega)
  subst hx12
  refine Runs.ins_pred (i := .core (.pcopy 185 156)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 225 0)) trivial ?_ (by omega)
  refine (hcont _ ?_).mono (fun _ h => h) (by omega)
  set X := (ipow 168 83 84).fin (tick sT) with hXd
  have sTp : ∀ p, p ∉ initScr → sT.core.ptrs p = y.core.ptrs p → True := fun _ _ _ => trivial
  have Xi : X.intMem = sT.intMem := q1
  have Xp : ∀ p, X.core.ptrs p = sT.core.ptrs p := fun p => by rw [q3]; rfl
  have hinj : Set.InjOn siteP (Finset.range sb) := by
    intro r hr r' hr' e
    simp only [Finset.coe_range, Set.mem_Iio] at hr hr'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact (hmono r r' h hr').ne e
    · exact (hmono r' r h hr).ne e.symm
  have himgm : ∀ i : Fin n, i ∈ pairSupport P ↔ ∃ r < sb, siteP r = i := by
    intro i; rw [← himg]; simp
  have hRs : ∀ r < sb, restrict (pairSupport P) ρ (siteP r) = ρ (siteP r) := fun r hr => by
    simp only [restrict]; rw [if_pos ((himgm _).2 ⟨r, hr, rfl⟩)]
  have hsort : sitesL P = (List.range sb).map siteP := sort_sites _ siteP sb hmono himg
  -- unchanged cells
  have hunch : ∀ z, (∀ r < sb, z ≠ A72 + ((siteP r : ℕ) : ℤ) ∧ z ≠ A72 + n + ((siteP r : ℕ) : ℤ) ∧ z ≠ A133 + r) →
      sT.intMem z = y.intMem z := by
    intro z h
    rw [i11 z (fun r hr => by rw [p72x, p73x, p133x, x10_167]; simpa using h r hr), x10i]
  refine ⟨⟨?_, fun i => ?_, fun i => ?_, ?_, fun j hj => ?_⟩, fun z hz => ?_, ?_, ?_, ?_, fun p hp => ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, fun q h1 h2 h3 => ?_⟩
  · -- coefficient
    show (((ains (.core (.pset 225 0)) (ains (.core (.pcopy 185 156)) X)).core.regs 83 : ℂ) +
      (ains (.core (.pset 225 0)) (ains (.core (.pcopy 185 156)) X)).core.regs 84 * Complex.I) =
      c0 P (restrict (pairSupport P) ρ)
    simp only [ains_pset, ains_pcopy]
    rw [hXd, q6]
    simp only [Function.update_apply, show (83 : ℕ) ≠ 84 by decide, if_true, if_false]
    have he : (tick sT).core.ptrs 168 = (((e0sum (fun r => P.1 (siteP r)) (fun r => P.2 (siteP r))
        (fun r => ρ (siteP r)) sb) % 4 : ℕ) : ℤ) := by
      show sT.core.ptrs 168 = _; rw [i9, x10_168, zero_add]; push_cast; rfl
    rw [he, ipv_eq _ (by positivity) (by omega), Int.toNat_natCast, ← I_pow_mod4]
    unfold c0
    rw [phase2_sites P siteP sb hinj himg P.2 (restrict (pairSupport P) ρ) (pauliProd P.2 (restrict (pairSupport P) ρ))
      P.1 (fun i h1 h2 => by simp [pauliProd, h1, h2, lp0l, lpl0])]
    congr 1
    unfold e0sum
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    simp only [pauliProd, hRs r hr]
  · -- letters
    simp only [ains_pset, ains_pcopy]
    rw [Xi]
    show sT.intMem (A72 + (i : ℕ)) = ((pauliProd (pauliProd P.2 (restrict (pairSupport P) ρ)) P.1 i : ℕ) : ℤ)
    by_cases hi : i ∈ pairSupport P
    · obtain ⟨r, hr, rfl⟩ := (himgm _).1 hi
      have := (i10 r hr).1; rw [p72x] at this; rw [this]
      simp only [pauliProd, hRs r hr]
    · rw [hunch _ (fun r hr => ⟨fun e => hi ((himgm _).2 ⟨r, hr, Fin.ext (by
          have : ((i : ℕ) : ℤ) = ((siteP r : ℕ) : ℤ) := by linarith
          exact_mod_cast this.symm)⟩), fun e => by have := i.isLt; have := hsite_nn r; omega,
          fun e => by have := i.isLt; omega⟩), (hclean i).1]
      have h1 : P.1 i = 0 ∧ P.2 i = 0 := by simpa [pairSupport, support] using hi
      simp [pauliProd, restrict, hi, h1.1, h1.2, lm0l, lml0]
  · -- flags
    simp only [ains_pset, ains_pcopy]
    rw [Xi]
    show sT.intMem (A72 + n + (i : ℕ)) = if i ∈ sitesL P then 1 else 0
    have hmem : i ∈ sitesL P ↔ i ∈ pairSupport P := Finset.mem_sort _
    by_cases hi : i ∈ pairSupport P
    · obtain ⟨r, hr, rfl⟩ := (himgm _).1 hi
      have := (i10 r hr).2.1; rw [p73x] at this; rw [this, if_pos (hmem.2 hi)]
    · rw [hunch _ (fun r hr => ⟨fun e => by have := i.isLt; have := hsite_lt r; omega, fun e => hi ((himgm _).2
          ⟨r, hr, Fin.ext (by
          have : ((i : ℕ) : ℤ) = ((siteP r : ℕ) : ℤ) := by linarith
          exact_mod_cast this.symm)⟩), fun e => by have := i.isLt; omega⟩), (hclean i).2, if_neg (by rwa [hmem])]
  · -- length
    simp only [ains_pset, ains_pcopy, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
    rw [Xp, i8, x10_167, zero_add]
    show (sb : ℤ) = ((sitesL P).length : ℤ)
    rw [hsort]; simp
  · -- list cells
    simp only [ains_pset, ains_pcopy]
    rw [Xi]
    have hj' : j < sb := by
      have : (U.st0 P ρ).2.2 = sitesL P := rfl
      rw [this, hsort] at hj; simpa using hj
    have := (i10 j hj').2.2; rw [p133x, x10_167, add_zero] at this; rw [this]
    show ((siteP j : ℕ) : ℤ) = (((sitesL P).get ⟨j, _⟩ : ℕ) : ℤ)
    congr 2
    simp only [List.get_eq_getElem]
    rw [List.getElem_of_eq hsort]; simp
  · -- frame
    simp only [ains_pset, ains_pcopy]
    rw [Xi, i11 z (fun r hr => ⟨fun e => (hWr r hr z (Or.inl e)).1 hz, fun e => (hWr r hr z (Or.inr (Or.inl e))).1 hz,
      fun e => (hWr r hr z (Or.inr (Or.inr e))).1 hz⟩), x10i, hfr z hz]
  · simp only [ains_pset, ains_pcopy]; rw [hXd, q2]; show sT.core.mem = _; rw [i1, x10m]
  · simp only [ains_pset, ains_pcopy]; rw [hXd, q4]; show sT.output = _; rw [i3, x10o]
  · simp only [ains_pset, ains_pcopy]; rw [hXd, q5]; show sT.durations = _; rw [i4, x10d]
  · have hpi : p ∉ initScr := by simp only [initScr, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    simp only [ains_pset, ains_pcopy, Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), Xp, i5 p hpi, x10p p (by omega)]
  · simp only [ains_pset, ains_pcopy, Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), Xp, i5 164 (by simp [initScr]), x10_164]
  · simp only [ains_pset, ains_pcopy, Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), Xp, i5 165 (by simp [initScr]), x10_165]
  · simp only [ains_pset, ains_pcopy, Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), Xp, i5 166 (by simp [initScr]), x10_166]
  · simp only [ains_pset, ains_pcopy, Function.update_apply]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [Xp, i5 156 (by simp [initScr]), x10p 156 (by omega), h156]
  · simp only [ains_pset, ains_pcopy, Function.update_apply]; simp
  · simp only [ains_pset, ains_pcopy]; rw [hXd, q6]
    simp only [Function.update_apply, show (82 : ℕ) ≠ 84 by decide, show (82 : ℕ) ≠ 83 by decide, if_false]
    show sT.core.regs 82 = f; rw [i2, x10r82]
  · simp only [ains_pset, ains_pcopy]; rw [hXd, q6]
    simp only [Function.update_apply, h2, h3, if_false]
    show sT.core.regs q = _; rw [i2, x10r q h1]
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

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
open LindbladStructLearn.Mach.A1 (phexp)
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (M0 : ℤ → ℤ) (cap : ℕ) (NC LB BPJ CB A72 A133 : ℤ) (BG BG' : ℕ)
    (P : Pauli n × Pauli n) (hP1 : P.1 ≠ 0) (hPk : (pairSupport P).card ≤ k) (ρ : Pauli n) (y : MState)
    (rec blk st0' : ℤ) (ℓ : ℕ) (f : ℝ) (siteP : ℕ → Fin n)
    (hS : SCtx n k NC LB BPJ CB A72 A133 BG BG' y) (hfr : ∀ z, ROr A72 A133 n cap z → y.intMem z = M0 z)
    (hclean : ∀ i : Fin n, y.intMem (A72 + (i : ℕ)) = 0 ∧ y.intMem (A72 + n + (i : ℕ)) = 0)
    (hrec : RecSites k M0 rec P siteP) (hrecRO : ∀ i : ℕ, i ≤ 3 * k + 2 → ROr A72 A133 n cap (rec + i))
    (h0 : y.core.ptrs 0 = n) (h160 : y.core.ptrs 160 = rec) (h163 : y.core.ptrs 163 = blk)
    (h169 : y.core.ptrs 169 = (pairSupport P).card) (h156 : y.core.ptrs 156 = st0')
    (hℓ : M0 blk = ℓ) (hf : y.core.mem blk = f) (hρ : ∀ j : Fin n, M0 (blk + 1 + (j : ℕ)) = ((ρ j : ℕ) : ℤ))
    (hbRO : ∀ i : ℕ, i ≤ n → ROr A72 A133 n cap (blk + i))
    (hA72 : 36 ≤ A72) (hA : A72 + 2 * n ≤ A133) (hcapk : k ≤ cap)
    (REST : Stmt2) (Q : MState → Prop) (c : ℕ)
    (hcont : ∀ y1, HeadOut y M0 A72 A133 cap P ρ blk st0' ℓ f y1 → Runs REST y1 Q c),
    Runs (.seq (ild 164 163) (.seq (rld 82 163) (.seq (pcp 165 163) (.seq (pin 165)
    (.seq (pad 166 165 0) (.seq (ps 167 0) (.seq (ps 168 0) (.seq (ps 172 0) (.seq (pcp 173 160) (.seq (pin 173)
    (.seq (.loop 169 172 initBody) (.seq (ipow 168 83 84) (.seq (pcp 185 156) (.seq (ps 225 0) REST))))))))))))))
    y Q (10 + (k * 72 + 1) + 9 + 2 + c) :=
  @LindbladStructLearn.Mach.B.blockHead
end LindbladStructLearn.Mach.B
