-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.stepE_enc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:15:02.763681+00:00
-- url     : https://prove2.me/submissions/f2cb7df1-04d6-490e-b905-a0345ee8506e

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
import Theorems.hex_8c.hex_fc.Thm_LindbladStructLearn_Mach_B_stepE_run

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
/-- multiplication lookup: `p_d := letterMul p_x p_y` -/
lemma mul_fin (d x y : ℕ) (s : MState) (hd : d ≠ 175) (hx : x ≠ 175) (hy : y ≠ 175) (hT : Tab s.intMem)
    (h170 : s.core.ptrs 170 = 4) (u v : Fin 4) (hu : s.core.ptrs x = u) (hv : s.core.ptrs y = v) :
    let t := (tbl d x y 170).fin s
    t.intMem = s.intMem ∧ t.core.mem = s.core.mem ∧ t.core.regs = s.core.regs ∧ t.output = s.output ∧
    t.durations = s.durations ∧ (∀ q, q ≠ d → q ≠ 175 → t.core.ptrs q = s.core.ptrs q) ∧
    t.core.ptrs d = (letterMul u v : ℕ) ∧ (tbl d x y 170).steps s = 5 := by
  intro t
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := tbl_val d x y 170 s hd hx hy (by decide)
  refine ⟨a1, a2, a3, a4, a5, fun q q1 q2 => ?_, ?_, a7⟩
  · rw [a6]; simp [Function.update_apply, q1, q2]
  · rw [a6]; simp only [Function.update_apply, ↓reduceIte]; rw [h170, hu, hv, tab_mul _ hT]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
/-- phase accumulation: `p_e := (p_e + phexp p_x p_y) % 4` (scratch `p182`) -/
lemma ph_fin (e x y : ℕ) (s : MState) (he : e ≠ 175) (he182 : e ≠ 182) (he47 : e ≠ 47) (he0 : e ≠ 0)
    (hx : x ≠ 175) (hy : y ≠ 175) (hT : Tab s.intMem) (h171 : s.core.ptrs 171 = 20) (h47 : s.core.ptrs 47 = 4)
    (u v : Fin 4) (hu : s.core.ptrs x = u) (hv : s.core.ptrs y = v) (h0 : 0 ≤ s.core.ptrs e) (h3 : s.core.ptrs e ≤ 3) :
    let t := (addE e 182).fin ((tbl 182 x y 171).fin s)
    t.intMem = s.intMem ∧ t.core.mem = s.core.mem ∧ t.core.regs = s.core.regs ∧ t.output = s.output ∧
    t.durations = s.durations ∧ (∀ q, q ≠ e → q ≠ 175 → q ≠ 182 → t.core.ptrs q = s.core.ptrs q) ∧
    t.core.ptrs e = (s.core.ptrs e + phexp u v) % 4 ∧
    (tbl 182 x y 171).steps s + (addE e 182).steps ((tbl 182 x y 171).fin s) ≤ 15 := by
  intro t
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := tbl_val 182 x y 171 s (by decide) hx hy (by decide)
  set s1 := (tbl 182 x y 171).fin s
  have s1_182 : s1.core.ptrs 182 = phexp u v := by
    rw [a6]; simp only [Function.update_apply, ↓reduceIte]; rw [h171, hu, hv, tab_ph _ hT]
  have s1_e : s1.core.ptrs e = s.core.ptrs e := by rw [a6]; simp [Function.update_apply, he, he182]
  have hp := phexp_le u v
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := addE_fin e 182 s1 he47 he0 he182
    (by rw [a6]; simp [Function.update_apply, h47]) (by rw [s1_e, s1_182]; omega) (by rw [s1_e, s1_182]; omega)
  refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, fun q q1 q2 q3 => ?_, ?_, by omega⟩
  · show ((addE e 182).fin s1).core.ptrs q = _
    rw [b6, Function.update_apply, if_neg q1, a6]; simp [Function.update_apply, q2, q3]
  · show ((addE e 182).fin s1).core.ptrs e = _
    rw [b6, Function.update_apply, if_pos rfl, s1_e, s1_182]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 4000000 in
lemma trip_fin {k : ℕ} (d x y z e : ℕ) (s : MState) (hdb : 182 < d) (heb : 182 < e) (hxb : 182 < x) (hyb : 182 < y)
    (hzb : 182 < z) (hde : d ≠ e) (hxd : x ≠ d) (hyd : y ≠ d) (hzd : z ≠ d) (hze : z ≠ e)
    (hxe : x ≠ e) (hye : y ≠ e)
    (hT : TabE k s) (u v w : Fin 4) (hu : s.core.ptrs x = u) (hv : s.core.ptrs y = v) (hw : s.core.ptrs z = w)
    (h0 : 0 ≤ s.core.ptrs e) (h3 : s.core.ptrs e ≤ 3) :
    let t := trip d x y z e s
    t.intMem = s.intMem ∧ t.core.mem = s.core.mem ∧ t.core.regs = s.core.regs ∧ t.output = s.output ∧
    t.durations = s.durations ∧ (∀ q, q ≠ d → q ≠ e → q ≠ 175 → q ≠ 182 → t.core.ptrs q = s.core.ptrs q) ∧
    t.core.ptrs d = (letterMul u v : ℕ) ∧
    t.core.ptrs e = (s.core.ptrs e + phexp u v + phexp (letterMul u v) w) % 4 := by
  intro t
  have hd : d ≠ 175 := by omega
  have hd182 : d ≠ 182 := by omega
  have he : e ≠ 175 := by omega
  have he182 : e ≠ 182 := by omega
  have he47 : e ≠ 47 := by omega
  have he0 : e ≠ 0 := by omega
  have hx : x ≠ 175 := by omega
  have hy : y ≠ 175 := by omega
  have hz : z ≠ 175 := by omega
  have hz182 : z ≠ 182 := by omega
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := mul_fin d x y s hd hx hy hT.tab hT.p170 u v hu hv
  set s1 := (tbl d x y 170).fin s
  have s1q : ∀ q, q ≠ d → q ≠ 175 → s1.core.ptrs q = s.core.ptrs q := a6
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := ph_fin e x y s1 he he182 he47 he0 hx hy (by rw [a1]; exact hT.tab)
    (by rw [s1q 171 (by omega) (by decide)]; exact hT.p171) (by rw [s1q 47 (by omega) (by decide)]; exact hT.p47)
    u v (by rw [s1q x hxd hx, hu]) (by rw [s1q y hyd hy, hv]) (by rw [s1q e (Ne.symm hde) he]; exact h0)
    (by rw [s1q e (Ne.symm hde) he]; exact h3)
  set s2 := (addE e 182).fin ((tbl 182 x y 171).fin s1)
  have s2q : ∀ q, q ≠ d → q ≠ e → q ≠ 175 → q ≠ 182 → s2.core.ptrs q = s.core.ptrs q := by
    intro q q1 q2 q3 q4; rw [b6 q q2 q3 q4, s1q q q1 q3]
  have s2e : s2.core.ptrs e = (s.core.ptrs e + phexp u v) % 4 := by rw [b7, s1q e (Ne.symm hde) he]
  have s2d : s2.core.ptrs d = (letterMul u v : ℕ) := by rw [b6 d hde hd hd182, a7]
  have hpp := phexp_le u v
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, -⟩ := ph_fin e d z s2 he he182 he47 he0 hd hz
    (by rw [b1, a1]; exact hT.tab) (by rw [s2q 171 (by omega) (by omega) (by decide) (by decide)]; exact hT.p171)
    (by rw [s2q 47 (by omega) (by omega) (by decide) (by decide)]; exact hT.p47)
    (letterMul u v) w (by rw [s2d]) (by rw [s2q z hzd hze hz hz182, hw])
    (by rw [s2e]; omega) (by rw [s2e]; omega)
  refine ⟨c1.trans (b1.trans a1), c2.trans (b2.trans a2), c3.trans (b3.trans a3), c4.trans (b4.trans a4),
    c5.trans (b5.trans a5), fun q q1 q2 q3 q4 => ?_, ?_, ?_⟩
  · show (trip d x y z e s).core.ptrs q = _
    simp only [trip]; rw [c6 q q2 q3 q4, s2q q q1 q2 q3 q4]
  · show (trip d x y z e s).core.ptrs d = _
    simp only [trip]; rw [c6 d hde hd hd182, s2d]
  · show (trip d x y z e s).core.ptrs e = _
    simp only [trip]; rw [c7, s2e]; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxRecDepth 100000 in
lemma bBody_fin_eq (y : MState) : bBody.fin y = (pin 213).fin ((pin 214).fin (bIte.fin ((ist 174 223).fin
    ((pad 174 72 215).fin ((tbl 223 220 216 170).fin (trip 222 218 217 216 212 (trip 221 217 216 218 211
    (trip 220 217 218 216 210 (bPre y))))))))) := by
  simp only [bBody, sq, Stmt2.fin, trip, bPre, bIte]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma bBody_msteps : bBody.msteps ≤ 130 := by decide
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 16000000 in
lemma bBody_run (k : ℕ) (y : MState) (hT : TabE k y) (a bb q : Fin 4) (inl : ℤ)
    (ha : y.intMem (y.core.ptrs 214 + k) = a) (hb : y.intMem (y.core.ptrs 214 + k + k) = bb)
    (hq : y.intMem (y.core.ptrs 72 + y.intMem (y.core.ptrs 214)) = q)
    (hi : y.intMem (y.core.ptrs 73 + y.intMem (y.core.ptrs 214)) = inl) (hinl : inl = 0 ∨ inl = 1)
    (h1 : 0 ≤ y.core.ptrs 210 ∧ y.core.ptrs 210 ≤ 3) (h2 : 0 ≤ y.core.ptrs 211 ∧ y.core.ptrs 211 ≤ 3)
    (h3 : 0 ≤ y.core.ptrs 212 ∧ y.core.ptrs 212 ≤ 3) :
    let i := y.intMem (y.core.ptrs 214)
    let nq : ℤ := (letterMul (letterMul bb q) a : ℕ)
    Runs bBody y (fun t => t.core.mem = y.core.mem ∧ t.core.regs = y.core.regs ∧ t.output = y.output ∧
      t.durations = y.durations ∧ (∀ p, p ∉ bScr → t.core.ptrs p = y.core.ptrs p) ∧
      t.core.ptrs 210 = (y.core.ptrs 210 + phexp bb q + phexp (letterMul bb q) a) % 4 ∧
      t.core.ptrs 211 = (y.core.ptrs 211 + phexp bb a + phexp (letterMul bb a) q) % 4 ∧
      t.core.ptrs 212 = (y.core.ptrs 212 + phexp q bb + phexp (letterMul q bb) a) % 4 ∧
      t.core.ptrs 209 = y.core.ptrs 209 + inl ∧ t.core.ptrs 214 = y.core.ptrs 214 + 1 ∧
      t.core.ptrs 213 = y.core.ptrs 213 + 1 ∧
      t.core.ptrs 167 = y.core.ptrs 167 + (if inl = 0 then 1 else 0) ∧
      t.intMem = (if inl = 0 then Function.update (Function.update (Function.update y.intMem
          (y.core.ptrs 72 + i) nq) (y.core.ptrs 73 + i) 1) (y.core.ptrs 133 + y.core.ptrs 167) i
        else Function.update y.intMem (y.core.ptrs 72 + i) nq)) 130 := by
  intro i nq
  have hNL : bBody.NoLoop := by
    simp [bBody, sq, Stmt2.NoLoop, Plain, tbl_noLoop, addE_noLoop]
  refine Runs.of_fin hNL ?_ ((Stmt2.steps_le_msteps _ _).trans bBody_msteps)
  rw [bBody_fin_eq]
  obtain ⟨s10, hs10⟩ : ∃ s, s = bPre y := ⟨_, rfl⟩
  rw [← hs10]
  have s10i : s10.intMem = y.intMem := by rw [hs10]; simp [bPre]
  have s10m : s10.core.mem = y.core.mem := by rw [hs10]; simp [bPre]
  have s10r : s10.core.regs = y.core.regs := by rw [hs10]; simp [bPre]
  have s10p : ∀ p, p ≠ 174 → p ≠ 209 → p < 215 ∨ 219 < p → s10.core.ptrs p = y.core.ptrs p := by
    intro p a1 a2 a3
    have b1 : p ≠ 215 := by omega
    have b2 : p ≠ 216 := by omega
    have b3 : p ≠ 217 := by omega
    have b4 : p ≠ 218 := by omega
    have b5 : p ≠ 219 := by omega
    rw [hs10]; simp only [bPre, ains_padd, ains_iload, Function.update_apply, a1, a2, b1, b2, b3, b4, b5,
      if_false]
  have s10_216 : s10.core.ptrs 216 = a := by rw [hs10]; simp [bPre, Function.update_apply, hT.p46, ha]
  have s10_217 : s10.core.ptrs 217 = bb := by rw [hs10]; simp [bPre, Function.update_apply, hT.p46, hb]
  have s10_218 : s10.core.ptrs 218 = q := by rw [hs10]; simp [bPre, Function.update_apply, hq]
  have s10_219 : s10.core.ptrs 219 = inl := by rw [hs10]; simp [bPre, Function.update_apply, hi]
  have s10_215 : s10.core.ptrs 215 = i := by rw [hs10]; simp [bPre, Function.update_apply]; rfl
  have s10_209 : s10.core.ptrs 209 = y.core.ptrs 209 + inl := by rw [hs10]; simp [bPre, Function.update_apply, hi]
  have hT10 : TabE k s10 := {
    tab := by rw [s10i]; exact hT.tab
    p46 := by rw [s10p 46 (by decide) (by decide) (by omega)]; exact hT.p46
    p170 := by rw [s10p 170 (by decide) (by decide) (by omega)]; exact hT.p170
    p171 := by rw [s10p 171 (by decide) (by decide) (by omega)]; exact hT.p171
    p47 := by rw [s10p 47 (by decide) (by decide) (by omega)]; exact hT.p47
    p11 := by rw [s10p 11 (by decide) (by decide) (by omega)]; exact hT.p11
    p10 := by rw [s10p 10 (by decide) (by decide) (by omega)]; exact hT.p10
    p45 := by rw [s10p 45 (by decide) (by decide) (by omega)]; exact hT.p45 }
  have hb1 := (h1.1); have hb2 := h1.2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := trip_fin 220 217 218 216 210 s10 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hT10 bb q a s10_217 s10_218 s10_216
    (by rw [s10p 210 (by decide) (by decide) (by omega)]; exact h1.1)
    (by rw [s10p 210 (by decide) (by decide) (by omega)]; exact h1.2)
  obtain ⟨s11, hs11⟩ : ∃ s, s = trip 220 217 218 216 210 s10 := ⟨_, rfl⟩
  rw [← hs11]; rw [← hs11] at c1 c2 c3 c4 c5 c6 c7 c8
  have s11q : ∀ p, p ≠ 220 → p ≠ 210 → p ≠ 175 → p ≠ 182 → s11.core.ptrs p = s10.core.ptrs p := c6
  have hT11 : TabE k s11 := {
    tab := by rw [c1]; exact hT10.tab
    p46 := by rw [s11q 46 (by decide) (by decide) (by decide) (by decide)]; exact hT10.p46
    p170 := by rw [s11q 170 (by decide) (by decide) (by decide) (by decide)]; exact hT10.p170
    p171 := by rw [s11q 171 (by decide) (by decide) (by decide) (by decide)]; exact hT10.p171
    p47 := by rw [s11q 47 (by decide) (by decide) (by decide) (by decide)]; exact hT10.p47
    p11 := by rw [s11q 11 (by decide) (by decide) (by decide) (by decide)]; exact hT10.p11
    p10 := by rw [s11q 10 (by decide) (by decide) (by decide) (by decide)]; exact hT10.p10
    p45 := by rw [s11q 45 (by decide) (by decide) (by decide) (by decide)]; exact hT10.p45 }
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := trip_fin 221 217 216 218 211 s11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hT11 bb a q (by rw [s11q 217 (by decide) (by decide) (by decide) (by decide), s10_217])
    (by rw [s11q 216 (by decide) (by decide) (by decide) (by decide), s10_216])
    (by rw [s11q 218 (by decide) (by decide) (by decide) (by decide), s10_218])
    (by rw [s11q 211 (by decide) (by decide) (by decide) (by decide), s10p 211 (by decide) (by decide) (by omega)];
        exact h2.1)
    (by rw [s11q 211 (by decide) (by decide) (by decide) (by decide), s10p 211 (by decide) (by decide) (by omega)];
        exact h2.2)
  obtain ⟨s12, hs12⟩ : ∃ s, s = trip 221 217 216 218 211 s11 := ⟨_, rfl⟩
  rw [← hs12]; rw [← hs12] at d1 d2 d3 d4 d5 d6 d7 d8
  have s12q : ∀ p, p ≠ 221 → p ≠ 211 → p ≠ 175 → p ≠ 182 → s12.core.ptrs p = s11.core.ptrs p := d6
  have hT12 : TabE k s12 := {
    tab := by rw [d1]; exact hT11.tab
    p46 := by rw [s12q 46 (by decide) (by decide) (by decide) (by decide)]; exact hT11.p46
    p170 := by rw [s12q 170 (by decide) (by decide) (by decide) (by decide)]; exact hT11.p170
    p171 := by rw [s12q 171 (by decide) (by decide) (by decide) (by decide)]; exact hT11.p171
    p47 := by rw [s12q 47 (by decide) (by decide) (by decide) (by decide)]; exact hT11.p47
    p11 := by rw [s12q 11 (by decide) (by decide) (by decide) (by decide)]; exact hT11.p11
    p10 := by rw [s12q 10 (by decide) (by decide) (by decide) (by decide)]; exact hT11.p10
    p45 := by rw [s12q 45 (by decide) (by decide) (by decide) (by decide)]; exact hT11.p45 }
  have r12 : ∀ p, p = 216 ∨ p = 217 ∨ p = 218 ∨ p = 212 → s12.core.ptrs p = s10.core.ptrs p := by
    intro p hp
    rw [s12q p (by omega) (by omega) (by omega) (by omega), s11q p (by omega) (by omega) (by omega) (by omega)]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := trip_fin 222 218 217 216 212 s12 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hT12 q bb a (by rw [r12 218 (by omega), s10_218]) (by rw [r12 217 (by omega), s10_217])
    (by rw [r12 216 (by omega), s10_216])
    (by rw [r12 212 (by omega), s10p 212 (by decide) (by decide) (by omega)]; exact h3.1)
    (by rw [r12 212 (by omega), s10p 212 (by decide) (by decide) (by omega)]; exact h3.2)
  obtain ⟨s13, hs13⟩ : ∃ s, s = trip 222 218 217 216 212 s12 := ⟨_, rfl⟩
  rw [← hs13]; rw [← hs13] at e1 e2 e3 e4 e5 e6 e7 e8
  have s13q : ∀ p, p ≠ 222 → p ≠ 212 → p ≠ 175 → p ≠ 182 → s13.core.ptrs p = s12.core.ptrs p := e6
  have s13_220 : s13.core.ptrs 220 = (letterMul bb q : ℕ) := by
    rw [s13q 220 (by decide) (by decide) (by decide) (by decide), s12q 220 (by decide) (by decide) (by decide)
      (by decide), c7]
  have s13_216 : s13.core.ptrs 216 = a := by
    rw [s13q 216 (by decide) (by decide) (by decide) (by decide), r12 216 (by omega), s10_216]
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, -⟩ := mul_fin 223 220 216 s13 (by decide) (by decide) (by decide)
    (by rw [e1, d1, c1]; exact hT10.tab)
    (by rw [s13q 170 (by decide) (by decide) (by decide) (by decide)]; exact hT12.p170)
    (letterMul bb q) a s13_220 s13_216
  obtain ⟨s14, hs14⟩ : ∃ s, s = (tbl 223 220 216 170).fin s13 := ⟨_, rfl⟩
  rw [← hs14]; rw [← hs14] at f1 f2 f3 f4 f5 f6 f7
  -- all pointer facts back to y
  have back : ∀ p, p ∉ bScr → s14.core.ptrs p = y.core.ptrs p := by
    intro p hp
    simp only [bScr, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rw [f6 p (by omega) (by omega), s13q p (by omega) (by omega) (by omega) (by omega),
      s12q p (by omega) (by omega) (by omega) (by omega), s11q p (by omega) (by omega) (by omega) (by omega),
      s10p p (by omega) (by omega) (by omega)]
  have s14i : s14.intMem = y.intMem := by rw [f1, e1, d1, c1, s10i]
  have s14m : s14.core.mem = y.core.mem := by rw [f2, e2, d2, c2, s10m]
  have s14r : s14.core.regs = y.core.regs := by rw [f3, e3, d3, c3, s10r]
  have s14o : s14.output = y.output := by rw [f4, e4, d4, c4, hs10]; simp [bPre]
  have s14d : s14.durations = y.durations := by rw [f5, e5, d5, c5, hs10]; simp [bPre]
  have s14_219 : s14.core.ptrs 219 = inl := by
    rw [f6 219 (by decide) (by decide), s13q 219 (by decide) (by decide) (by decide) (by decide),
      s12q 219 (by decide) (by decide) (by decide) (by decide), s11q 219 (by decide) (by decide) (by decide)
      (by decide), s10_219]
  have s14_215 : s14.core.ptrs 215 = i := by
    rw [f6 215 (by decide) (by decide), s13q 215 (by decide) (by decide) (by decide) (by decide),
      s12q 215 (by decide) (by decide) (by decide) (by decide), s11q 215 (by decide) (by decide) (by decide)
      (by decide), s10_215]
  have s14_209 : s14.core.ptrs 209 = y.core.ptrs 209 + inl := by
    rw [f6 209 (by decide) (by decide), s13q 209 (by decide) (by decide) (by decide) (by decide),
      s12q 209 (by decide) (by decide) (by decide) (by decide), s11q 209 (by decide) (by decide) (by decide)
      (by decide), s10_209]
  have s14_210 : s14.core.ptrs 210 = (y.core.ptrs 210 + phexp bb q + phexp (letterMul bb q) a) % 4 := by
    rw [f6 210 (by decide) (by decide), s13q 210 (by decide) (by decide) (by decide) (by decide),
      s12q 210 (by decide) (by decide) (by decide) (by decide), c8, s10p 210 (by decide) (by decide) (by omega)]
  have s14_211 : s14.core.ptrs 211 = (y.core.ptrs 211 + phexp bb a + phexp (letterMul bb a) q) % 4 := by
    rw [f6 211 (by decide) (by decide), s13q 211 (by decide) (by decide) (by decide) (by decide), d8,
      s11q 211 (by decide) (by decide) (by decide) (by decide), s10p 211 (by decide) (by decide) (by omega)]
  have s14_212 : s14.core.ptrs 212 = (y.core.ptrs 212 + phexp q bb + phexp (letterMul q bb) a) % 4 := by
    rw [f6 212 (by decide) (by decide), e8, r12 212 (by omega), s10p 212 (by decide) (by decide) (by omega)]
  have s14_223 : s14.core.ptrs 223 = nq := f7
  have chain : ∀ p, p < 174 ∨ (175 < p ∧ p < 182) ∨ (182 < p ∧ p < 209) ∨
      (212 < p ∧ p < 215) → s14.core.ptrs p = y.core.ptrs p := by
    intro p hp
    rw [f6 p (by omega) (by omega), s13q p (by omega) (by omega) (by omega) (by omega),
      s12q p (by omega) (by omega) (by omega) (by omega), s11q p (by omega) (by omega) (by omega) (by omega),
      s10p p (by omega) (by omega) (by omega)]
  have b72 := back 72 (by simp [bScr])
  have b73 := back 73 (by simp [bScr])
  have b133 := back 133 (by simp [bScr])
  have b10 := back 10 (by simp [bScr])
  have b11 := back 11 (by simp [bScr])
  have hy10 := hT.p10
  have hy11 := hT.p11
  rcases hinl with h0 | h1'
  · have c : ((ist 174 223).fin ((pad 174 72 215).fin s14)).core.ptrs 219 ≤
        ((ist 174 223).fin ((pad 174 72 215).fin s14)).core.ptrs 10 := by
      simp [Stmt2.fin, Function.update_apply, s14_219, b10, hy10, h0]
    simp only [bIte, Stmt2.fin, if_pos c]
    simp only [sq, Stmt2.fin, pad, ist, pin, ains_padd, ains_istore, ains_pinc, tick_eq]
    refine ⟨s14m, s14r, s14o, s14d, fun p hp => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hp' := hp; simp only [bScr, Set.mem_insert_iff, Set.mem_singleton_iff] at hp'
      simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), back p hp]
    · simp [Function.update_apply, s14_210]
    · simp [Function.update_apply, s14_211]
    · simp [Function.update_apply, s14_212]
    · simp [Function.update_apply, s14_209]
    · simp [Function.update_apply, chain 214 (by omega)]
    · simp [Function.update_apply, chain 213 (by omega)]
    · simp [Function.update_apply, chain 167 (by omega), h0]
    · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff, s14i, b72, b73, b133, b11, hy11,
        s14_215, s14_223, chain 167 (by omega), h0, if_true]
  · have c : ¬ ((ist 174 223).fin ((pad 174 72 215).fin s14)).core.ptrs 219 ≤
        ((ist 174 223).fin ((pad 174 72 215).fin s14)).core.ptrs 10 := by
      simp [Stmt2.fin, Function.update_apply, s14_219, b10, hy10, h1']
    simp only [bIte, Stmt2.fin, if_neg c]
    simp only [sq, Stmt2.fin, pad, ist, pin, skp, pcp, ains_padd, ains_istore, ains_pinc, ains_pcopy, tick_eq,
      Function.update_eq_self]
    refine ⟨s14m, s14r, s14o, s14d, fun p hp => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hp' := hp; simp only [bScr, Set.mem_insert_iff, Set.mem_singleton_iff] at hp'
      simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), back p hp]
    · simp [Function.update_apply, s14_210]
    · simp [Function.update_apply, s14_211]
    · simp [Function.update_apply, s14_212]
    · simp [Function.update_apply, s14_209]
    · simp [Function.update_apply, chain 214 (by omega)]
    · simp [Function.update_apply, chain 213 (by omega)]
    · simp [Function.update_apply, chain 167 (by omega), h1']
    · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff, s14i, b72, s14_215, s14_223, h1']
      simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
lemma newL_succ (site : ℕ → ℤ) (inl : ℕ → ℤ) (r : ℕ) :
    newL site inl (r + 1) = newL site inl r ++ (if inl r = 0 then [site r] else []) := by
  unfold newL; rw [List.range_succ, List.filter_append]; by_cases h : inl r = 0 <;> simp [h]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
lemma newL_length_le (site : ℕ → ℤ) (inl : ℕ → ℤ) (r : ℕ) : (newL site inl r).length ≤ r := by
  unfold newL; simp only [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
set_option maxHeartbeats 16000000 in
lemma b_loop (k sb : ℕ) (x : MState) (hT : TabE k x) (site : ℕ → ℤ) (a bb q : ℕ → Fin 4) (inl : ℕ → ℤ)
    (h208 : x.core.ptrs 208 = sb) (h213 : x.core.ptrs 213 = 0)
    (hs : ∀ r < sb, x.intMem (x.core.ptrs 214 + r) = site r)
    (ha : ∀ r < sb, x.intMem (x.core.ptrs 214 + r + k) = a r)
    (hb : ∀ r < sb, x.intMem (x.core.ptrs 214 + r + k + k) = bb r)
    (hq : ∀ r < sb, x.intMem (x.core.ptrs 72 + site r) = q r)
    (hi : ∀ r < sb, x.intMem (x.core.ptrs 73 + site r) = inl r) (hinl : ∀ r < sb, inl r = 0 ∨ inl r = 1)
    (he : ∀ e, e = 210 ∨ e = 211 ∨ e = 212 → 0 ≤ x.core.ptrs e ∧ x.core.ptrs e ≤ 3)
    (hdist : ∀ r r', r < sb → r' < sb → r ≠ r' → site r ≠ site r')
    (hW : ∀ z, (∃ r < sb, z = x.core.ptrs 72 + site r ∨ z = x.core.ptrs 73 + site r) ∨
        (∃ j < sb, z = x.core.ptrs 133 + x.core.ptrs 167 + j) →
      (∀ r < sb, z ≠ x.core.ptrs 214 + r ∧ z ≠ x.core.ptrs 214 + r + k ∧ z ≠ x.core.ptrs 214 + r + k + k) ∧
      (z < 4 ∨ 36 ≤ z))
    (hQI : ∀ r r', r < sb → r' < sb → x.core.ptrs 72 + site r ≠ x.core.ptrs 73 + site r')
    (hQL : ∀ r j, r < sb → j < sb → x.core.ptrs 72 + site r ≠ x.core.ptrs 133 + x.core.ptrs 167 + j ∧
      x.core.ptrs 73 + site r ≠ x.core.ptrs 133 + x.core.ptrs 167 + j) :
    Runs (.loop 208 213 bBody) x (fun y => ∃ sT, bInv x site a bb q inl sb sT ∧ y = tick sT) (sb * 132 + 1) := by
  refine Runs.forLoop (x := 208) (y := 213) (bInv x site a bb q inl) sb 130
    (fun r y hy => ⟨by rw [hy.2.2.2.2.1 208 (by simp [bScr]), h208], hy.2.2.2.2.2.1⟩) (fun r hr y hy => ?_) x
    ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, by simp [h213], by simp, by simp [esum]; have := he 210 (by omega); omega,
      by simp [esum]; have := he 211 (by omega); omega, by simp [esum]; have := he 212 (by omega); omega,
      by simp, by simp [newL], fun r' hr' => absurd hr' (by omega), fun j hj => by simp [newL] at hj,
      fun _ _ _ => rfl⟩
  obtain ⟨ym, yr, yo, yd, yp, y213, y214, y210, y211, y212, y209, y167, yQ, yL, yZ⟩ := hy
  have hlen := newL_length_le site inl r
  -- memory reads at unwritten cells
  have rd : ∀ z, (∀ r' < sb, z ≠ x.core.ptrs 72 + site r' ∧ z ≠ x.core.ptrs 73 + site r') →
      (∀ j < sb, z ≠ x.core.ptrs 133 + x.core.ptrs 167 + j) → y.intMem z = x.intMem z := fun z h1 h2 =>
    yZ z (fun r' hr' => h1 r' (by omega)) (fun j hj => h2 j (by omega))
  have rdA : ∀ z, (∀ w, ((∃ r < sb, w = x.core.ptrs 72 + site r ∨ w = x.core.ptrs 73 + site r) ∨
      (∃ j < sb, w = x.core.ptrs 133 + x.core.ptrs 167 + j)) → z ≠ w) → y.intMem z = x.intMem z := fun z h =>
    rd z (fun r' hr' => ⟨h _ (Or.inl ⟨r', hr', Or.inl rfl⟩), h _ (Or.inl ⟨r', hr', Or.inr rfl⟩)⟩)
      (fun j hj => h _ (Or.inr ⟨j, hj, rfl⟩))
  have tabR : ∀ z : ℤ, 4 ≤ z → z < 36 → y.intMem z = x.intMem z := fun z h1 h2 =>
    rdA z (fun w hw => by have := (hW w hw).2; omega)
  have hTy : TabE k (tick y) := {
    tab := fun u v => by
      simp only [tick_intMem]
      have hu := u.isLt
      have hv := v.isLt
      rw [tabR _ (by omega) (by omega), tabR _ (by omega) (by omega)]
      exact hT.tab u v
    p46 := by simp only [tick_ptrs]; rw [yp 46 (by simp [bScr])]; exact hT.p46
    p170 := by simp only [tick_ptrs]; rw [yp 170 (by simp [bScr])]; exact hT.p170
    p171 := by simp only [tick_ptrs]; rw [yp 171 (by simp [bScr])]; exact hT.p171
    p47 := by simp only [tick_ptrs]; rw [yp 47 (by simp [bScr])]; exact hT.p47
    p11 := by simp only [tick_ptrs]; rw [yp 11 (by simp [bScr])]; exact hT.p11
    p10 := by simp only [tick_ptrs]; rw [yp 10 (by simp [bScr])]; exact hT.p10
    p45 := by simp only [tick_ptrs]; rw [yp 45 (by simp [bScr])]; exact hT.p45 }
  have recR : ∀ c : ℤ, (c = 0 ∨ c = k ∨ c = k + k) → y.intMem (x.core.ptrs 214 + r + c) =
      x.intMem (x.core.ptrs 214 + r + c) := by
    intro c hc
    refine rdA _ (fun w hw => ?_)
    obtain ⟨b1, b2, b3⟩ := (hW w hw).1 r hr
    rcases hc with h | h | h <;> subst h
    · intro e; apply b1; rw [← e]; ring
    · exact Ne.symm b2
    · intro e; apply b3; rw [← e]; ring
  have rsite : y.intMem (x.core.ptrs 214 + r) = site r := by
    have := recR 0 (Or.inl rfl); simp at this; rw [this, hs r hr]
  have y72 := yp 72 (by simp [bScr])
  have y73 := yp 73 (by simp [bScr])
  have y133 := yp 133 (by simp [bScr])
  have rQ : y.intMem (x.core.ptrs 72 + site r) = q r := by
    rw [yZ _ (fun r' hr' => ⟨fun e => hdist r r' hr (by omega) (by omega) (by linarith), hQI r r' hr (by omega)⟩)
      (fun j hj => (hQL r j hr (by omega)).1), hq r hr]
  have rI : y.intMem (x.core.ptrs 73 + site r) = inl r := by
    rw [yZ _ (fun r' hr' => ⟨fun e => hQI r' r (by omega) hr e.symm,
        fun e => hdist r r' hr (by omega) (by omega) (by linarith)⟩)
      (fun j hj => (hQL r j hr (by omega)).2), hi r hr]
  have hbr := bBody_run k (tick y) hTy (a r) (bb r) (q r) (inl r)
    (by simp only [tick_ptrs, tick_intMem, y214]
        have := recR k (Or.inr (Or.inl rfl)); rw [this, ha r hr])
    (by simp only [tick_ptrs, tick_intMem, y214]
        have := recR (k + k) (Or.inr (Or.inr rfl)); rw [show x.core.ptrs 214 + ↑r + ↑k + ↑k =
          x.core.ptrs 214 + ↑r + (↑k + ↑k) by ring, this, ← show x.core.ptrs 214 + ↑r + ↑k + ↑k =
          x.core.ptrs 214 + ↑r + (↑k + ↑k) by ring, hb r hr])
    (by simp only [tick_ptrs, tick_intMem, y214, y72, rsite, rQ])
    (by simp only [tick_ptrs, tick_intMem, y214, y73, rsite, rI]) (hinl r hr)
    (by simp only [tick_ptrs, y210]; omega) (by simp only [tick_ptrs, y211]; omega)
    (by simp only [tick_ptrs, y212]; omega)
  refine hbr.mono (fun t ht => ?_) le_rfl
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13⟩ := ht
  simp only [tick_ptrs, tick_intMem, tick_mem, tick_regs, tick_output, tick_durations, y214, y72, y73, y133,
    rsite, y167, y210, y211, y212, y209, y213] at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  have hq72 : ∀ r' < r, x.core.ptrs 72 + site r' ≠ x.core.ptrs 72 + site r := fun r' hr' e =>
    hdist r' r (by omega) hr (by omega) (by linarith)
  have hq73 : ∀ r' < r, x.core.ptrs 73 + site r' ≠ x.core.ptrs 73 + site r := fun r' hr' e =>
    hdist r' r (by omega) hr (by omega) (by linarith)
  have hLnew : x.core.ptrs 133 + (x.core.ptrs 167 + ↑(newL site inl r).length) =
      x.core.ptrs 133 + x.core.ptrs 167 + ↑(newL site inl r).length := by ring
  rw [hLnew] at t13
  rcases hinl r hr with h0 | h1
  · rw [if_pos h0] at t12 t13
    refine ⟨t1.trans ym, t2.trans yr, t3.trans yo, t4.trans yd, fun p hp => (t5 p hp).trans (yp p hp), ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, fun r' hr' => ?_, fun j hj => ?_, fun z hz1 hz2 => ?_⟩
    · show t.core.ptrs 213 = _; rw [t11]; push_cast; ring
    · show t.core.ptrs 214 = _; rw [t10]; push_cast; ring
    · show t.core.ptrs 210 = _; rw [t6]; simp only [esum, Finset.sum_range_succ]; push_cast; omega
    · show t.core.ptrs 211 = _; rw [t7]; simp only [esum, Finset.sum_range_succ]; push_cast; omega
    · show t.core.ptrs 212 = _; rw [t8]; simp only [esum, Finset.sum_range_succ]; push_cast; omega
    · show t.core.ptrs 209 = _; rw [t9, Finset.sum_range_succ, h0]; ring
    · show t.core.ptrs 167 = _; rw [t12, newL_succ, if_pos h0]; simp; ring
    · show t.intMem _ = _ ∧ t.intMem _ = _
      rw [t13]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hr') with h | h
      · obtain ⟨e1, e2⟩ := yQ r' h
        refine ⟨?_, ?_⟩
        · rw [Function.update_apply, if_neg (hQL r' (newL site inl r).length (by omega) (by omega)).1,
            Function.update_apply, if_neg (hQI r' r (by omega) hr), Function.update_apply, if_neg (hq72 r' h), e1]
        · rw [Function.update_apply, if_neg (hQL r' (newL site inl r).length (by omega) (by omega)).2,
            Function.update_apply, if_neg (hq73 r' h), Function.update_apply,
            if_neg (fun e => hQI r r' hr (by omega) e.symm), e2]
      · subst h
        refine ⟨?_, ?_⟩
        · rw [Function.update_apply, if_neg (hQL r' (newL site inl r').length hr (by omega)).1,
            Function.update_apply, if_neg (hQI r' r' hr hr), Function.update_apply, if_pos rfl]
        · rw [Function.update_apply, if_neg (hQL r' (newL site inl r').length hr (by omega)).2,
            Function.update_apply, if_pos rfl]
    · show t.intMem _ = _
      rw [newL_succ, if_pos h0, List.length_append] at hj
      rw [newL_succ, if_pos h0, t13]
      simp only [List.length_singleton] at hj
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with h | h
      · rw [Function.update_apply, if_neg (by omega), Function.update_apply,
          if_neg (fun e => (hQL r j hr (by omega)).2 e.symm), Function.update_apply,
          if_neg (fun e => (hQL r j hr (by omega)).1 e.symm), yL j h, List.getD_append _ _ _ _ h]
      · subst h
        rw [Function.update_apply, if_pos rfl, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
    · show t.intMem z = _
      rw [newL_succ, if_pos h0, List.length_append] at hz2
      rw [t13, Function.update_apply, if_neg (hz2 _ (by simp)), Function.update_apply, if_neg (hz1 r (by omega)).2,
        Function.update_apply, if_neg (hz1 r (by omega)).1]
      exact yZ z (fun r' hr' => hz1 r' (by omega)) (fun j hj => hz2 j (by simp; omega))
  · have hne : inl r ≠ 0 := by omega
    rw [if_neg hne] at t12 t13
    refine ⟨t1.trans ym, t2.trans yr, t3.trans yo, t4.trans yd, fun p hp => (t5 p hp).trans (yp p hp), ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, fun r' hr' => ?_, fun j hj => ?_, fun z hz1 hz2 => ?_⟩
    · show t.core.ptrs 213 = _; rw [t11]; push_cast; ring
    · show t.core.ptrs 214 = _; rw [t10]; push_cast; ring
    · show t.core.ptrs 210 = _; rw [t6]; simp only [esum, Finset.sum_range_succ]; push_cast; omega
    · show t.core.ptrs 211 = _; rw [t7]; simp only [esum, Finset.sum_range_succ]; push_cast; omega
    · show t.core.ptrs 212 = _; rw [t8]; simp only [esum, Finset.sum_range_succ]; push_cast; omega
    · show t.core.ptrs 209 = _; rw [t9, Finset.sum_range_succ, h1]; ring
    · show t.core.ptrs 167 = _; rw [t12, newL_succ, if_neg hne]; simp
    · show t.intMem _ = _ ∧ t.intMem _ = _
      rw [t13]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hr') with h | h
      · obtain ⟨e1, e2⟩ := yQ r' h
        exact ⟨by rw [Function.update_apply, if_neg (hq72 r' h), e1],
          by rw [Function.update_apply, if_neg (fun e => hQI r r' hr (by omega) e.symm), e2]⟩
      · subst h
        exact ⟨by rw [Function.update_apply, if_pos rfl],
          by rw [Function.update_apply, if_neg (fun e => hQI r' r' hr hr e.symm), rI, h1]⟩
    · show t.intMem _ = _
      rw [newL_succ, if_neg hne, List.append_nil] at hj ⊢
      rw [t13, Function.update_apply, if_neg (fun e => (hQL r j hr (by omega)).1 e.symm), yL j hj]
    · show t.intMem z = _
      rw [newL_succ, if_neg hne, List.append_nil] at hz2
      rw [t13, Function.update_apply, if_neg (hz1 r (by omega)).1]
      exact yZ z (fun r' hr' => hz1 r' (by omega)) hz2
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma cArith_fin (s : MState) :
    let t := cArith.fin s
    let adj : ℂ := ((s.core.regs 89 : ℂ) + s.core.regs 90 * Complex.I) -
      (1 / 2 : ℂ) * (((s.core.regs 91 : ℂ) + s.core.regs 92 * Complex.I) + ((s.core.regs 93 : ℂ) + s.core.regs 94 * Complex.I))
    let den : ℝ := s.core.regs 85 * s.core.regs 86 * (s.core.ptrs 209 : ℝ)
    t.intMem = s.intMem ∧ t.core.mem = s.core.mem ∧ t.core.ptrs = s.core.ptrs ∧ t.output = s.output ∧
    t.durations = s.durations ∧
    (∀ q, q ≠ 30 → q ≠ 31 → q ≠ 32 → q ≠ 33 → q ≠ 83 → q ≠ 84 → q ≠ 95 → q ≠ 96 → q ≠ 97 → q ≠ 98 → q ≠ 99 →
      t.core.regs q = s.core.regs q) ∧
    ((t.core.regs 83 : ℂ) + t.core.regs 84 * Complex.I) =
      ((s.core.regs 83 : ℂ) + s.core.regs 84 * Complex.I) * ((s.core.regs 87 : ℂ) + s.core.regs 88 * Complex.I) *
        adj / (den : ℂ) ∧ cArith.steps s = 24 := by
  intro t adj den
  simp only [t, cArith]
  simp only [LindbladStructLearn.Mach.Stmt2.fin, LindbladStructLearn.Mach.Stmt2.steps, LindbladStructLearn.Mach.B.sq,   LindbladStructLearn.Mach.B.ps, LindbladStructLearn.Mach.B.pcp, LindbladStructLearn.Mach.B.pin,   LindbladStructLearn.Mach.B.pde, LindbladStructLearn.Mach.B.pad, LindbladStructLearn.Mach.B.psb,   LindbladStructLearn.Mach.B.ild, LindbladStructLearn.Mach.B.ist, LindbladStructLearn.Mach.B.rld,   LindbladStructLearn.Mach.B.rst, LindbladStructLearn.Mach.B.rcn, LindbladStructLearn.Mach.B.rad,   LindbladStructLearn.Mach.B.rsu, LindbladStructLearn.Mach.B.rmu, LindbladStructLearn.Mach.B.rdi,   LindbladStructLearn.Mach.B.skp, LindbladStructLearn.Mach.B.p2r,   LindbladStructLearn.Mach.ains_pset, LindbladStructLearn.Mach.ains_pcopy, LindbladStructLearn.Mach.ains_pinc,   LindbladStructLearn.Mach.ains_pdec, LindbladStructLearn.Mach.ains_padd, LindbladStructLearn.Mach.ains_psub,   LindbladStructLearn.Mach.ains_iload, LindbladStructLearn.Mach.ains_istore, LindbladStructLearn.Mach.ains_load,   LindbladStructLearn.Mach.ains_store, LindbladStructLearn.Mach.ains_const, LindbladStructLearn.Mach.ains_add,   LindbladStructLearn.Mach.ains_sub, LindbladStructLearn.Mach.ains_mul, LindbladStructLearn.Mach.ains_div,   LindbladStructLearn.Mach.ains_p2r, LindbladStructLearn.Mach.tick_eq, Function.update_apply, ↓reduceIte,   Nat.reduceEqDiff]
  refine ⟨by trivial, by trivial, by trivial, by trivial, by trivial, fun q q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 => ?_, ?_, by trivial⟩
  · simp [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11]
  · simp only [adj, den]
    by_cases hd : s.core.regs 85 * s.core.regs 86 * (s.core.ptrs 209 : ℝ) = 0
    · have hd' : ((s.core.regs 85 * s.core.regs 86 * (s.core.ptrs 209 : ℝ) : ℝ) : ℂ) = 0 := by
        rw [hd]; simp
      simp [hd]
    · apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq] <;> field_simp <;> ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma cUpd_fin (s : MState) (h10 : s.core.ptrs 10 = 0) (h11 : s.core.ptrs 11 = 1) (h45 : s.core.ptrs 45 = 2)
    (he : ∀ e, e = 210 ∨ e = 211 ∨ e = 212 → 0 ≤ s.core.ptrs e ∧ s.core.ptrs e ≤ 3) :
    let t := cUpd.fin s
    let adj : ℂ := Complex.I ^ (s.core.ptrs 210).toNat -
      (1 / 2 : ℂ) * (Complex.I ^ (s.core.ptrs 211).toNat + Complex.I ^ (s.core.ptrs 212).toNat)
    let den : ℝ := s.core.regs 85 * s.core.regs 86 * (s.core.ptrs 209 : ℝ)
    t.intMem = s.intMem ∧ t.core.mem = s.core.mem ∧ t.core.ptrs = s.core.ptrs ∧ t.output = s.output ∧
    t.durations = s.durations ∧
    (∀ q, q < 30 ∨ (33 < q ∧ q < 83) ∨ (84 < q ∧ q < 89) ∨ 99 < q → t.core.regs q = s.core.regs q) ∧
    ((t.core.regs 83 : ℂ) + t.core.regs 84 * Complex.I) =
      ((s.core.regs 83 : ℂ) + s.core.regs 84 * Complex.I) * ((s.core.regs 87 : ℂ) + s.core.regs 88 * Complex.I) *
        adj / (den : ℂ) ∧ cUpd.steps s ≤ 60 := by
  intro t adj den
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := ipow_fin 210 89 90 s (by decide) h10 h11 h45
  set s1 := (ipow 210 89 90).fin s
  obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := ipow_fin 211 91 92 s1 (by decide) (by rw [a3]; exact h10)
    (by rw [a3]; exact h11) (by rw [a3]; exact h45)
  set s2 := (ipow 211 91 92).fin s1
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := ipow_fin 212 93 94 s2 (by decide) (by rw [b3, a3]; exact h10)
    (by rw [b3, a3]; exact h11) (by rw [b3, a3]; exact h45)
  set s3 := (ipow 212 93 94).fin s2
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, -⟩ := cArith_fin s3
  have ht : t = cArith.fin s3 := rfl
  have hp3 : s3.core.ptrs = s.core.ptrs := by rw [c3, b3, a3]
  have r3 : ∀ q, q < 89 ∨ 94 < q → s3.core.regs q = s.core.regs q := by
    intro q hq; rw [c6, b6, a6]; simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
  have hs : cUpd.steps s ≤ 60 := (Stmt2.steps_le_msteps _ _).trans (by
    simp [cUpd, ipow, sq, Stmt2.msteps, rcn, rad, rmu, rsu, rdi, p2r])
  refine ⟨by rw [ht, d1, c1, b1, a1], by rw [ht, d2, c2, b2, a2], by rw [ht, d3, hp3],
    by rw [ht, d4, c4, b4, a4], by rw [ht, d5, c5, b5, a5], fun q hq => ?_, ?_, hs⟩
  · rw [ht, d6 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), r3 q (by omega)]
  · rw [ht, d7]
    have e89 : ((s3.core.regs 89 : ℂ) + s3.core.regs 90 * Complex.I) = Complex.I ^ (s.core.ptrs 210).toNat := by
      rw [c6, b6]; simp only [Function.update_apply]
      simp only [show (89:ℕ) ≠ 94 by decide, show (89:ℕ) ≠ 93 by decide, show (89:ℕ) ≠ 92 by decide,
        show (89:ℕ) ≠ 91 by decide, show (90:ℕ) ≠ 94 by decide, show (90:ℕ) ≠ 93 by decide,
        show (90:ℕ) ≠ 92 by decide, show (90:ℕ) ≠ 91 by decide, if_false]
      rw [a6]; simp only [Function.update_apply, show (89:ℕ) ≠ 90 by decide, if_true, if_false]
      exact ipv_eq _ (he 210 (by omega)).1 (he 210 (by omega)).2
    have e91 : ((s3.core.regs 91 : ℂ) + s3.core.regs 92 * Complex.I) = Complex.I ^ (s.core.ptrs 211).toNat := by
      rw [c6]; simp only [Function.update_apply]
      simp only [show (91:ℕ) ≠ 94 by decide, show (91:ℕ) ≠ 93 by decide, show (92:ℕ) ≠ 94 by decide,
        show (92:ℕ) ≠ 93 by decide, if_false]
      rw [b6]; simp only [Function.update_apply, show (91:ℕ) ≠ 92 by decide, if_true, if_false]
      rw [a3]; exact ipv_eq _ (he 211 (by omega)).1 (he 211 (by omega)).2
    have e93 : ((s3.core.regs 93 : ℂ) + s3.core.regs 94 * Complex.I) = Complex.I ^ (s.core.ptrs 212).toNat := by
      rw [c6]; simp only [Function.update_apply, show (93:ℕ) ≠ 94 by decide, if_true, if_false]
      rw [b3, a3]; exact ipv_eq _ (he 212 (by omega)).1 (he 212 (by omega)).2
    rw [e89, e91, e93, r3 83 (by omega), r3 84 (by omega), r3 87 (by omega), r3 88 (by omega), r3 85 (by omega),
      r3 86 (by omega), hp3]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma termE_eq : termE = .seq (pad 174 53 194) (.seq (ild 206 174) (.seq (pad 206 206 202) (.seq (ild 207 206)
    (.seq (rld 86 206) (.seq (pad 174 207 18) (.seq (pde 174) (.seq (pde 174) (.seq (rld 87 174) (.seq (pin 174)
    (.seq (rld 88 174) (.seq (ild 208 207) (.seq (ps 209 0) (.seq (ps 210 0) (.seq (ps 211 0) (.seq (ps 212 0)
    (.seq (ps 213 0) (.seq (pcp 214 207) (.seq (pin 214) (.seq (.loop 208 213 bBody) cUpd))))))))))))))))))) := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma tPre_facts (k : ℕ) (y : MState) (h18 : y.core.ptrs 18 = 3 * k + 3) :
    let ba := y.intMem (y.intMem (y.core.ptrs 53 + y.core.ptrs 194) + y.core.ptrs 202)
    let z := tPre y
    z.intMem = y.intMem ∧ z.core.mem = y.core.mem ∧ z.output = y.output ∧ z.durations = y.durations ∧
    (∀ q, q < 86 ∨ (88 < q) → z.core.regs q = y.core.regs q) ∧
    (∀ p, p ∉ ({174, 206, 207, 208, 209, 210, 211, 212, 213, 214} : Set ℕ) → z.core.ptrs p = y.core.ptrs p) ∧
    z.core.ptrs 214 = ba + 1 ∧ z.core.ptrs 208 = y.intMem ba ∧ z.core.ptrs 213 = 0 ∧ z.core.ptrs 209 = 0 ∧
    z.core.ptrs 210 = 0 ∧ z.core.ptrs 211 = 0 ∧ z.core.ptrs 212 = 0 ∧
    z.core.regs 86 = y.core.mem (y.intMem (y.core.ptrs 53 + y.core.ptrs 194) + y.core.ptrs 202) ∧
    z.core.regs 87 = y.core.mem (ba + 3 * k + 1) ∧ z.core.regs 88 = y.core.mem (ba + 3 * k + 2) := by
  intro ba z
  simp only [z, tPre]
  simp only [ains_pinc, ains_pcopy, ains_pset, ains_iload, ains_load, ains_pdec, ains_padd]
  refine ⟨by trivial, by trivial, by trivial, by trivial, fun q hq => ?_, fun p hp => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply]; repeat rw [if_neg (by omega)]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    simp only [Function.update_apply]
    repeat rw [if_neg (by omega)]
  all_goals simp [Function.update_apply, ba, h18]
  all_goals ring_nf
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 8000000 in
lemma termE_run (k sb : ℕ) (y : MState) (hT : TabE k y) (h18 : y.core.ptrs 18 = 3 * k + 3)
    (site : ℕ → ℤ) (a bb q : ℕ → Fin 4) (inl : ℕ → ℤ)
    (hsb : y.intMem (y.intMem (y.intMem (y.core.ptrs 53 + y.core.ptrs 194) + y.core.ptrs 202)) = sb)
    (hs : ∀ r < sb, y.intMem (y.intMem (y.intMem (y.core.ptrs 53 + y.core.ptrs 194) + y.core.ptrs 202) + 1 + r) = site r)
    (ha : ∀ r < sb, y.intMem (y.intMem (y.intMem (y.core.ptrs 53 + y.core.ptrs 194) + y.core.ptrs 202) + 1 + r + k) = a r)
    (hb : ∀ r < sb, y.intMem (y.intMem (y.intMem (y.core.ptrs 53 + y.core.ptrs 194) + y.core.ptrs 202) + 1 + r + k + k) =
      bb r)
    (hq : ∀ r < sb, y.intMem (y.core.ptrs 72 + site r) = q r)
    (hi : ∀ r < sb, y.intMem (y.core.ptrs 73 + site r) = inl r) (hinl : ∀ r < sb, inl r = 0 ∨ inl r = 1)
    (hdist : ∀ r r', r < sb → r' < sb → r ≠ r' → site r ≠ site r')
    (hW : ∀ z, (∃ r < sb, z = y.core.ptrs 72 + site r ∨ z = y.core.ptrs 73 + site r) ∨
        (∃ j < sb, z = y.core.ptrs 133 + y.core.ptrs 167 + j) →
      (∀ r < sb, z ≠ y.intMem (y.intMem (y.core.ptrs 53 + y.core.ptrs 194) + y.core.ptrs 202) + 1 + r ∧
        z ≠ y.intMem (y.intMem (y.core.ptrs 53 + y.core.ptrs 194) + y.core.ptrs 202) + 1 + r + k ∧
        z ≠ y.intMem (y.intMem (y.core.ptrs 53 + y.core.ptrs 194) + y.core.ptrs 202) + 1 + r + k + k) ∧
      (z < 4 ∨ 36 ≤ z))
    (hQI : ∀ r r', r < sb → r' < sb → y.core.ptrs 72 + site r ≠ y.core.ptrs 73 + site r')
    (hQL : ∀ r j, r < sb → j < sb → y.core.ptrs 72 + site r ≠ y.core.ptrs 133 + y.core.ptrs 167 + j ∧
      y.core.ptrs 73 + site r ≠ y.core.ptrs 133 + y.core.ptrs 167 + j) :
    Runs termE y (fun w => ∃ z, bInv (tPre y) site a bb q inl sb z ∧ w = cUpd.fin (tick z))
      (19 + (sb * 132 + 1) + 60) := by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, -, -, -⟩ := tPre_facts k y h18
  rw [termE_eq]
  refine Runs.ins_pred (i := .pointerAdd 174 53 194) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .integerLoad 206 174) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .pointerAdd 206 206 202) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .integerLoad 207 206) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.load 86 206)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .pointerAdd 174 207 18) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pdec 174)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pdec 174)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.load 87 174)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pinc 174)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.load 88 174)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .integerLoad 208 207) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 209 0)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 210 0)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 211 0)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 212 0)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 213 0)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pcopy 214 207)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pinc 214)) trivial ?_ (by omega)
  rw [show ains (.core (.pinc 214)) (ains (.core (.pcopy 214 207)) (ains (.core (.pset 213 0)) (ains (.core (.pset 212 0))
    (ains (.core (.pset 211 0)) (ains (.core (.pset 210 0)) (ains (.core (.pset 209 0)) (ains (.integerLoad 208 207)
    (ains (.core (.load 88 174)) (ains (.core (.pinc 174)) (ains (.core (.load 87 174)) (ains (.core (.pdec 174))
    (ains (.core (.pdec 174)) (ains (.pointerAdd 174 207 18) (ains (.core (.load 86 206)) (ains (.integerLoad 207 206)
    (ains (.pointerAdd 206 206 202) (ains (.integerLoad 206 174) (ains (.pointerAdd 174 53 194) y)))))))))))))))))) =
    tPre y from rfl]
  have p72 := z6 72 (by simp)
  have p73 := z6 73 (by simp)
  have p133 := z6 133 (by simp)
  have p167 := z6 167 (by simp)
  have hTz : TabE k (tPre y) := {
    tab := by rw [z1]; exact hT.tab
    p46 := by rw [z6 46 (by simp)]; exact hT.p46
    p170 := by rw [z6 170 (by simp)]; exact hT.p170
    p171 := by rw [z6 171 (by simp)]; exact hT.p171
    p47 := by rw [z6 47 (by simp)]; exact hT.p47
    p11 := by rw [z6 11 (by simp)]; exact hT.p11
    p10 := by rw [z6 10 (by simp)]; exact hT.p10
    p45 := by rw [z6 45 (by simp)]; exact hT.p45 }
  have hbl := b_loop k sb (tPre y) hTz site a bb q inl (by rw [z8, hsb]) z9
    (fun r hr => by rw [z1, z7]; exact hs r hr) (fun r hr => by rw [z1, z7]; exact ha r hr)
    (fun r hr => by rw [z1, z7]; exact hb r hr) (fun r hr => by rw [z1, p72]; exact hq r hr)
    (fun r hr => by rw [z1, p73]; exact hi r hr) hinl
    (fun e he => by rcases he with h | h | h <;> subst h <;> simp [z11, z12, z13]) hdist
    (fun z hz => by rw [p72, p73, p133, p167] at hz; rw [z7]; exact hW z hz)
    (fun r r' hr hr' => by rw [p72, p73]; exact hQI r r' hr hr')
    (fun r j hr hj => by rw [p72, p73, p133, p167]; exact hQL r j hr hj)
  refine Runs.seq_pred hbl (fun w hw => ?_) (by omega)
  obtain ⟨z, hz, rfl⟩ := hw
  exact (Runs.fin (st := cUpd) (by simp [cUpd, ipow, sq, Stmt2.NoLoop, Plain]) (tick z)).mono
    (fun v hv => ⟨z, hz, hv⟩) (by
      have := (Stmt2.steps_le_msteps cUpd (tick z)).trans (show cUpd.msteps ≤ 60 by decide); omega)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma pickTerm_lt (D : Tables n k) (j : Fin n) (m c u' u : ℕ)
    (hcell : ∀ c u, D.cell j c = some u → u < D.N j) (h : pickTerm D j m c u' = some u) : u < D.N j := by
  unfold pickTerm at h
  split_ifs at h with h1 h2
  · simp at h; omega
  · exact hcell c u h
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt c0 Q0 sitesL)
variable {n k : ℕ}
lemma pickTerm_lt (D : Tables n k) (j : Fin n) (m c u' u : ℕ)
    (hcell : ∀ c u, D.cell j c = some u → u < D.N j) (h : pickTerm D j m c u' = some u) : u < D.N j := by
  unfold pickTerm at h
  split_ifs at h with h1 h2
  · simp at h; omega
  · exact hcell _ u h
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn
open LindbladStructLearn.Mach.R (siteCnt newSites)
open LindbladStructLearn.Mach.A1 (phexp letterPhase_eq)

/-! ### math glue for the RE refinement -/
lemma card_mod_eq (L pos : ℕ) (hL : 0 < L) (hpos : pos < L) (N : ℕ) :
    ((Finset.range N).filter (fun v => v % L = pos)).card = N / L + (if pos < N % L then 1 else 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hn : N ∉ (Finset.range N).filter (fun v => v % L = pos) := by simp
    have hq := Nat.div_add_mod N L
    have hr := Nat.mod_lt N hL
    have key : ((if N % L = pos then insert N ((Finset.range N).filter (fun v => v % L = pos))
        else (Finset.range N).filter (fun v => v % L = pos))).card =
        N / L + (if pos < N % L then 1 else 0) + (if N % L = pos then 1 else 0) := by
      by_cases he : N % L = pos
      · rw [if_pos he, if_pos he, Finset.card_insert_of_notMem hn, ih, if_neg (show ¬ pos < N % L by omega)]
      · rw [if_neg he, if_neg he, ih, add_zero]
    rw [key]
    by_cases hc : N % L + 1 < L
    · have h1 : (N + 1) / L = N / L ∧ (N + 1) % L = N % L + 1 :=
        (Nat.div_mod_unique hL).2 ⟨by linarith, hc⟩
      rw [h1.1, h1.2]
      split_ifs <;> omega
    · have h1 : (N + 1) / L = N / L + 1 ∧ (N + 1) % L = 0 :=
        (Nat.div_mod_unique hL).2 ⟨by rw [Nat.mul_add, Nat.mul_one]; omega, hL⟩
      rw [h1.1, h1.2]
      split_ifs <;> omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn
open LindbladStructLearn.Mach.R (siteCnt newSites)
open LindbladStructLearn.Mach.A1 (phexp letterPhase_eq)

/-! ### math glue for the RE refinement -/
lemma siteCnt_eq (b L pos : ℕ) (hL : 0 < L) (hpos : pos < L) :
    siteCnt b L pos = 2 ^ b / L + (if pos < 2 ^ b % L then 1 else 0) := card_mod_eq L pos hL hpos _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn
open LindbladStructLearn.Mach.R (siteCnt newSites)
open LindbladStructLearn.Mach.A1 (phexp letterPhase_eq)

/-! ### math glue for the RE refinement -/
lemma pref_nonneg (bits : ℤ → ℤ) (bp : ℤ) (j : ℕ) : 0 ≤ pref bits bp j := by
  induction j with
  | zero => simp [pref]
  | succ j ih => simp only [pref]; split_ifs <;> positivity
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn
open LindbladStructLearn.Mach.R (siteCnt newSites)
open LindbladStructLearn.Mach.A1 (phexp letterPhase_eq)

/-! ### math glue for the RE refinement -/
lemma pref_lt (bits : ℤ → ℤ) (bp : ℤ) (j : ℕ) : pref bits bp j < 2 ^ j := by
  induction j with
  | zero => simp [pref]
  | succ j ih =>
    have := pow_pos (show (0 : ℤ) < 2 by norm_num) j
    simp only [pref, pow_succ]; split_ifs <;> omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn
open LindbladStructLearn.Mach.R (siteCnt newSites)
open LindbladStructLearn.Mach.A1 (phexp letterPhase_eq)

/-! ### math glue for the RE refinement -/
lemma pref_mod (bits : ℤ → ℤ) (bp : ℤ) (j m : ℕ) : pref bits bp (j + m) % 2 ^ j = pref bits bp j := by
  induction m with
  | zero => exact Int.emod_eq_of_lt (pref_nonneg _ _ _) (pref_lt _ _ _)
  | succ m ih =>
    rw [← add_assoc]; simp only [pref]
    split_ifs
    · rw [show (2 : ℤ) ^ (j + m) = 2 ^ j * 2 ^ m by rw [pow_add], Int.add_mul_emod_self_left, ih]
    · rw [add_zero, ih]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn
open LindbladStructLearn.Mach.R (siteCnt newSites)
open LindbladStructLearn.Mach.A1 (phexp letterPhase_eq)

/-! ### math glue for the RE refinement -/
lemma pref_toNat_mod (bits : ℤ → ℤ) (bp : ℤ) (j L : ℕ) (h : j ≤ L) :
    (pref bits bp L).toNat % 2 ^ j = (pref bits bp j).toNat := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 := pref_mod bits bp j m
  have h0 := pref_nonneg bits bp (j + m)
  have h2 := pref_nonneg bits bp j
  have e2 : ((2 : ℤ) ^ j).toNat = 2 ^ j := by norm_cast
  rw [← h1, Int.toNat_emod h0 (by positivity), e2]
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
lemma adj_sites (b : Pauli n × Pauli n) (Q : Pauli n) (site : ℕ → Fin n) (sb : ℕ)
    (hinj : Set.InjOn site (Finset.range sb)) (himg : (Finset.range sb).image site = pairSupport b) :
    adjTermCoeff b Q =
      Complex.I ^ (∑ r ∈ Finset.range sb, (phexp (b.2 (site r)) (Q (site r)) +
        phexp (letterMul (b.2 (site r)) (Q (site r))) (b.1 (site r)))) -
      (1 / 2 : ℂ) * (Complex.I ^ (∑ r ∈ Finset.range sb, (phexp (b.2 (site r)) (b.1 (site r)) +
          phexp (letterMul (b.2 (site r)) (b.1 (site r))) (Q (site r)))) +
        Complex.I ^ (∑ r ∈ Finset.range sb, (phexp (Q (site r)) (b.2 (site r)) +
          phexp (letterMul (Q (site r)) (b.2 (site r))) (b.1 (site r))))) := by
  unfold adjTermCoeff
  rw [phase2_sites b site sb hinj himg b.2 Q (pauliProd b.2 Q) b.1 (fun i h1 h2 => by
      simp [pauliProd, h1, h2, lp0l, lpl0]),
    phase2_sites b site sb hinj himg b.2 b.1 (pauliProd b.2 b.1) Q (fun i h1 h2 => by
      simp [pauliProd, h1, h2, lp0l, lpl0, lm0l]),
    phase2_sites b site sb hinj himg Q b.2 (pauliProd Q b.2) b.1 (fun i h1 h2 => by
      simp [pauliProd, h1, h2, lp0l, lpl0, lml0])]
  rfl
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
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn
open LindbladStructLearn.Mach.R (siteCnt newSites)
open LindbladStructLearn.Mach.A1 (phexp letterPhase_eq)

/-! ### math glue for the RE refinement -/
variable {n k : ℕ}
lemma newSites_eq (L : List (Fin n)) (bI : Idx n k) (site : ℕ → Fin n) (sb : ℕ)
    (hmono : ∀ r r', r < r' → r' < sb → site r < site r') (himg : (Finset.range sb).image site = pairSupport bI.1) :
    newSites L bI = ((List.range sb).filter (fun r => site r ∉ L)).map site := by
  unfold newSites
  rw [sort_sites _ site sb hmono himg, List.filter_map]
  rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
variable {n k : ℕ}
lemma pref_eq_toNat (bits : ℤ → ℤ) (bp : ℤ) (j : ℕ) : pref bits bp j = ((pref bits bp j).toNat : ℤ) :=
  (Int.toNat_of_nonneg (pref_nonneg _ _ _)).symm
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
variable {n k : ℕ}
set_option maxHeartbeats 4000000 in
lemma step_decode (D : U.Tables n k) (x : Idx n k → ℂ) (M0 : ℤ → ℤ) (RO : ℤ → Prop)
    (NC LB BPJ CB A72 A133 : ℤ) (BG BG' : ℕ) (σ : ℂ × Pauli n × List (Fin n)) (y W : MState)
    (bits : ℤ → ℤ) (w bp : ℤ) (b : ℕ)
    (hS : SCtx n k NC LB BPJ CB A72 A133 BG BG' y) (hE : Enc A72 A133 σ y)
    (hfr : ∀ z, RO z → y.intMem z = M0 z) (hT : TabsAt D x M0 y.core.mem NC LB BPJ CB RO)
    (hblk : StepAt M0 bits BG BG' w bp b) (hbRO : ∀ i : ℕ, i < b + BG + BG' + 8 → RO (w + i))
    (h166 : y.core.ptrs 166 = w) (hL : σ.2.2 ≠ []) (hOK : U.TabOK D) (hBG : D.BG = BG) (hBG' : D.BG' = BG')
    (hW : StepFacts y W b (pref bits bp b).toNat (2 ^ b) σ.2.2.length) :
    let ω := omDec bits bp b BG BG'
    let hl : 0 < σ.2.2.length := List.length_pos_of_ne_nil hL
    let j := σ.2.2.get ⟨ω.1 % σ.2.2.length, Nat.mod_lt _ hl⟩
    W.core.ptrs 194 = ((j : ℕ) : ℤ) ∧
    (W.core.ptrs 203 ≤ 0 ↔ U.pickTerm D j ω.2.1 ω.2.2.1 ω.2.2.2 = none) ∧
    ∀ u, U.pickTerm D j ω.2.1 ω.2.2.1 ω.2.2.2 = some u → W.core.ptrs 202 = u := by
  intro ω hl j
  have hj : W.core.ptrs 194 = ((j : ℕ) : ℤ) := by
    rw [hW.p194, hS.p133]
    exact hE.ll _ _
  have hN : W.core.ptrs 199 = D.N j := by
    rw [hW.p199, ← hW.p194, hj, hS.p52, hfr _ (hT.N j).2, (hT.N j).1]
  have hB : W.core.ptrs 200 = D.Bp j := by
    rw [hW.p200, ← hW.p194, hj, hS.p70, hfr _ (hT.Bp j).2, (hT.Bp j).1]
  have hBp1 := hOK.BG_le j
  have hBp2 := hOK.BG'_le j
  rw [hBG] at hBp1; rw [hBG'] at hBp2
  -- the m3 value
  have h189 : W.core.ptrs 189 = pref bits (bp + b) 3 := by
    have hro := hbRO (b + 5) (by omega)
    push_cast at hro
    rw [show w + ((b : ℤ) + 5) = w + b + 5 by ring] at hro
    rw [hW.p189, h166, hfr _ hro]
    have := hblk.2.2.1 3 le_rfl; push_cast at this
    rw [show w + (b : ℤ) + 5 = w + b + 2 + 3 by ring, this]
  have hm3lt := pref_lt bits (bp + b) 3
  -- the uniform branch value
  have hu' : W.intMem (W.core.ptrs 191 + W.core.ptrs 200) = ((ω.2.2.2 % 2 ^ D.Bp j : ℕ) : ℤ) := by
    rw [hW.intMem, hW.p191, hB, h166, hS.p79]
    have hro := hbRO (b + 7 + BG + D.Bp j) (by omega); push_cast at hro
    rw [show w + b + 6 + (BG : ℤ) + 1 + (D.Bp j : ℕ) = w + (b + 7 + BG + D.Bp j) by push_cast; ring, hfr _ hro]
    have := hblk.2.2.2.2 (D.Bp j) hBp2; push_cast at this
    rw [show w + ((b : ℤ) + 7 + BG + (D.Bp j : ℕ)) = w + b + 7 + BG + (D.Bp j : ℕ) by ring, this]
    simp only [ω, omDec]
    rw [pref_toNat_mod _ _ _ _ hBp2]
    exact pref_eq_toNat _ _ _
  -- the cell branch value
  have hc : W.intMem (W.core.ptrs 190 + W.core.ptrs 200 + 3) = ((ω.2.2.1 % 2 ^ (D.Bp j + 3) : ℕ) : ℤ) := by
    rw [hW.intMem, hW.p190, hB, h166]
    have hro := hbRO (b + 6 + (D.Bp j + 3)) (by omega); push_cast at hro
    rw [show w + b + 6 + ((D.Bp j : ℕ) : ℤ) + 3 = w + (b + 6 + ((D.Bp j : ℕ) + 3)) by ring, hfr _ hro]
    have := hblk.2.2.2.1 (D.Bp j + 3) hBp1; push_cast at this
    rw [show w + ((b : ℤ) + 6 + ((D.Bp j : ℕ) + 3)) = w + b + 6 + ((D.Bp j : ℕ) + 3) by ring, this]
    simp only [ω, omDec]
    rw [pref_toNat_mod _ _ _ _ hBp1]
    exact pref_eq_toNat _ _ _
  have hcl : ω.2.2.1 % 2 ^ (D.Bp j + 3) < 2 ^ (D.Bp j + 3) := Nat.mod_lt _ (by positivity)
  have hcell : W.intMem (W.intMem (W.core.ptrs 71 + W.core.ptrs 194) + (ω.2.2.1 % 2 ^ (D.Bp j + 3) : ℕ)) =
      cellEnc (D.cell j (ω.2.2.1 % 2 ^ (D.Bp j + 3))) := by
    rw [hW.intMem, hW.ptrs 71 (by omega), hS.p71, hj, hfr _ (hT.cb j), hfr _ (hT.cell j _ hcl).2,
      (hT.cell j _ hcl).1]
  have hm7 : (7 ≤ W.core.ptrs 189) ↔ ω.2.1 = 7 := by
    rw [h189, pref_eq_toNat]; simp only [ω, omDec]
    have := pref_eq_toNat bits (bp + b) 3; omega
  have h202 := hW.p202
  have h203 := hW.p203
  unfold selVal at h202 h203
  by_cases h7 : ω.2.1 = 7
  · have h7' : 7 ≤ W.core.ptrs 189 := hm7.2 h7
    rw [if_pos h7'] at h202 h203
    simp only at h202 h203
    rw [hu'] at h202 h203
    rw [hN] at h203
    refine ⟨hj, ?_, fun u hu => ?_⟩
    · simp only [U.pickTerm, if_pos h7]
      split_ifs at h203 ⊢ with c1 c2 c2 <;> first | omega | simp_all
    · simp only [U.pickTerm, if_pos h7] at hu
      split_ifs at hu with c1
      simp at hu; rw [h202, ← hu]
  · have h7' : ¬ 7 ≤ W.core.ptrs 189 := fun h => h7 (hm7.1 h)
    rw [if_neg h7'] at h202 h203
    simp only at h202 h203
    rw [hc, hcell] at h202 h203
    refine ⟨hj, ?_, fun u hu => ?_⟩
    · simp only [U.pickTerm, if_neg h7]
      cases hd : D.cell j (ω.2.2.1 % 2 ^ (D.Bp j + 3)) with
      | none => simp [hd, cellEnc] at h203 ⊢; rw [h203]
      | some u => simp [hd, cellEnc] at h203 ⊢; rw [h203]; omega
    · simp only [U.pickTerm, if_neg h7] at hu
      rw [h202, hu]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
variable {n k : ℕ}
lemma stepR_none (x : Idx n k → ℂ) (D : U.Tables n k) (s : ℕ) (σ : ℂ × Pauli n × List (Fin n))
    (ω : ℕ × ℕ × ℕ × ℕ) (hL : 0 < σ.2.2.length)
    (hp : U.pickTerm D (σ.2.2.get ⟨ω.1 % σ.2.2.length, Nat.mod_lt _ hL⟩) ω.2.1 ω.2.2.1 ω.2.2.2 = none) :
    U.stepR x D s σ ω = (0, σ.2.1, σ.2.2) := by
  unfold U.stepR
  rw [dif_neg (by omega)]
  simp only
  rw [hp]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
variable {n k : ℕ}
lemma stepR_some (x : Idx n k → ℂ) (D : U.Tables n k) (s : ℕ) (σ : ℂ × Pauli n × List (Fin n))
    (ω : ℕ × ℕ × ℕ × ℕ) (hL : 0 < σ.2.2.length) (u : ℕ)
    (hp : U.pickTerm D (σ.2.2.get ⟨ω.1 % σ.2.2.length, Nat.mod_lt _ hL⟩) ω.2.1 ω.2.2.1 ω.2.2.2 = some u) :
    let j := σ.2.2.get ⟨ω.1 % σ.2.2.length, Nat.mod_lt _ hL⟩
    U.stepR x D s σ ω =
      (σ.1 * (1 / (((U.piSite D s σ.2.2.length (ω.1 % σ.2.2.length) * U.pTerm D j u : ℝ) : ℂ) *
          ((σ.2.2.toFinset ∩ pairSupport (D.e j u).1).card : ℂ))) * x (D.e j u) *
          adjTermCoeff (D.e j u).1 σ.2.1,
        adjTermPauli (D.e j u).1 σ.2.1, σ.2.2 ++ newSites σ.2.2 (D.e j u)) := by
  intro j
  unfold U.stepR
  rw [dif_neg (by omega)]
  simp only
  rw [hp]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
variable {n k : ℕ}
lemma card_inter_sites (L : List (Fin n)) (S : Finset (Fin n)) (site : ℕ → Fin n) (sb : ℕ)
    (hinj : Set.InjOn site (Finset.range sb)) (himg : (Finset.range sb).image site = S) :
    ((L.toFinset ∩ S).card : ℝ) = ∑ r ∈ Finset.range sb, (if site r ∈ L then (1 : ℝ) else 0) := by
  rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter, ← himg,
    Finset.sum_image (fun r hr r' hr' e => hinj hr hr' e)]
  push_cast
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp [List.mem_toFinset]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
variable {n k : ℕ}
lemma newL_eq (L : List (Fin n)) (site : ℕ → Fin n) (sb : ℕ) :
    newL (fun r => ((site r : ℕ) : ℤ)) (fun r => if site r ∈ L then 1 else 0) sb =
      (((List.range sb).filter (fun r => site r ∉ L)).map site).map (fun i : Fin n => ((i : ℕ) : ℤ)) := by
  unfold newL
  rw [List.map_map]
  congr 1
  congr 1
  funext r
  by_cases h : site r ∈ L <;> simp [h]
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
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
variable {n k : ℕ}
set_option maxHeartbeats 8000000 in
lemma term_branch (D : U.Tables n k) (x : Idx n k → ℂ) (M0 : ℤ → ℤ) (cap : ℕ)
    (NC LB BPJ CB A72 A133 : ℤ) (BG BG' : ℕ) (s : ℕ) (σ : ℂ × Pauli n × List (Fin n)) (y W : MState)
    (bits : ℤ → ℤ) (w bp : ℤ) (b : ℕ)
    (hS : SCtx n k NC LB BPJ CB A72 A133 BG BG' y) (hE : Enc A72 A133 σ y)
    (hfr : ∀ z, ROr A72 A133 n cap z → y.intMem z = M0 z)
    (hT : TabsAt D x M0 y.core.mem NC LB BPJ CB (ROr A72 A133 n cap))
    (hblk : StepAt M0 bits BG BG' w bp b) (hbRO : ∀ i : ℕ, i < b + BG + BG' + 8 → ROr A72 A133 n cap (w + i))
    (h166 : y.core.ptrs 166 = w) (hL : σ.2.2 ≠ []) (hOK : U.TabOK D) (hBG : D.BG = BG) (hBG' : D.BG' = BG')
    (hbs : D.bs s = b) (hcap : σ.2.2.length + k ≤ cap) (hA72 : 36 ≤ A72) (hA : A72 + 2 * n ≤ A133)
    (hW : StepFacts y W b (pref bits bp b).toNat (2 ^ b) σ.2.2.length) (hflag : ¬ W.core.ptrs 203 ≤ 0) :
    Runs termE (tick W) (fun Z => StepPost y M0 (ROr A72 A133 n cap) A72 A133
      (U.stepR x D s σ (omDec bits bp b BG BG')) Z ∧ Z.core.ptrs 186 = b) (19 + (k * 132 + 1) + 60) := by
  obtain ⟨hj, hfl, h202⟩ := step_decode D x M0 (ROr A72 A133 n cap) NC LB BPJ CB A72 A133 BG BG' σ y W bits w bp b
    hS hE hfr hT hblk hbRO h166 hL hOK hBG hBG' hW
  set ω := omDec bits bp b BG BG' with hω
  have hl : 0 < σ.2.2.length := List.length_pos_of_ne_nil hL
  set j := σ.2.2.get ⟨ω.1 % σ.2.2.length, Nat.mod_lt _ hl⟩ with hjdef
  obtain ⟨u, hu⟩ : ∃ u, U.pickTerm D j ω.2.1 ω.2.2.1 ω.2.2.2 = some u := by
    cases h : U.pickTerm D j ω.2.1 ω.2.2.1 ω.2.2.2 with
    | none => exact absurd (hfl.2 h) hflag
    | some u => exact ⟨u, rfl⟩
  have hu2 := h202 u hu
  have huN : u < D.N j := U.pickTerm_lt D j _ _ _ u (hOK.cell_lt j) hu
  obtain ⟨hrec, hrecRO⟩ := hT.recs j u huN
  set bI := D.e j u with hbI
  set ba := M0 (M0 (LB + (j : ℕ)) + u) with hba
  obtain ⟨site, hmono, himg, hsz, hcells, hval⟩ := hrec
  set sb := (pairSupport bI.1).card with hsb
  have hsbk : sb ≤ k := bI.2.2
  -- reading through `W`
  have hWi : W.intMem = y.intMem := hW.intMem
  have hLBj : W.intMem (W.core.ptrs 53 + W.core.ptrs 194) = M0 (LB + (j : ℕ)) := by
    rw [hWi, hW.ptrs 53 (by omega), hS.p53, hj, hfr _ (hT.lb j)]
  have hbaW : W.intMem (W.intMem (W.core.ptrs 53 + W.core.ptrs 194) + W.core.ptrs 202) = ba := by
    rw [hLBj, hu2, hWi, hfr _ (hT.pt j u huN).2]
  have hcellW : ∀ i : ℕ, i ≤ 3 * k + 2 → W.intMem (ba + i) = M0 (ba + i) := fun i hi => by
    rw [hWi, hfr _ (hrecRO i hi)]
  have hcell0 : W.intMem ba = M0 ba := by
    have := hcellW 0 (by omega); simpa using this
  have hcellR : ∀ i : ℕ, i ≤ 3 * k + 2 → ROr A72 A133 n cap (ba + i) := hrecRO
  have p72W : W.core.ptrs 72 = A72 := by rw [hW.ptrs 72 (by omega), hS.p72]
  have p73W : W.core.ptrs 73 = A72 + n := by rw [hW.ptrs 73 (by omega), hS.p73]
  have p133W : W.core.ptrs 133 = A133 := by rw [hW.ptrs 133 (by omega), hS.p133]
  have p167W : W.core.ptrs 167 = σ.2.2.length := by rw [hW.ptrs 167 (by omega), hE.len]
  have hsite_lt : ∀ r, ((site r : ℕ) : ℤ) < n := fun r => by exact_mod_cast (site r).isLt
  have hsite_nn : ∀ r, (0 : ℤ) ≤ ((site r : ℕ) : ℤ) := fun r => by positivity
  -- written cells are outside the read-only region and above the tables
  have hWr : ∀ z, (∃ r < sb, z = W.core.ptrs 72 + ((site r : ℕ) : ℤ) ∨ z = W.core.ptrs 73 + ((site r : ℕ) : ℤ)) ∨
      (∃ j' < sb, z = W.core.ptrs 133 + W.core.ptrs 167 + j') → ¬ ROr A72 A133 n cap z ∧ 36 ≤ z := by
    intro z hz
    rw [p72W, p73W, p133W, p167W] at hz
    unfold ROr
    rcases hz with ⟨r, hr, h | h⟩ | ⟨j', hj', h⟩
    · have := hsite_lt r; have := hsite_nn r; constructor <;> omega
    · have := hsite_lt r; have := hsite_nn r; constructor <;> omega
    · constructor <;> omega
  have hrun := termE_run k sb (tick W)
    (TabE_of k y (tick W) hS.tab (by simp [hWi]) (fun p hp => by simp only [tick_eq]; exact hW.ptrs p (by omega)))
    (by simp only [tick_eq]; rw [hW.ptrs 18 (by omega), hS.p18])
    (fun r => ((site r : ℕ) : ℤ)) (fun r => bI.1.1 (site r)) (fun r => bI.1.2 (site r)) (fun r => σ.2.1 (site r))
    (fun r => if site r ∈ σ.2.2 then 1 else 0)
    (by simp only [tick_eq]; rw [hbaW, hcell0, hsz])
    (fun r hr => by
      simp only [tick_eq]; rw [hbaW]
      have h1 := hcellR (1 + r) (by omega); push_cast at h1; rw [← add_assoc] at h1
      rw [hWi, hfr _ h1]; exact (hcells r hr).1)
    (fun r hr => by
      simp only [tick_eq]; rw [hbaW]
      have h1 := hcellR (1 + r + k) (by omega); push_cast at h1; rw [← add_assoc, ← add_assoc] at h1
      rw [hWi, hfr _ h1]; exact (hcells r hr).2.1)
    (fun r hr => by
      simp only [tick_eq]; rw [hbaW]
      have h1 := hcellR (1 + r + k + k) (by omega); push_cast at h1
      rw [show ba + (1 + (r : ℤ) + k + k) = ba + 1 + r + k + k by ring] at h1
      rw [hWi, hfr _ h1]; exact (hcells r hr).2.2)
    (fun r hr => by simp only [tick_eq]; rw [hWi, p72W]; exact hE.qa (site r))
    (fun r hr => by simp only [tick_eq]; rw [hWi, p73W]; exact hE.inl (site r))
    (fun r hr => by by_cases h : site r ∈ σ.2.2 <;> simp [h])
    (fun r r' hr hr' hne => by
      intro e
      have e' : site r = site r' := Fin.ext (by exact_mod_cast e)
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact (hmono r r' h hr').ne e'
      · exact (hmono r' r h hr).ne e'.symm)
    (fun z hz => by
      simp only [tick_eq] at hz ⊢
      obtain ⟨hno, h36⟩ := hWr z hz
      rw [hbaW]
      refine ⟨fun r hr => ⟨?_, ?_, ?_⟩, Or.inr h36⟩
      · intro e; apply hno; have h1 := hcellR (1 + r) (by omega); push_cast at h1
        rw [e, show ba + 1 + (r : ℤ) = ba + (1 + r) by ring]; exact h1
      · intro e; apply hno; have h1 := hcellR (1 + r + k) (by omega); push_cast at h1
        rw [e, show ba + 1 + (r : ℤ) + k = ba + (1 + r + k) by ring]; exact h1
      · intro e; apply hno; have h1 := hcellR (1 + r + k + k) (by omega); push_cast at h1
        rw [e, show ba + 1 + (r : ℤ) + k + k = ba + (1 + r + k + k) by ring]; exact h1)
    (fun r r' hr hr' => by
      simp only [tick_eq]; rw [p72W, p73W]; have := hsite_lt r; have := hsite_nn r'; omega)
    (fun r j' hr hj' => by
      simp only [tick_eq]; rw [p72W, p73W, p133W, p167W]; have := hsite_lt r; have := hsite_nn r
      constructor <;> omega)
  refine hrun.mono (fun Z hZ => ?_) (by omega)
  obtain ⟨z, hb, rfl⟩ := hZ
  have h18W : (tick W).core.ptrs 18 = 3 * k + 3 := by simp only [tick_eq]; rw [hW.ptrs 18 (by omega), hS.p18]
  obtain ⟨t1, t2, t3, t4, t5, t6, -, -, -, t10, t11, t12, t13, t14, t15, t16⟩ := tPre_facts k (tick W) h18W
  obtain ⟨b1, b2, b3, b4, b5, -, -, b8, b9, b10, b11, b12, b13, b14, b15⟩ := hb
  set X := tPre (tick W) with hX
  have hXp : ∀ p, p ≠ 174 → p < 206 ∨ 214 < p → X.core.ptrs p = W.core.ptrs p := fun p h1 h2 => by
    rw [t6 p (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega)]; rfl
  have hzp : ∀ p, p ∉ bScr → p ≠ 174 → p < 206 ∨ 214 < p → z.core.ptrs p = W.core.ptrs p := fun p h0 h1 h2 => by
    rw [b5 p h0, hXp p h1 h2]
  have z10 : (tick z).core.ptrs 10 = 0 := by
    simp only [tick_eq]; rw [hzp 10 (by simp [bScr]) (by omega) (by omega), hW.ptrs 10 (by omega), hS.tab.p10]
  have z11 : (tick z).core.ptrs 11 = 1 := by
    simp only [tick_eq]; rw [hzp 11 (by simp [bScr]) (by omega) (by omega), hW.ptrs 11 (by omega), hS.tab.p11]
  have z45 : (tick z).core.ptrs 45 = 2 := by
    simp only [tick_eq]; rw [hzp 45 (by simp [bScr]) (by omega) (by omega), hW.ptrs 45 (by omega), hS.tab.p45]
  have he : ∀ e, e = 210 ∨ e = 211 ∨ e = 212 → 0 ≤ (tick z).core.ptrs e ∧ (tick z).core.ptrs e ≤ 3 := by
    intro e he; simp only [tick_eq]
    rcases he with rfl | rfl | rfl
    · rw [b8, t11]; constructor <;> omega
    · rw [b9, t12]; constructor <;> omega
    · rw [b10, t13]; constructor <;> omega
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, -⟩ := cUpd_fin (tick z) z10 z11 z45 he
  rw [stepR_some x D s σ ω hl u hu]
  change StepPost y M0 _ A72 A133 (σ.1 * (1 / (((U.piSite D s σ.2.2.length (ω.1 % σ.2.2.length) * U.pTerm D j u : ℝ) : ℂ) *
    ((σ.2.2.toFinset ∩ pairSupport bI.1).card : ℂ))) * x bI * adjTermCoeff bI.1 σ.2.1,
    adjTermPauli bI.1 σ.2.1, σ.2.2 ++ newSites σ.2.2 bI) (cUpd.fin (tick z)) ∧ (cUpd.fin (tick z)).core.ptrs 186 = b
  -- shared facts
  have hZi : (cUpd.fin (tick z)).intMem = z.intMem := by rw [c1]; rfl
  have hXi : X.intMem = y.intMem := by rw [t1]; simp only [tick_eq]; exact hWi
  have hX72 : X.core.ptrs 72 = A72 := by rw [hXp 72 (by omega) (by omega), p72W]
  have hX73 : X.core.ptrs 73 = A72 + n := by rw [hXp 73 (by omega) (by omega), p73W]
  have hX133 : X.core.ptrs 133 = A133 := by rw [hXp 133 (by omega) (by omega), p133W]
  have hX167 : X.core.ptrs 167 = σ.2.2.length := by rw [hXp 167 (by omega) (by omega), p167W]
  have hnewL := newL_eq σ.2.2 site sb
  have hnew := newSites_eq σ.2.2 bI site sb hmono himg
  have hnl : (newL (fun r => ((site r : ℕ) : ℤ)) (fun r => if site r ∈ σ.2.2 then 1 else 0) sb).length ≤ sb :=
    newL_length_le _ _ _
  -- unchanged cells
  have hunch : ∀ z', (∀ r < sb, z' ≠ A72 + ((site r : ℕ) : ℤ) ∧ z' ≠ A72 + n + ((site r : ℕ) : ℤ)) →
      (∀ j' < sb, z' ≠ A133 + σ.2.2.length + j') → z.intMem z' = y.intMem z' := by
    intro z' h1 h2
    rw [b15 z' (fun r hr => by rw [hX72, hX73]; exact h1 r hr) (fun j' hj' => by
      rw [hX133, hX167]; exact h2 j' (by omega)), hXi]
  have himgm : ∀ i : Fin n, i ∈ pairSupport bI.1 ↔ ∃ r < sb, site r = i := by
    intro i; rw [← himg]; simp
  refine ⟨⟨⟨?_, fun i => ?_, fun i => ?_, ?_, fun j' hj' => ?_⟩, fun z' hz' => ?_, ?_, ?_, ?_, fun p hp => ?_,
    fun q hq => ?_⟩, ?_⟩
  · -- the coefficient
    have hinj : Set.InjOn site (Finset.range sb) := by
      intro r hr r' hr' e
      simp only [Finset.coe_range, Set.mem_Iio] at hr hr'
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact (hmono r r' h hr').ne e
      · exact (hmono r' r h hr).ne e.symm
    rw [c7]
    simp only [tick_eq] at t14 t15 t16 ⊢
    have hc0 : ((z.core.regs 83 : ℂ) + z.core.regs 84 * Complex.I) = σ.1 := by
      rw [b2, t5 83 (by omega), t5 84 (by omega)]; simp only [tick_eq]
      rw [hW.regs 83 (by omega) (by omega), hW.regs 84 (by omega) (by omega)]; exact hE.c
    have hxb : ((z.core.regs 87 : ℂ) + z.core.regs 88 * Complex.I) = x bI := by
      rw [b2, t15, t16, hbaW, hW.mem]; exact hval
    have hadj : Complex.I ^ (z.core.ptrs 210).toNat -
        (1 / 2 : ℂ) * (Complex.I ^ (z.core.ptrs 211).toNat + Complex.I ^ (z.core.ptrs 212).toNat) =
        adjTermCoeff bI.1 σ.2.1 := by
      rw [b8, b9, b10, t11, t12, t13, adj_sites bI.1 σ.2.1 site sb hinj himg]
      simp only [esum, zero_add]
      rw [I_pow_mod4 (∑ r ∈ Finset.range sb, (phexp (bI.1.2 (site r)) (σ.2.1 (site r)) +
          phexp (letterMul (bI.1.2 (site r)) (σ.2.1 (site r))) (bI.1.1 (site r))))]
      rw [I_pow_mod4 (∑ r ∈ Finset.range sb, (phexp (bI.1.2 (site r)) (bI.1.1 (site r)) +
          phexp (letterMul (bI.1.2 (site r)) (bI.1.1 (site r))) (σ.2.1 (site r))))]
      rw [I_pow_mod4 (∑ r ∈ Finset.range sb, (phexp (σ.2.1 (site r)) (bI.1.2 (site r)) +
          phexp (letterMul (σ.2.1 (site r)) (bI.1.2 (site r))) (bI.1.1 (site r))))]
      congr 3 <;> omega
    have h85 : z.core.regs 85 = U.piSite D s σ.2.2.length (ω.1 % σ.2.2.length) := by
      rw [b2, t5 85 (by omega)]; simp only [tick_eq]; rw [hW.r85]
      unfold U.piSite; rw [hbs, siteCnt_eq b _ _ hl (Nat.mod_lt _ hl)]
      simp only [ω, omDec]; push_cast; rfl
    have h86 : z.core.regs 86 = U.pTerm D j u := by
      rw [b2, t14, hLBj, hu2, hW.mem]; exact (hT.pt j u huN).1
    have h209 : (z.core.ptrs 209 : ℝ) = ((σ.2.2.toFinset ∩ pairSupport bI.1).card : ℝ) := by
      rw [b11, t10, card_inter_sites σ.2.2 (pairSupport bI.1) site sb hinj himg]
      push_cast; simp [apply_ite]
    rw [hc0, hxb, hadj, h85, h86, h209]
    push_cast; ring
  · -- the letters of `Q`
    rw [hZi]
    by_cases hi : i ∈ pairSupport bI.1
    · obtain ⟨r, hr, rfl⟩ := (himgm _).1 hi
      have := (b13 r hr).1; rw [hX72] at this; rw [this]; rfl
    · rw [hunch _ (fun r hr => ⟨fun e => ?_, fun e => ?_⟩) (fun j' hj' => ?_), hE.qa i]
      · have h1 : bI.1.1 i = 0 ∧ bI.1.2 i = 0 := by
          simpa [pairSupport, support] using hi
        show ((σ.2.1 i : ℕ) : ℤ) = ((letterMul (letterMul (bI.1.2 i) (σ.2.1 i)) (bI.1.1 i) : ℕ) : ℤ)
        rw [h1.1, h1.2, lm0l, lml0]
      · apply hi; rw [himgm]; refine ⟨r, hr, Fin.ext ?_⟩; have : ((i : ℕ) : ℤ) = ((site r : ℕ) : ℤ) := by linarith
        exact_mod_cast this.symm
      · have := hsite_nn r; have := i.isLt; omega
      · have := i.isLt; omega
  · -- the list-membership flags
    rw [hZi]
    by_cases hi : i ∈ pairSupport bI.1
    · obtain ⟨r, hr, rfl⟩ := (himgm _).1 hi
      have := (b13 r hr).2; rw [hX73] at this; rw [this, if_pos]
      rcases em (site r ∈ σ.2.2) with h | h
      · exact List.mem_append_left _ h
      · refine List.mem_append_right _ ?_
        unfold R.newSites
        exact List.mem_filter.2 ⟨(Finset.mem_sort _).2 ((himgm _).2 ⟨r, hr, rfl⟩), by simpa using h⟩
    · rw [hunch _ (fun r hr => ⟨fun e => ?_, fun e => ?_⟩) (fun j' hj' => ?_), hE.inl i]
      · have hn : i ∉ newSites σ.2.2 bI := by
          intro h; apply hi; unfold R.newSites at h; exact (Finset.mem_sort _).1 (List.mem_of_mem_filter h)
        by_cases h : i ∈ σ.2.2
        · rw [if_pos h, if_pos (List.mem_append_left _ h)]
        · rw [if_neg h, if_neg (by simp [h, hn])]
      · have := hsite_lt r; have := i.isLt; omega
      · apply hi; rw [himgm]; refine ⟨r, hr, Fin.ext ?_⟩; have : ((i : ℕ) : ℤ) = ((site r : ℕ) : ℤ) := by linarith
        exact_mod_cast this.symm
      · have := i.isLt; omega
  · -- the list length
    rw [c3]; simp only [tick_eq]; rw [b12, hX167, hnewL, hnew]; simp
  · -- the list cells
    rw [hZi]
    simp only [List.get_eq_getElem]
    by_cases hj1 : j' < σ.2.2.length
    · rw [hunch _ (fun r hr => ⟨fun e => ?_, fun e => ?_⟩) (fun j'' hj'' => ?_), hE.ll j' hj1,
        List.getElem_append_left hj1]
      · simp only [List.get_eq_getElem]
      · have := hsite_lt r; have := hsite_nn r; omega
      · have := hsite_lt r; have := hsite_nn r; omega
      · omega
    · have hlen : j' - σ.2.2.length < (newSites σ.2.2 bI).length := by
        simp only [List.length_append] at hj'; omega
      have := b14 (j' - σ.2.2.length) (by rw [hnewL, ← hnew]; simpa using hlen)
      rw [hX133, hX167] at this
      rw [show A133 + (j' : ℤ) = A133 + σ.2.2.length + ((j' - σ.2.2.length : ℕ) : ℤ) by omega, this,
        List.getElem_append_right (not_lt.1 hj1)]
      rw [hnewL, ← hnew, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen]
      rfl
  · -- the frame
    rw [hZi, hunch _ (fun r hr => ⟨fun e => (hWr z' (Or.inl ⟨r, hr, Or.inl (by rw [p72W]; exact e)⟩)).1 hz',
      fun e => (hWr z' (Or.inl ⟨r, hr, Or.inr (by rw [p73W]; exact e)⟩)).1 hz'⟩)
      (fun j'' hj'' e => (hWr z' (Or.inr ⟨j'', hj'', by rw [p133W, p167W]; exact e⟩)).1 hz'), hfr _ hz']
  · rw [c2]; simp only [tick_eq]; rw [b1, t2]; simp only [tick_eq]; exact hW.mem
  · rw [c4]; simp only [tick_eq]; rw [b3, t3]; simp only [tick_eq]; exact hW.output
  · rw [c5]; simp only [tick_eq]; rw [b4, t4]; simp only [tick_eq]; exact hW.durations
  · rw [c3]; simp only [tick_eq]
    rw [hzp p (by simp only [bScr, Set.mem_insert_iff, Set.mem_singleton_iff]; omega) (by omega) (by omega),
      hW.ptrs p (by omega)]
  · rw [c6 q (by omega)]; simp only [tick_eq]; rw [b2, t5 q (by omega)]; simp only [tick_eq]
    exact hW.regs q (by omega) (by omega)
  · rw [c3]; simp only [tick_eq]
    rw [hzp 186 (by simp [bScr]) (by omega) (by omega), hW.p186]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
variable {n k : ℕ}
lemma advS_fin (s : MState) :
    let t := advS.fin s
    t.intMem = s.intMem ∧ t.core.mem = s.core.mem ∧ t.core.regs = s.core.regs ∧ t.output = s.output ∧
    t.durations = s.durations ∧ (∀ p, p ≠ 166 → p ≠ 185 → p ≠ 225 → t.core.ptrs p = s.core.ptrs p) ∧
    t.core.ptrs 166 = s.core.ptrs 166 + s.core.ptrs 186 + s.core.ptrs 79 + s.core.ptrs 78 + s.core.ptrs 224 ∧
    t.core.ptrs 185 = s.core.ptrs 185 + 2 ∧ t.core.ptrs 225 = s.core.ptrs 225 + 1 := by
  intro t
  simp only [t, advS]
  simp only [LindbladStructLearn.Mach.Stmt2.fin, LindbladStructLearn.Mach.Stmt2.steps, LindbladStructLearn.Mach.B.sq,   LindbladStructLearn.Mach.B.ps, LindbladStructLearn.Mach.B.pcp, LindbladStructLearn.Mach.B.pin,   LindbladStructLearn.Mach.B.pde, LindbladStructLearn.Mach.B.pad, LindbladStructLearn.Mach.B.psb,   LindbladStructLearn.Mach.B.ild, LindbladStructLearn.Mach.B.ist, LindbladStructLearn.Mach.B.rld,   LindbladStructLearn.Mach.B.rst, LindbladStructLearn.Mach.B.rcn, LindbladStructLearn.Mach.B.rad,   LindbladStructLearn.Mach.B.rsu, LindbladStructLearn.Mach.B.rmu, LindbladStructLearn.Mach.B.rdi,   LindbladStructLearn.Mach.B.skp, LindbladStructLearn.Mach.B.p2r,   LindbladStructLearn.Mach.ains_pset, LindbladStructLearn.Mach.ains_pcopy, LindbladStructLearn.Mach.ains_pinc,   LindbladStructLearn.Mach.ains_pdec, LindbladStructLearn.Mach.ains_padd, LindbladStructLearn.Mach.ains_psub,   LindbladStructLearn.Mach.ains_iload, LindbladStructLearn.Mach.ains_istore, LindbladStructLearn.Mach.ains_load,   LindbladStructLearn.Mach.ains_store, LindbladStructLearn.Mach.ains_const, LindbladStructLearn.Mach.ains_add,   LindbladStructLearn.Mach.ains_sub, LindbladStructLearn.Mach.ains_mul, LindbladStructLearn.Mach.ains_div,   LindbladStructLearn.Mach.ains_p2r, LindbladStructLearn.Mach.tick_eq, Function.update_apply, ↓reduceIte,   Nat.reduceEqDiff]
  refine ⟨by trivial, by trivial, by trivial, by trivial, by trivial, fun p h1 h2 h3 => ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply, h1, h2, h3]
  all_goals (try simp [Function.update_apply]) <;> ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
variable {n k : ℕ}
lemma zeroS_fin (s : MState) :
    let t := zeroS.fin s
    t.intMem = s.intMem ∧ t.core.mem = s.core.mem ∧ t.core.ptrs = s.core.ptrs ∧ t.output = s.output ∧
    t.durations = s.durations ∧ (∀ q, q ≠ 83 → q ≠ 84 → t.core.regs q = s.core.regs q) ∧
    t.core.regs 83 = 0 ∧ t.core.regs 84 = 0 := by
  intro t
  simp only [t, zeroS]
  simp only [LindbladStructLearn.Mach.Stmt2.fin, LindbladStructLearn.Mach.Stmt2.steps, LindbladStructLearn.Mach.B.sq,   LindbladStructLearn.Mach.B.ps, LindbladStructLearn.Mach.B.pcp, LindbladStructLearn.Mach.B.pin,   LindbladStructLearn.Mach.B.pde, LindbladStructLearn.Mach.B.pad, LindbladStructLearn.Mach.B.psb,   LindbladStructLearn.Mach.B.ild, LindbladStructLearn.Mach.B.ist, LindbladStructLearn.Mach.B.rld,   LindbladStructLearn.Mach.B.rst, LindbladStructLearn.Mach.B.rcn, LindbladStructLearn.Mach.B.rad,   LindbladStructLearn.Mach.B.rsu, LindbladStructLearn.Mach.B.rmu, LindbladStructLearn.Mach.B.rdi,   LindbladStructLearn.Mach.B.skp, LindbladStructLearn.Mach.B.p2r,   LindbladStructLearn.Mach.ains_pset, LindbladStructLearn.Mach.ains_pcopy, LindbladStructLearn.Mach.ains_pinc,   LindbladStructLearn.Mach.ains_pdec, LindbladStructLearn.Mach.ains_padd, LindbladStructLearn.Mach.ains_psub,   LindbladStructLearn.Mach.ains_iload, LindbladStructLearn.Mach.ains_istore, LindbladStructLearn.Mach.ains_load,   LindbladStructLearn.Mach.ains_store, LindbladStructLearn.Mach.ains_const, LindbladStructLearn.Mach.ains_add,   LindbladStructLearn.Mach.ains_sub, LindbladStructLearn.Mach.ains_mul, LindbladStructLearn.Mach.ains_div,   LindbladStructLearn.Mach.ains_p2r, LindbladStructLearn.Mach.tick_eq, Function.update_apply, ↓reduceIte,   Nat.reduceEqDiff]
  refine ⟨by trivial, by trivial, by trivial, by trivial, by trivial, fun q h1 h2 => ?_, ?_, ?_⟩
  · simp [Function.update_apply, h1, h2]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
variable {n k : ℕ}
lemma Enc_congr {A72 A133 : ℤ} {σ : ℂ × Pauli n × List (Fin n)} {y y' : MState} (h : Enc A72 A133 σ y)
    (hr : y'.core.regs 83 = y.core.regs 83 ∧ y'.core.regs 84 = y.core.regs 84) (hi : y'.intMem = y.intMem)
    (hp : y'.core.ptrs 167 = y.core.ptrs 167) : Enc A72 A133 σ y' :=
  ⟨by rw [hr.1, hr.2]; exact h.c, fun i => by rw [hi]; exact h.qa i, fun i => by rw [hi]; exact h.inl i,
    by rw [hp]; exact h.len, fun j hj => by rw [hi]; exact h.ll j hj⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
variable {n k : ℕ}
set_option maxHeartbeats 8000000 in
lemma stepE_enc (D : U.Tables n k) (x : Idx n k → ℂ) (M0 : ℤ → ℤ) (cap : ℕ)
    (NC LB BPJ CB A72 A133 : ℤ) (BG BG' : ℕ) (s : ℕ) (σ : ℂ × Pauli n × List (Fin n)) (y : MState)
    (bits : ℤ → ℤ) (w bp : ℤ) (b : ℕ)
    (hS : SCtx n k NC LB BPJ CB A72 A133 BG BG' y) (hE : Enc A72 A133 σ y)
    (hfr : ∀ z, ROr A72 A133 n cap z → y.intMem z = M0 z)
    (hT : TabsAt D x M0 y.core.mem NC LB BPJ CB (ROr A72 A133 n cap))
    (hblk : StepAt M0 bits BG BG' w bp b) (hbRO : ∀ i : ℕ, i < b + BG + BG' + 8 → ROr A72 A133 n cap (w + i))
    (h166 : y.core.ptrs 166 = w) (h185 : M0 (y.core.ptrs 185) = b) (h185R : ROr A72 A133 n cap (y.core.ptrs 185))
    (hL : σ.2.2 ≠ []) (hOK : U.TabOK D) (hBG : D.BG = BG) (hBG' : D.BG' = BG')
    (hbs : D.bs s = b) (hcap : σ.2.2.length + k ≤ cap) (hA72 : 36 ≤ A72) (hA : A72 + 2 * n ≤ A133) :
    Runs stepE y (StepOut y M0 (ROr A72 A133 n cap) A72 A133 (U.stepR x D s σ (omDec bits bp b BG BG'))
      (w + b + BG + BG' + 8)) (stepCostB k b) := by
  have hl : 0 < σ.2.2.length := List.length_pos_of_ne_nil hL
  have hrnlt := pref_lt bits bp b
  have hrn0 := pref_nonneg bits bp b
  have hr : y.intMem (y.core.ptrs 166 + b) = ((pref bits bp b).toNat : ℕ) := by
    have hro := hbRO b (by omega)
    rw [h166, hfr _ hro, hblk.1 b le_rfl]; exact pref_eq_toNat _ _ _
  have hp : y.intMem (y.core.ptrs 166 + b + 1) = ((2 ^ b : ℕ) : ℤ) := by
    have hro := hbRO (b + 1) (by omega); push_cast at hro
    rw [h166, ← add_assoc] at *; rw [hfr _ hro, hblk.2.1]; push_cast; ring
  have hrun := stepE_run y b (pref bits bp b).toNat (2 ^ b) σ.2.2.length hl (by positivity)
    (by rw [hfr _ h185R, h185]) hr hp (by rw [hE.len]) hS.p43 hS.p201 hS.p205 hS.tab.p10
    (fun W Z => StepPost y M0 (ROr A72 A133 n cap) A72 A133 (U.stepR x D s σ (omDec bits bp b BG BG')) Z ∧
      Z.core.ptrs 186 = b) (19 + (k * 132 + 1) + 60)
    (fun W hW hflag => term_branch D x M0 cap NC LB BPJ CB A72 A133 BG BG' s σ y W bits w bp b hS hE hfr hT hblk
      hbRO h166 hL hOK hBG hBG' hbs hcap hA72 hA hW hflag)
  refine hrun.mono (fun t ht => ?_) ?_
  · obtain ⟨W, hW, hc⟩ := ht
    obtain ⟨-, hfl, -⟩ := step_decode D x M0 (ROr A72 A133 n cap) NC LB BPJ CB A72 A133 BG BG' σ y W bits w bp b
      hS hE hfr hT hblk hbRO h166 hL hOK hBG hBG' hW
    rcases hc with ⟨hz, rfl⟩ | ⟨hnz, Z, ⟨hP, h186⟩, rfl⟩
    · rw [stepR_none x D s σ _ hl (hfl.1 hz)]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := advS_fin (zeroS.fin (tick W))
      obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ := zeroS_fin (tick W)
      have ti : (advS.fin (zeroS.fin (tick W))).intMem = y.intMem := by rw [a1, z1]; exact hW.intMem
      have tp : ∀ p, p ≠ 166 → p ≠ 185 → p ≠ 225 → (advS.fin (zeroS.fin (tick W))).core.ptrs p = W.core.ptrs p :=
        fun p h1 h2 h3 => by rw [a6 p h1 h2 h3, z3]; rfl
      have tq : ∀ p, (zeroS.fin (tick W)).core.ptrs p = W.core.ptrs p := fun p => by rw [z3]; rfl
      refine ⟨⟨?_, fun i => ?_, fun i => ?_, ?_, fun j hj => ?_⟩, fun z hz => by rw [ti]; exact hfr z hz,
        by rw [a2, z2]; exact hW.mem, by rw [a4, z4]; exact hW.output, by rw [a5, z5]; exact hW.durations,
        fun p hp => by rw [tp p (by omega) (by omega) (by omega), hW.ptrs p (by omega)], ?_, ?_, ?_,
        fun q hq => by rw [a3, z6 q (by omega) (by omega)]; exact hW.regs q (by omega) (by omega)⟩
      · rw [a3, z7, z8]; simp
      · rw [ti]; exact hE.qa i
      · rw [ti]; exact hE.inl i
      · rw [tp 167 (by omega) (by omega) (by omega), hW.ptrs 167 (by omega)]; exact hE.len
      · rw [ti]; exact hE.ll j hj
      · rw [a7, tq, tq, tq, tq, tq, hW.ptrs 166 (by omega), h166, hW.p186, hW.ptrs 79 (by omega), hS.p79,
          hW.ptrs 78 (by omega), hS.p78, hW.ptrs 224 (by omega), hS.p224]
      · rw [a8, tq, hW.ptrs 185 (by omega)]
      · rw [a9, tq, hW.ptrs 225 (by omega)]
    · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hP
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := advS_fin (tick Z)
      have tz : ∀ p, (tick Z).core.ptrs p = Z.core.ptrs p := fun p => rfl
      refine ⟨Enc_congr e1 (by rw [a3]; exact ⟨rfl, rfl⟩) a1 (by rw [a6 167 (by omega) (by omega) (by omega)]; rfl),
        fun z hz => by rw [a1]; exact e2 z hz, by rw [a2]; exact e3, by rw [a4]; exact e4, by rw [a5]; exact e5,
        fun p hp => by rw [a6 p (by omega) (by omega) (by omega), tz, e6 p (by omega)], ?_, ?_, ?_,
        fun q hq => by rw [a3]; exact e7 q hq⟩
      · rw [a7, tz, tz, tz, tz, tz, e6 166 (by omega), h166, h186, e6 79 (by omega), hS.p79, e6 78 (by omega),
          hS.p78, e6 224 (by omega), hS.p224]
      · rw [a8, tz, e6 185 (by omega)]
      · rw [a9, tz, e6 225 (by omega)]
  · have h1 : (pref bits bp b).toNat < 2 ^ b := by
      have : ((pref bits bp b).toNat : ℤ) < 2 ^ b := by rw [← pref_eq_toNat]; exact hrnlt
      exact_mod_cast this
    have h2 := Nat.div_le_self (pref bits bp b).toNat σ.2.2.length
    have h3 := Nat.div_le_self (2 ^ b) σ.2.2.length
    unfold stepCostE stepCostB; omega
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
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (D : U.Tables n k) (x : Idx n k → ℂ) (M0 : ℤ → ℤ) (cap : ℕ)
    (NC LB BPJ CB A72 A133 : ℤ) (BG BG' : ℕ) (s : ℕ) (σ : ℂ × Pauli n × List (Fin n)) (y : MState)
    (bits : ℤ → ℤ) (w bp : ℤ) (b : ℕ)
    (hS : SCtx n k NC LB BPJ CB A72 A133 BG BG' y) (hE : Enc A72 A133 σ y)
    (hfr : ∀ z, ROr A72 A133 n cap z → y.intMem z = M0 z)
    (hT : TabsAt D x M0 y.core.mem NC LB BPJ CB (ROr A72 A133 n cap))
    (hblk : StepAt M0 bits BG BG' w bp b) (hbRO : ∀ i : ℕ, i < b + BG + BG' + 8 → ROr A72 A133 n cap (w + i))
    (h166 : y.core.ptrs 166 = w) (h185 : M0 (y.core.ptrs 185) = b) (h185R : ROr A72 A133 n cap (y.core.ptrs 185))
    (hL : σ.2.2 ≠ []) (hOK : U.TabOK D) (hBG : D.BG = BG) (hBG' : D.BG' = BG')
    (hbs : D.bs s = b) (hcap : σ.2.2.length + k ≤ cap) (hA72 : 36 ≤ A72) (hA : A72 + 2 * n ≤ A133),
    Runs stepE y (StepOut y M0 (ROr A72 A133 n cap) A72 A133 (U.stepR x D s σ (omDec bits bp b BG BG'))
      (w + b + BG + BG' + 8)) (stepCostB k b) :=
  @LindbladStructLearn.Mach.B.stepE_enc
end LindbladStructLearn.Mach.B
