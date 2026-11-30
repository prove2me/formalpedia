-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.blockTail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:15:06.790699+00:00
-- url     : https://prove2.me/submissions/9b3d66d2-09eb-4739-89bd-29578252f54f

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
import Theorems.hex_2c.hex_70.Thm_LindbladStructLearn_Mach_B_chk_loop
import Theorems.hex_61.hex_eb.Thm_LindbladStructLearn_Mach_B_clr_loop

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
lemma Runs.output {st : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ} (h : Runs st s Q c) :
    Runs st s (fun s' => Q s' ∧ s'.output = s.output ∧ s'.durations = s.durations ∧
      s.work ≤ s'.work ∧ s'.work ≤ s.work + c) c := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', m, he, hm, hq, he.output, he.durations, by rw [he.work]; omega, by rw [he.work]; omega⟩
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
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.last {i : Instr} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ} (h : Q (ains i s))
    (hc : 1 ≤ c) : Runs (.ins i) s Q c := (Runs.ins hp h).mono (fun _ h => h) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.AAux LindbladStructLearn.FourierAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL)
variable {n k : ℕ}
/-- the machine's `Q = R` test along the site list -/
lemma chk_iff (P : Pauli n × Pauli n) (ρ Q : Pauli n) (L0 M : List (Fin n))
    (hL0 : L0.toFinset = pairSupport P) (hnd : (L0 ++ M).Nodup) (hsupp : support Q ⊆ (L0 ++ M).toFinset) :
    (∀ p (h : p < (L0 ++ M).length), Q ((L0 ++ M).get ⟨p, h⟩) =
      (if L0.length ≤ p then 0 else ρ ((L0 ++ M).get ⟨p, h⟩))) ↔ Q = restrict (pairSupport P) ρ := by
  have key : ∀ p (h : p < (L0 ++ M).length), ((L0 ++ M).get ⟨p, h⟩ ∈ pairSupport P ↔ p < L0.length) := by
    intro p h
    rw [← hL0, List.mem_toFinset]
    constructor
    · intro hm
      obtain ⟨q, hq, e⟩ := List.getElem_of_mem hm
      have : (L0 ++ M)[q]'(by simp; omega) = (L0 ++ M)[p] := by
        rw [List.getElem_append_left hq]; exact e
      have := (List.Nodup.getElem_inj_iff hnd).1 this
      omega
    · intro hp
      simp only [List.get_eq_getElem]
      rw [List.getElem_append_left hp]; exact List.getElem_mem _
  constructor
  · intro H
    funext i
    simp only [restrict]
    by_cases hi : i ∈ (L0 ++ M)
    · obtain ⟨p, hp, e⟩ := List.getElem_of_mem hi
      have := H p hp
      simp only [List.get_eq_getElem] at this key
      rw [e] at this
      rw [this]
      have hk := key p hp
      rw [e] at hk
      by_cases hs : i ∈ pairSupport P
      · rw [if_pos hs, if_neg (by have := hk.1 hs; omega)]
      · rw [if_neg hs, if_pos (by by_contra hc; exact hs (hk.2 (by omega)))]
    · have hQ : Q i = 0 := by
        by_contra hc
        exact hi (List.mem_toFinset.1 (hsupp (by simp [support, hc])))
      have hs : i ∉ pairSupport P := by
        rw [← hL0, List.mem_toFinset]; intro h; exact hi (List.mem_append_left _ h)
      rw [hQ, if_neg hs]
  · intro H p hp
    rw [H]
    simp only [restrict]
    have hk := key p hp
    by_cases hs : (L0 ++ M).get ⟨p, hp⟩ ∈ pairSupport P
    · rw [if_pos hs, if_neg (by have := hk.1 hs; omega)]
    · rw [if_neg hs, if_pos (by by_contra hc; exact hs (hk.2 (by omega)))]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
open LindbladStructLearn.Mach.A1 (phexp)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
variable {n k : ℕ}
lemma chk_iff' (P : Pauli n × Pauli n) (ρ Q : Pauli n) (L0 M L : List (Fin n)) (hLe : L = L0 ++ M)
    (hL0 : L0.toFinset = pairSupport P) (hnd : L.Nodup) (hsupp : support Q ⊆ L.toFinset) :
    (∀ p (h : p < L.length), Q (L.get ⟨p, h⟩) =
      (if L0.length ≤ p then 0 else ρ (L.get ⟨p, h⟩))) ↔ Q = restrict (pairSupport P) ρ := by
  subst hLe; exact chk_iff P ρ Q L0 M hL0 hnd hsupp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
open LindbladStructLearn.Mach.A1 (phexp)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
variable {n k : ℕ}
set_option maxHeartbeats 16000000 in
lemma blockTail (A72 A133 : ℤ) (P : Pauli n × Pauli n) (ρ : Pauli n) (σ : ℂ × Pauli n × List (Fin n))
    (M : List (Fin n)) (y2 : MState) (blk : ℤ)
    (hE : Enc A72 A133 σ y2) (hL : σ.2.2 = sitesL P ++ M) (hnd : σ.2.2.Nodup) (hsupp : support σ.2.1 ⊆ σ.2.2.toFinset)
    (h72 : y2.core.ptrs 72 = A72) (h73 : y2.core.ptrs 73 = A72 + n) (h133 : y2.core.ptrs 133 = A133)
    (h10 : y2.core.ptrs 10 = 0) (hA : A72 + 2 * n ≤ A133)
    (h169 : y2.core.ptrs 169 = (pairSupport P).card) (h165 : y2.core.ptrs 165 = blk + 1)
    (hρ : ∀ j : Fin n, y2.intMem (blk + 1 + (j : ℕ)) = ((ρ j : ℕ) : ℤ)) :
    Runs blkTail y2 (TailOut n y2 A72 (σ.2.1 = restrict (pairSupport P) ρ))
      (2 + (σ.2.2.length * (16 + 2) + 1) + 7 + (σ.2.2.length * (7 + 2) + 1) + 1) := by
  simp only [blkTail, sq]
  set L := σ.2.2 with hLd
  set len := L.length with hlen
  have hLn : ∀ p (h : p < len), y2.intMem (A133 + p) = ((L.get ⟨p, h⟩ : ℕ) : ℤ) := hE.ll
  refine Runs.ins_pred (i := .core (.pset 230 1)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 226 0)) trivial ?_ (by omega)
  obtain ⟨z2, hz2⟩ : ∃ x, x = ains (.core (.pset 226 0)) (ains (.core (.pset 230 1)) y2) := ⟨_, rfl⟩
  rw [← hz2]
  have z2i : z2.intMem = y2.intMem := by rw [hz2]; simp
  have z2p : ∀ p, p ≠ 226 → p ≠ 230 → z2.core.ptrs p = y2.core.ptrs p := fun p h1 h2 => by
    rw [hz2]; simp [Function.update_apply, h1, h2]
  have hchk := chk_loop z2 len (by rw [z2p 167 (by omega) (by omega), hE.len]) (by rw [hz2]; simp)
    (by rw [hz2]; simp [Function.update_apply])
  refine Runs.seq_pred hchk (fun z3 hz3 => ?_) (by omega)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hz3
  -- the flag
  have hQ : ∀ p (h : p < len), chkQ' z2 p = ((σ.2.1 (L.get ⟨p, h⟩) : ℕ) : ℤ) := fun p h => by
    simp only [chkQ']; rw [z2i, z2p 72 (by omega) (by omega), z2p 133 (by omega) (by omega), h72, h133, hLn p h]
    exact hE.qa _
  have hR : ∀ p (h : p < len), chkR' z2 p =
      if (sitesL P).length ≤ p then 0 else ((ρ (L.get ⟨p, h⟩) : ℕ) : ℤ) := fun p h => by
    simp only [chkR']
    rw [z2p 169 (by omega) (by omega), h169, z2i, z2p 165 (by omega) (by omega), z2p 133 (by omega) (by omega), h133,
      hLn p h, h165, hρ, show (sitesL P).length = (pairSupport P).card from Finset.length_sort _]
    simp only [Nat.cast_le]
  have hiff : (∀ p < len, chkQ' z2 p = chkR' z2 p) ↔ σ.2.1 = restrict (pairSupport P) ρ := by
    rw [← chk_iff' P ρ σ.2.1 (sitesL P) M L hL (Finset.sort_toFinset _ _) hnd hsupp]
    constructor
    · intro H p h
      have := H p h; rw [hQ p h, hR p h] at this
      split_ifs at this ⊢ with c
      · first | exact_mod_cast this | exact Fin.ext (by exact_mod_cast this)
      · first | exact_mod_cast this | exact Fin.ext (by exact_mod_cast this)
    · intro H p h
      rw [hQ p h, hR p h, H p h]
      split_ifs <;> simp
  refine Runs.ins_pred (i := .pointerReal 34 230) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.mul 35 82 34)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.mul 36 35 83)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.add 80 80 36)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.mul 36 35 84)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.add 81 81 36)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 226 0)) trivial ?_ (by omega)
  obtain ⟨z10, hz10⟩ : ∃ x, x = ains (.core (.pset 226 0)) (ains (.core (.add 81 81 36)) (ains (.core (.mul 36 35 84))
      (ains (.core (.add 80 80 36)) (ains (.core (.mul 36 35 83)) (ains (.core (.mul 35 82 34))
      (ains (.pointerReal 34 230) z3)))))) := ⟨_, rfl⟩
  rw [← hz10]
  have z10i : z10.intMem = y2.intMem := by rw [hz10]; simp [c1, z2i]
  have z10p : ∀ p, p ≠ 226 → z10.core.ptrs p = z3.core.ptrs p := fun p h => by rw [hz10]; simp [Function.update_apply, h]
  have z3p : ∀ p, p ∉ chkScr → z3.core.ptrs p = y2.core.ptrs p := fun p h => by
    rw [c6 p h, z2p p (by intro e; apply h; simp [chkScr, e]) (by intro e; apply h; simp [chkScr, e])]
  have z10p' : ∀ p, p ≠ 174 → p < 226 ∨ 230 < p → z10.core.ptrs p = y2.core.ptrs p := fun p h1 h2 => by
    rw [z10p p (by omega), z3p p (by simp only [chkScr, Set.mem_insert_iff, Set.mem_singleton_iff]; omega)]
  have hclr := clr_loop z10 len (by rw [z10p' 167 (by omega) (by omega), hE.len]) (by rw [hz10]; simp)
    (by rw [z10p' 10 (by omega) (by omega), h10]) (fun p hp p' hp' => by
      rw [z10i, z10p' 133 (by omega) (by omega), z10p' 72 (by omega) (by omega), z10p' 73 (by omega) (by omega),
        h133, h72, h73, hLn p hp]
      have := (L.get ⟨p, hp⟩).isLt
      constructor <;> omega)
  refine Runs.seq_pred hclr (fun z11 hz11 => ?_) (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hz11
  refine Runs.last (i := .core (.pcopy 163 166)) trivial ?_ (by omega)
  have z3r : z3.core.regs = y2.core.regs := by rw [c3, hz2]; simp
  have t11r : ∀ q, z11.core.regs q = z10.core.regs q := fun q => by rw [d3]
  have hflag : z3.core.ptrs 230 = if σ.2.1 = restrict (pairSupport P) ρ then 1 else 0 := by
    rw [c7]; by_cases hf : σ.2.1 = restrict (pairSupport P) ρ
    · rw [if_pos (hiff.2 hf), if_pos hf]
    · rw [if_neg (fun h => hf (hiff.1 h)), if_neg hf]
  have hQ0 : ∀ i : Fin n, i ∉ L → σ.2.1 i = 0 := fun i hi => by
    by_contra hc; exact hi (List.mem_toFinset.1 (hsupp (by simp [support, hc])))
  refine ⟨?_, fun i => ⟨?_, ?_⟩, fun z hz => ?_, ?_, ?_, ?_, fun p h1 h2 h3 => ?_, ?_, fun q h1 h2 h3 h4 h5 => ?_⟩
  · simp only [ains_pcopy]
    rw [t11r, t11r, hz10]
    simp only [ains_pset, ains_add, ains_mul, ains_p2r, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
    rw [z3r, hflag]
    split_ifs <;> push_cast <;> ring
  · simp only [ains_pcopy]
    rw [d1]
    split_ifs with hex
    · rfl
    · rw [z10i, hE.qa i, hQ0 i (fun hi => hex ?_)]
      · simp
      · obtain ⟨⟨p, hp⟩, e⟩ := List.mem_iff_get.1 hi
        refine ⟨p, hp, Or.inl ?_⟩
        rw [z10p' 72 (by omega) (by omega), z10i, z10p' 133 (by omega) (by omega), h72, h133, hLn p hp]
        rw [e]
  · simp only [ains_pcopy]
    rw [d1]
    split_ifs with hex
    · rfl
    · rw [z10i, hE.inl i, if_neg (fun hi => hex ?_)]
      obtain ⟨⟨p, hp⟩, e⟩ := List.mem_iff_get.1 hi
      refine ⟨p, hp, Or.inr ?_⟩
      rw [z10p' 73 (by omega) (by omega), z10i, z10p' 133 (by omega) (by omega), h73, h133, hLn p hp]
      rw [e]
  · simp only [ains_pcopy]
    rw [d1, if_neg, z10i]
    rintro ⟨p, hp, e | e⟩
    · rw [z10p' 72 (by omega) (by omega), z10i, z10p' 133 (by omega) (by omega), h72, h133, hLn p hp] at e
      have := (L.get ⟨p, hp⟩).isLt; omega
    · rw [z10p' 73 (by omega) (by omega), z10i, z10p' 133 (by omega) (by omega), h73, h133, hLn p hp] at e
      have := (L.get ⟨p, hp⟩).isLt; omega
  · simp only [ains_pcopy]; rw [d2, hz10]; simp [c2, hz2]
  · simp only [ains_pcopy]; rw [d4, hz10]; simp [c4, hz2]
  · simp only [ains_pcopy]; rw [d5, hz10]; simp [c5, hz2]
  · simp only [ains_pcopy, Function.update_apply, h1, if_false]
    rw [d6 p h2 (by omega) (by omega), z10p' p h2 h3]
  · simp only [ains_pcopy, Function.update_apply, ↓reduceIte]
    rw [d6 166 (by omega) (by omega) (by omega), z10p' 166 (by omega) (by omega)]
  · simp only [ains_pcopy]
    rw [t11r, hz10]
    simp only [ains_pset, ains_add, ains_mul, ains_p2r, Function.update_apply, h1, h2, h3, h4, h5, if_false]
    rw [z3r]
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
    ∀ {n : ℕ} (A72 A133 : ℤ) (P : Pauli n × Pauli n) (ρ : Pauli n) (σ : ℂ × Pauli n × List (Fin n))
    (M : List (Fin n)) (y2 : MState) (blk : ℤ)
    (hE : Enc A72 A133 σ y2) (hL : σ.2.2 = sitesL P ++ M) (hnd : σ.2.2.Nodup) (hsupp : support σ.2.1 ⊆ σ.2.2.toFinset)
    (h72 : y2.core.ptrs 72 = A72) (h73 : y2.core.ptrs 73 = A72 + n) (h133 : y2.core.ptrs 133 = A133)
    (h10 : y2.core.ptrs 10 = 0) (hA : A72 + 2 * n ≤ A133)
    (h169 : y2.core.ptrs 169 = (pairSupport P).card) (h165 : y2.core.ptrs 165 = blk + 1)
    (hρ : ∀ j : Fin n, y2.intMem (blk + 1 + (j : ℕ)) = ((ρ j : ℕ) : ℤ)),
    Runs blkTail y2 (TailOut n y2 A72 (σ.2.1 = restrict (pairSupport P) ρ))
      (2 + (σ.2.2.length * (16 + 2) + 1) + 7 + (σ.2.2.length * (7 + 2) + 1) + 1) :=
  @LindbladStructLearn.Mach.B.blockTail
end LindbladStructLearn.Mach.B
