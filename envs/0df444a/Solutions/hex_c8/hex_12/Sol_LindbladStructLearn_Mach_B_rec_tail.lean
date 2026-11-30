-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.rec_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:29:12.469917+00:00
-- url     : https://prove2.me/submissions/7c7e1746-4a6a-4ee5-9c5e-436b696ab682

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
import Theorems.hex_96.hex_62.Thm_LindbladStructLearn_Mach_A1_tail
import Theorems.hex_b9.hex_59.Thm_LindbladStructLearn_Mach_B_Yblk_mean
import Theorems.hex_45.hex_0d.Thm_LindbladStructLearn_Mach_B_Yblk_bound
import Theorems.hex_be.hex_b1.Thm_LindbladStructLearn_Mach_Seg_seg_tail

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
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma cumL_succ (l : ℕ) : cumL ml (l + 1) = cumL ml l + ml (l + 1) := by
  unfold cumL; rw [Finset.sum_range_succ]
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma cumL_ge (hml : ∀ l, 1 ≤ ml l) (l : ℕ) : l ≤ cumL ml l := by
  induction l with
  | zero => simp [cumL]
  | succ l ih => rw [cumL_succ]; have := hml (l + 1); omega
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma cumL_mono {a b : ℕ} (h : a ≤ b) : cumL ml a ≤ cumL ml b :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma lv_spec (hml : ∀ l, 1 ≤ ml l) (g : ℕ) : cumL ml (lv ml g) ≤ g ∧ g < cumL ml (lv ml g + 1) := by
  classical
  constructor
  · exact Nat.findGreatest_spec (P := fun l => cumL ml l ≤ g) (Nat.zero_le g) (by simp [cumL])
  · by_contra hc
    push_neg at hc
    have hle : lv ml g ≤ g := Nat.findGreatest_le g
    by_cases h1 : lv ml g + 1 ≤ g
    · exact Nat.findGreatest_is_greatest (P := fun l => cumL ml l ≤ g) (Nat.lt_succ_self _) h1 hc
    · have := cumL_ge ml hml (lv ml g + 1); omega
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma lv_eq (hml : ∀ l, 1 ≤ ml l) (l i : ℕ) (hi : i < ml (l + 1)) : lv ml (cumL ml l + i) = l := by
  obtain ⟨h1, h2⟩ := lv_spec ml hml (cumL ml l + i)
  rw [cumL_succ] at h2
  rcases lt_trichotomy (lv ml (cumL ml l + i)) l with h | h | h
  · have := cumL_mono ml (show lv ml (cumL ml l + i) + 1 ≤ l by omega)
    rw [cumL_succ] at this; omega
  · exact h
  · have := cumL_mono ml (show l + 1 ≤ lv ml (cumL ml l + i) by omega)
    rw [cumL_succ] at this; omega
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma ix_eq (hml : ∀ l, 1 ≤ ml l) (l i : ℕ) (hi : i < ml (l + 1)) : ix ml (cumL ml l + i) = i := by
  unfold ix; rw [lv_eq ml hml l i hi]; omega
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
/-- partial sums over the flattened blocks -/
lemma flat_partial {M : Type*} [AddCommMonoid M] (hml : ∀ l, 1 ≤ ml l) (F : ℕ → ℕ → M) :
    ∀ l, ∀ i ≤ ml (l + 1), ∑ g ∈ Finset.range (cumL ml l + i), F (lv ml g) (ix ml g) =
      ∑ l' ∈ Finset.range l, ∑ i' ∈ Finset.range (ml (l' + 1)), F l' i' + ∑ i' ∈ Finset.range i, F l i' := by
  intro l
  induction l with
  | zero =>
    intro i hi
    induction i with
    | zero => simp [cumL]
    | succ i ih =>
      rw [show cumL ml 0 + (i + 1) = (cumL ml 0 + i) + 1 by ring, Finset.sum_range_succ, ih (by omega),
        Finset.sum_range_succ (fun i' => F 0 i'), lv_eq ml hml 0 i (by omega), ix_eq ml hml 0 i (by omega)]
      simp [add_assoc]
  | succ l ihl =>
    intro i hi
    induction i with
    | zero =>
      rw [add_zero, cumL_succ, ihl (ml (l + 1)) le_rfl, Finset.sum_range_succ (fun l' =>
        ∑ i' ∈ Finset.range (ml (l' + 1)), F l' i')]
      simp
    | succ i ih =>
      rw [show cumL ml (l + 1) + (i + 1) = (cumL ml (l + 1) + i) + 1 by ring, Finset.sum_range_succ, ih (by omega),
        Finset.sum_range_succ (fun i' => F (l + 1) i'), lv_eq ml hml (l + 1) i (by omega),
        ix_eq ml hml (l + 1) i (by omega), add_assoc]
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma flat_sum {M : Type*} [AddCommMonoid M] (hml : ∀ l, 1 ≤ ml l) (F : ℕ → ℕ → M) (L : ℕ) :
    ∑ g ∈ Finset.range (cumL ml L), F (lv ml g) (ix ml g) =
      ∑ l ∈ Finset.range L, ∑ i ∈ Finset.range (ml (l + 1)), F l i := by
  cases L with
  | zero => simp [cumL]
  | succ L =>
    rw [cumL_succ, flat_partial ml hml F L (ml (L + 1)) le_rfl, Finset.sum_range_succ (fun l =>
      ∑ i ∈ Finset.range (ml (l + 1)), F l i)]
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Seg
open scoped BigOperators
lemma sum_half_pow (b : ℕ) : ∑ _c : Fin b → Fin 2, ((1 : ℝ) / 2) ^ b = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  simp
end LindbladStructLearn.Mach.Seg
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Mach.Seg
variable {n k : ℕ}
lemma mlev_pos' (m : ℝ) (hm : 0 < m) (l : ℕ) : 0 < mlev m l := by
  unfold mlev
  have : 0 < m * (3 / 4) ^ l := by positivity
  exact Nat.pos_of_ne_zero (by intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Mach.Seg
variable {n k : ℕ}
/-- two-sided version of `seg_tail` -/
theorem seg_tail2 {T : ℕ} (L : Fin T → ℕ) (Y : ∀ g, (Fin (L g) → Fin 2) → ℝ) (μ β : Fin T → ℝ)
    (hμ : ∀ g, ∑ c, ((1 : ℝ) / 2) ^ L g * Y g c = μ g) (hb : ∀ g c, |Y g c - μ g| ≤ β g)
    (l : ℝ) (hl : 0 ≤ l) (hlb : ∀ g, l * β g ≤ 1) (ε : ℝ) :
    ∑ b : Fin (∑ g, L g) → Fin 2, ((1 : ℝ) / 2) ^ (∑ g, L g) *
      (if ε < |∑ g, (Y g (segs L b g) - μ g)| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(l * ε) + l ^ 2 * ∑ g, β g ^ 2) := by
  have h1 := seg_tail L Y μ β hμ hb l hl hlb ε
  have hμ' : ∀ g, ∑ c, ((1 : ℝ) / 2) ^ L g * (fun g c => -Y g c) g c = (fun g => -μ g) g := by
    intro g; simp only [mul_neg, Finset.sum_neg_distrib, hμ]
  have hb' : ∀ g c, |(fun g c => -Y g c) g c - (fun g => -μ g) g| ≤ β g := by
    intro g c; simp only; rw [show -Y g c - -μ g = -(Y g c - μ g) by ring, abs_neg]; exact hb g c
  have h2 := seg_tail L (fun g c => -Y g c) (fun g => -μ g) β hμ' hb' l hl hlb ε
  have hpt : ∀ b : Fin (∑ g, L g) → Fin 2, ((1 : ℝ) / 2) ^ (∑ g, L g) *
      (if ε < |∑ g, (Y g (segs L b g) - μ g)| then (1 : ℝ) else 0) ≤
      ((1 : ℝ) / 2) ^ (∑ g, L g) * (if ε < ∑ g, (Y g (segs L b g) - μ g) then (1 : ℝ) else 0) +
      ((1 : ℝ) / 2) ^ (∑ g, L g) * (if ε < ∑ g, (-Y g (segs L b g) - -μ g) then (1 : ℝ) else 0) := by
    intro b
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have e : ∑ g, (-Y g (segs L b g) - -μ g) = -∑ g, (Y g (segs L b g) - μ g) := by
      rw [← Finset.sum_neg_distrib]; congr 1; ext g; ring
    rw [e]
    by_cases ha : ε < |∑ g, (Y g (segs L b g) - μ g)|
    · rcases lt_abs.1 ha with h | h
      · rw [if_pos ha, if_pos h]; split_ifs <;> norm_num
      · rw [if_pos ha, if_pos h]; split_ifs <;> norm_num
    · rw [if_neg ha]; split_ifs <;> norm_num
  calc _ ≤ _ := Finset.sum_le_sum (fun b _ => hpt b)
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Mach.Seg
variable {n k : ℕ}
/-- sum of the block means = truncated series -/
lemma mean_sum (t m : ℝ) (hm : 0 < m) (Γ : ℕ) (E : ℕ → ℂ) :
    ∑ g : Fin (cumL (mlev m) Γ), (flev t m (lv (mlev m) g + 1) : ℂ) * E (lv (mlev m) g + 1) =
      ∑ ℓ ∈ Finset.Icc 1 Γ, ((t : ℂ) ^ ℓ / (ℓ.factorial : ℂ)) * E ℓ := by
  have hml : ∀ l, 1 ≤ mlev m l := fun l => by
    unfold mlev
    have : 0 < m * (3 / 4) ^ l := by positivity
    exact Nat.one_le_iff_ne_zero.2 (by intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
  rw [Fin.sum_univ_eq_sum_range (fun g => (flev t m (lv (mlev m) g + 1) : ℂ) * E (lv (mlev m) g + 1)),
    flat_sum (mlev m) hml (fun l _ => (flev t m (l + 1) : ℂ) * E (l + 1)) Γ]
  have hI : Finset.Icc 1 Γ = Finset.Ico 1 (Γ + 1) := by ext m; simp
  rw [hI, Finset.sum_Ico_eq_sum_range, show Γ + 1 - 1 = Γ by omega]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 : (1 : ℝ) ≤ (mlev m (l + 1) : ℝ) := by exact_mod_cast hml (l + 1)
  unfold flev
  rw [add_comm 1 l]
  push_cast
  have h1' : (mlev m (l + 1) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < mlev m (l + 1) := by linarith
    exact_mod_cast this.ne'
  field_simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Mach.Seg
variable {n k : ℕ}
/-- the variance proxy of a round -/
lemma beta_sum (a m : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 3 / 4) (hm : 0 < m) (Γ : ℕ) :
    ∑ g : Fin (cumL (mlev m) Γ), (2 * a ^ (lv (mlev m) g + 1) / mlev m (lv (mlev m) g + 1)) ^ 2 ≤ 12 / m := by
  have hml : ∀ l, 1 ≤ mlev m l := fun l => by
    unfold mlev
    have : 0 < m * (3 / 4) ^ l := by positivity
    exact Nat.one_le_iff_ne_zero.2 (by intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
  rw [Fin.sum_univ_eq_sum_range (fun g => (2 * a ^ (lv (mlev m) g + 1) / mlev m (lv (mlev m) g + 1)) ^ 2),
    flat_sum (mlev m) hml (fun l _ => (2 * a ^ (l + 1) / mlev m (l + 1)) ^ 2) Γ]
  have hterm : ∀ l, ∑ _i ∈ Finset.range (mlev m (l + 1)), (2 * a ^ (l + 1) / (mlev m (l + 1) : ℝ)) ^ 2 ≤
      4 / m * (3 / 4) ^ (l + 1) := by
    intro l
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hM : m * (3 / 4) ^ (l + 1) ≤ (mlev m (l + 1) : ℝ) := Nat.le_ceil _
    have hMp : 0 < m * (3 / 4) ^ (l + 1) := by positivity
    have hM1 : (0 : ℝ) < mlev m (l + 1) := lt_of_lt_of_le hMp hM
    have ha2 : (a ^ (l + 1)) ^ 2 ≤ ((3 / 4) ^ (l + 1)) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity); exact pow_le_pow_left₀ ha ha' _
    rw [div_pow, mul_pow]
    rw [show (mlev m (l + 1) : ℝ) * (2 ^ 2 * (a ^ (l + 1)) ^ 2 / (mlev m (l + 1) : ℝ) ^ 2) =
      4 * (a ^ (l + 1)) ^ 2 / (mlev m (l + 1) : ℝ) by field_simp; ring]
    rw [div_le_iff₀ hM1]
    calc 4 * (a ^ (l + 1)) ^ 2 ≤ 4 * ((3 / 4) ^ (l + 1)) ^ 2 := by linarith
      _ = 4 / m * (3 / 4) ^ (l + 1) * (m * (3 / 4) ^ (l + 1)) := by field_simp
      _ ≤ _ := by apply mul_le_mul_of_nonneg_left hM; positivity
  calc _ ≤ ∑ l ∈ Finset.range Γ, 4 / m * (3 / 4 : ℝ) ^ (l + 1) := Finset.sum_le_sum (fun l _ => hterm l)
    _ = 4 / m * (3 / 4 * ∑ l ∈ Finset.range Γ, (3 / 4 : ℝ) ^ l) := by
      rw [← Finset.mul_sum, Finset.mul_sum (Finset.range Γ) (fun l => (3 / 4 : ℝ) ^ l) (3 / 4)]
      congr 1; refine Finset.sum_congr rfl (fun l _ => ?_); ring
    _ ≤ 4 / m * (3 / 4 * 4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have := geom_sum_Ico_le_of_lt_one (m := 0) (n := Γ) (show (0 : ℝ) ≤ 3 / 4 by norm_num)
        (show (3 / 4 : ℝ) < 1 by norm_num)
      rw [Finset.range_eq_Ico]; norm_num at this ⊢; linarith
    _ = 12 / m := by ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Mach.Seg
variable {n k : ℕ}
lemma beta_le (a m : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 3 / 4) (hm : 0 < m) (ℓ : ℕ) :
    2 * a ^ ℓ / mlev m ℓ ≤ 2 / m := by
  have hM : m * (3 / 4) ^ ℓ ≤ (mlev m ℓ : ℝ) := Nat.le_ceil _
  have hMp : 0 < m * (3 / 4) ^ ℓ := by positivity
  rw [div_le_div_iff₀ (lt_of_lt_of_le hMp hM) hm]
  calc 2 * a ^ ℓ * m ≤ 2 * (3 / 4) ^ ℓ * m := by
        have := pow_le_pow_left₀ ha ha' ℓ; nlinarith
    _ = 2 * (m * (3 / 4) ^ ℓ) := by ring
    _ ≤ _ := by linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Mach.Seg
variable {n k : ℕ}
/-- tail bound for one real coordinate (`rf = re` or `im`) of one record's round estimate -/
theorem rec_tail (x : Idx n k → ℂ) (D : U.Tables n k) (hT : U.TabOK D) (BG BG' : ℕ) (hBG : D.BG = BG)
    (hBG' : D.BG' = BG') (hbs : ∀ s, D.bs s = bsv k s) (P : Pauli n × Pauli n) (hP0 : P.1 ≠ 0)
    (hP : (pairSupport P).card ≤ k) (K1 : ℝ) (hK : 0 ≤ K1)
    (hq : ∀ j u, u < D.N j → ‖x (D.e j u)‖ ≤ K1 * U.pTerm D j u) (t : ℝ) (ht : 0 < t)
    (hsmall : 8 / 3 * K1 * k * t ≤ 3 / 4) (m : ℝ) (hm : 0 < m) (Γ : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 12)
    (rf : ℂ →ₗ[ℝ] ℝ) (hrf : ∀ z, |rf z| ≤ ‖z‖) :
    ∑ b : Fin (∑ g, segL n k BG BG' (mlev m) (cumL (mlev m) Γ) g) → Fin 2,
      ((1 : ℝ) / 2) ^ (∑ g, segL n k BG BG' (mlev m) (cumL (mlev m) Γ) g) *
      (if ε < |rf ((∑ g : Fin (cumL (mlev m) Γ), Yblk x D BG BG' P (lv (mlev m) g + 1)
          (flev t m (lv (mlev m) g + 1)) (segs (segL n k BG BG' (mlev m) (cumL (mlev m) Γ)) b g)) -
          Etrunc Γ t (ext x) P)| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(ε ^ 2 * m / 48)) := by
  set ml := mlev m with hml
  set T := cumL ml Γ with hT'
  set Lg := segL n k BG BG' ml T with hLg
  set a := 8 / 3 * K1 * k * t with ha
  have ha0 : 0 ≤ a := by positivity
  have hrs : ∀ (r : ℝ) (z : ℂ), rf ((r : ℂ) * z) = r * rf z := by
    intro r z; rw [← Complex.real_smul, rf.map_smul, smul_eq_mul]
  set Y : ∀ g, (Fin (Lg g) → Fin 2) → ℝ := fun g c =>
    rf (Yblk x D BG BG' P (lv ml g + 1) (flev t m (lv ml g + 1)) c) with hY
  set μc : Fin T → ℂ := fun g => (flev t m (lv ml g + 1) : ℂ) * Eell (lv ml g + 1) (ext x) P with hμc
  set β : Fin T → ℝ := fun g => 2 * a ^ (lv ml g + 1) / ml (lv ml g + 1) with hβ
  have hmean : ∀ g : Fin T, ∑ c : Fin (Lg g) → Fin 2, ((1 : ℂ) / 2) ^ (Lg g) *
      Yblk x D BG BG' P (lv ml g + 1) (flev t m (lv ml g + 1)) c = μc g := fun g =>
    Yblk_mean x D hT BG BG' hBG hBG' hbs P hP0 hP _ _
  have hμ : ∀ g, ∑ c, ((1 : ℝ) / 2) ^ Lg g * Y g c = rf (μc g) := by
    intro g
    rw [← hmean g, map_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [show ((1 : ℂ) / 2) ^ Lg g = (((1 : ℝ) / 2) ^ Lg g : ℝ) by push_cast; ring, hrs]
  have hYb : ∀ g c, ‖Yblk x D BG BG' P (lv ml g + 1) (flev t m (lv ml g + 1)) c‖ ≤ a ^ (lv ml g + 1) / ml (lv ml g + 1) :=
    fun g c => Yblk_bound x D hT BG BG' K1 hK hq t ht P hP0 hP _ _ (mlev_pos' m hm _) c
  have hμb : ∀ g, ‖μc g‖ ≤ a ^ (lv ml g + 1) / ml (lv ml g + 1) := by
    intro g
    rw [← hmean g]
    calc _ ≤ ∑ c : Fin (Lg g) → Fin 2, ‖((1 : ℂ) / 2) ^ (Lg g) *
          Yblk x D BG BG' P (lv ml g + 1) (flev t m (lv ml g + 1)) c‖ := norm_sum_le _ _
      _ ≤ ∑ c : Fin (Lg g) → Fin 2, ((1 : ℝ) / 2) ^ (Lg g) * (a ^ (lv ml g + 1) / ml (lv ml g + 1)) := by
          refine Finset.sum_le_sum (fun c _ => ?_)
          rw [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat]
          exact mul_le_mul_of_nonneg_left (hYb g c) (by positivity)
      _ = _ := by rw [← Finset.sum_mul, sum_half_pow, one_mul]
  have hb : ∀ g c, |Y g c - rf (μc g)| ≤ β g := by
    intro g c
    simp only [hY, hβ]
    rw [← map_sub]
    refine (hrf _).trans ((norm_sub_le _ _).trans ?_)
    have := hYb g c; have := hμb g
    have e : 2 * a ^ (lv ml g + 1) / (ml (lv ml g + 1) : ℝ) =
      a ^ (lv ml g + 1) / ml (lv ml g + 1) + a ^ (lv ml g + 1) / ml (lv ml g + 1) := by ring
    rw [e]; linarith
  set l := ε * m / 24 with hl
  have hl0 : 0 ≤ l := by positivity
  have hlb : ∀ g, l * β g ≤ 1 := by
    intro g
    have h1 := beta_le a m ha0 hsmall hm (lv ml g + 1)
    have : l * β g ≤ l * (2 / m) := mul_le_mul_of_nonneg_left h1 hl0
    have e : l * (2 / m) = ε / 12 := by rw [hl]; field_simp; ring
    linarith
  have hmain := seg_tail2 Lg Y (fun g => rf (μc g)) β hμ hb l hl0 hlb ε
  have hsumμ : ∑ g, μc g = Etrunc Γ t (ext x) P := by
    unfold Etrunc; exact mean_sum t m hm Γ (fun ℓ => Eell ℓ (ext x) P)
  have hβs : ∑ g, β g ^ 2 ≤ 12 / m := beta_sum a m ha0 hsmall hm Γ
  have hexp : Real.exp (-(l * ε) + l ^ 2 * ∑ g, β g ^ 2) ≤ Real.exp (-(ε ^ 2 * m / 48)) := by
    apply Real.exp_le_exp.2
    have : l ^ 2 * ∑ g, β g ^ 2 ≤ l ^ 2 * (12 / m) := mul_le_mul_of_nonneg_left hβs (by positivity)
    have e : -(l * ε) + l ^ 2 * (12 / m) = -(ε ^ 2 * m / 48) := by rw [hl]; field_simp; ring
    linarith
  refine le_trans (le_of_eq ?_) (hmain.trans (by linarith))
  refine Finset.sum_congr rfl (fun b _ => ?_)
  congr 3
  rw [map_sub, ← hsumμ, map_sum, map_sum, ← Finset.sum_sub_distrib]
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Mach.Seg
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (x : Idx n k → ℂ) (D : U.Tables n k) (hT : U.TabOK D) (BG BG' : ℕ) (hBG : D.BG = BG)
    (hBG' : D.BG' = BG') (hbs : ∀ s, D.bs s = bsv k s) (P : Pauli n × Pauli n) (hP0 : P.1 ≠ 0)
    (hP : (pairSupport P).card ≤ k) (K1 : ℝ) (hK : 0 ≤ K1)
    (hq : ∀ j u, u < D.N j → ‖x (D.e j u)‖ ≤ K1 * U.pTerm D j u) (t : ℝ) (ht : 0 < t)
    (hsmall : 8 / 3 * K1 * k * t ≤ 3 / 4) (m : ℝ) (hm : 0 < m) (Γ : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 12)
    (rf : ℂ →ₗ[ℝ] ℝ) (hrf : ∀ z, |rf z| ≤ ‖z‖),
    ∑ b : Fin (∑ g, segL n k BG BG' (mlev m) (cumL (mlev m) Γ) g) → Fin 2,
      ((1 : ℝ) / 2) ^ (∑ g, segL n k BG BG' (mlev m) (cumL (mlev m) Γ) g) *
      (if ε < |rf ((∑ g : Fin (cumL (mlev m) Γ), Yblk x D BG BG' P (lv (mlev m) g + 1)
          (flev t m (lv (mlev m) g + 1)) (segs (segL n k BG BG' (mlev m) (cumL (mlev m) Γ)) b g)) -
          Etrunc Γ t (ext x) P)| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(ε ^ 2 * m / 48)) :=
  @LindbladStructLearn.Mach.B.rec_tail
end LindbladStructLearn.Mach.B
