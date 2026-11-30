-- Prove2me | solution 1 for LindbladStructLearn.Mach.U.level_expect
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:29:06.603679+00:00
-- url     : https://prove2.me/submissions/8efd5875-4592-4868-808c-2245fa947586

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

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.refl (s : MState) : DetRun P 0 s s := ⟨fun i hi => absurd hi (by omega), rfl⟩
end LindbladStructLearn.Mach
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
lemma Same.refl (s : MState) : Same s s := ⟨rfl, rfl, rfl, rfl⟩
end LindbladStructLearn.Mach.A1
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
lemma RegFix.refl (s : MState) (S : Finset ℕ) : RegFix s s S := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma RegFix.tick {s t : MState} {S : Finset ℕ} (h : RegFix s t S) : RegFix s (tick t) S := h
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma tens_mul {n : ℕ} (a b : Fin n → Op Bool) :
    tens a * tens b = tens (fun i => a i * b i) := by
  ext x z
  simp only [tens, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp [Finset.prod_mul_distrib]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma tens_conjTranspose {n : ℕ} (a : Fin n → Op Bool) :
    (tens a)ᴴ = tens (fun i => (a i)ᴴ) := by
  ext x y
  simp [tens, Matrix.conjTranspose_apply]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma pauliMatrix_eq_tens {n : ℕ} (p : Pauli n) :
    pauliMatrix p = tens (fun i => onePauli (p i)) := rfl
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma onePauli_conjTranspose (a : Fin 4) : (onePauli a)ᴴ = onePauli a := by
  ext x y
  fin_cases a <;> cases x <;> cases y <;> simp [onePauli, Matrix.conjTranspose_apply]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma onePauli_mul (a b : Fin 4) :
    onePauli a * onePauli b = letterPhase a b • onePauli (letterMul a b) := by
  ext x y
  fin_cases a <;> fin_cases b <;> cases x <;> cases y <;>
    simp [onePauli, letterPhase, letterMul, Matrix.mul_apply]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma tens_smul (c : Fin n → ℂ) (a : Fin n → Op Bool) :
    tens (fun i => c i • a i) = (∏ i, c i) • tens a := by
  ext x y
  simp [tens, Finset.prod_mul_distrib]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliMatrix_mul (P Q : Pauli n) :
    pauliMatrix P * pauliMatrix Q = pauliPhase P Q • pauliMatrix (pauliProd P Q) := by
  rw [pauliMatrix_eq_tens, pauliMatrix_eq_tens, tens_mul]
  simp_rw [onePauli_mul]
  rw [tens_smul]
  rfl
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma mem_support_iff (p : Pauli n) (i : Fin n) : i ∈ support p ↔ p i ≠ 0 := by
  simp [support]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterMul_self (x : Fin 4) : letterMul x x = 0 := by
  fin_cases x <;> simp [letterMul]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma not_mem_support_iff (p : Pauli n) (i : Fin n) : i ∉ support p ↔ p i = 0 := by
  simp [support]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma restrict_support_sub (S : Finset (Fin n)) (Q : Pauli n) : support (restrict S Q) ⊆ S := by
  intro i hi
  rw [mem_support_iff] at hi
  by_contra h
  exact hi (by simp [restrict, h])
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_add_right (g : Super (Qubits n) (Qubits n)) (X Y : Op (Qubits n)) :
    applySuper g (X + Y) = applySuper g X + applySuper g Y := by
  ext i j
  simp only [applySuper, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_smul_right (g : Super (Qubits n) (Qubits n)) (c : ℂ) (X : Op (Qubits n)) :
    applySuper g (c • X) = c • applySuper g X := by
  ext i j
  simp only [applySuper, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
  ring
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
/-- fibres of the restriction map -/
lemma card_restrict_fibre (S : Finset (Fin n)) (R : Pauli n) (hR : R ∈ paulisOn S) :
    (Finset.univ.filter (fun A : Pauli n => restrict S A = R)).card = 4 ^ (n - S.card) := by
  have hR' : ∀ i, i ∉ S → R i = 0 := by
    intro i hi
    simp only [paulisOn, Finset.mem_filter, Finset.mem_univ, true_and] at hR
    by_contra h
    exact hi (hR ((mem_support_iff R i).2 h))
  have : Finset.univ.filter (fun A : Pauli n => restrict S A = R) =
      Fintype.piFinset (fun i => if i ∈ S then {R i} else (Finset.univ : Finset (Fin 4))) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, funext_iff,
      restrict]
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · have := h i; simp only [hi, if_true] at this; simp [hi, this]
      · simp [hi]
    · intro h i
      by_cases hi : i ∈ S
      · have := h i; simp only [hi, if_true, Finset.mem_singleton] at this; simp [hi, this]
      · simp [hi, hR' i hi]
  rw [this, Fintype.card_piFinset]
  have : ∀ i, ((if i ∈ S then {R i} else (Finset.univ : Finset (Fin 4))) : Finset (Fin 4)).card =
      if i ∈ S then 1 else 4 := by
    intro i; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  simp
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma sum_restrict (S : Finset (Fin n)) (f : Pauli n → ℂ) :
    ∑ A : Pauli n, f (restrict S A) = (4 : ℂ) ^ (n - S.card) * ∑ R ∈ paulisOn S, f R := by
  classical
  have hmem : ∀ A : Pauli n, restrict S A ∈ paulisOn S := by
    intro A
    simp only [paulisOn, Finset.mem_filter, Finset.mem_univ, true_and]
    exact restrict_support_sub S A
  rw [← Finset.sum_fiberwise_of_maps_to (fun A _ => hmem A)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun R hR => ?_)
  rw [Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_filter.1 hA).2]),
    Finset.sum_const, card_restrict_fibre S R hR]
  simp
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliMatrix_conjTranspose (P : Pauli n) : (pauliMatrix P)ᴴ = pauliMatrix P := by
  rw [pauliMatrix_eq_tens, tens_conjTranspose]
  simp_rw [onePauli_conjTranspose]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma mem_paulisOn_restrict (S : Finset (Fin n)) (A : Pauli n) : restrict S A ∈ paulisOn S := by
  simp only [paulisOn, Finset.mem_filter, Finset.mem_univ, true_and]
  exact restrict_support_sub S A
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliProd_mem (S : Finset (Fin n)) (P Q : Pauli n) (hP : support P ⊆ S) (hQ : support Q ⊆ S) :
    support (pauliProd P Q) ⊆ S := by
  intro i hi
  rw [mem_support_iff] at hi
  by_contra h
  apply hi
  have h1 := (not_mem_support_iff P i).1 (fun x => h (hP x))
  have h2 := (not_mem_support_iff Q i).1 (fun x => h (hQ x))
  simp [pauliProd, h1, h2, letterMul_self]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
def c5e (c : C5) : Fin 4 × Bool × Fin 4 := (letA c, bitV c, letB c)
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma c5e_bij : Function.Bijective c5e := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro a b h
  revert a b
  decide
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
def c5equiv : C5 ≃ Fin 4 × Bool × Fin 4 := Equiv.ofBijective c5e c5e_bij
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
def strEquiv (n : ℕ) : (Fin n → C5) ≃ Pauli n × Qubits n × Pauli n :=
  (Equiv.arrowCongr (Equiv.refl _) c5equiv).trans
    ((Equiv.arrowProdEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowProdEquivProdArrow _ _ _)))
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma strEquiv_apply (n : ℕ) (g : Fin n → C5) :
    strEquiv n g = (fun j => letA (g j), fun j => bitV (g j), fun j => letB (g j)) := rfl
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma reindex {β : Type*} [AddCommMonoid β] (n : ℕ) (F : Pauli n → Qubits n → Pauli n → β) :
    ∑ g : Fin n → C5, F (fun j => letA (g j)) (fun j => bitV (g j)) (fun j => letB (g j)) =
      ∑ A : Pauli n, ∑ v : Qubits n, ∑ B : Pauli n, F A v B := by
  rw [← (strEquiv n).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun A => Fintype.sum_congr _ _ fun v => Fintype.sum_congr _ _ fun B => ?_
  have : strEquiv n ((strEquiv n).symm (A, v, B)) = (A, v, B) := Equiv.apply_symm_apply _ _
  rw [strEquiv_apply] at this
  simp only [Prod.mk.injEq] at this
  obtain ⟨h1, h2, h3⟩ := this
  rw [h1, h2, h3]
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
lemma FrP.refl (s : MState) (S : Set ℕ) : FrP s s S := ⟨rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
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
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ}
lemma not_mem_pairSupport_iff (P : Pauli n × Pauli n) (i : Fin n) :
    i ∉ pairSupport P ↔ P.1 i = 0 ∧ P.2 i = 0 := by
  simp [pairSupport, support]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_leftRight {I : Type*} [Fintype I] [DecidableEq I] (a b X : Op I) :
    applySuper (leftRight a b) X = a * X * b := by
  ext i j
  simp only [applySuper, leftRight, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun r _ => ?_))
  ring
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_add {I : Type*} [Fintype I] [DecidableEq I] (g h : Super I I) (X : Op I) :
    applySuper (g + h) X = applySuper g X + applySuper h X := by
  ext i j
  simp [applySuper, add_mul, Finset.sum_add_distrib]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_sub {I : Type*} [Fintype I] [DecidableEq I] (g h : Super I I) (X : Op I) :
    applySuper (g - h) X = applySuper g X - applySuper h X := by
  ext i j
  simp [applySuper, sub_mul, Finset.sum_sub_distrib]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_smul {I : Type*} [Fintype I] [DecidableEq I] (c : ℂ) (g : Super I I) (X : Op I) :
    applySuper (c • g) X = c • applySuper g X := by
  ext i j
  simp [applySuper, mul_assoc, Finset.mul_sum]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_sum {I : Type*} [Fintype I] [DecidableEq I] {ι : Type*} (s : Finset ι)
    (g : ι → Super I I) (X : Op I) :
    applySuper (∑ a ∈ s, g a) X = ∑ a ∈ s, applySuper (g a) X := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; simp [applySuper]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, applySuper_add, ih]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma lindbladSuper_eq (x : Pauli n × Pauli n → ℂ) :
    lindbladSuper x = ∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0),
      x P • termSuper P := rfl
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterMul_zero_left (x : Fin 4) : letterMul 0 x = x := by
  fin_cases x <;> simp [letterMul]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterMul_zero_right (x : Fin 4) : letterMul x 0 = x := by
  fin_cases x <;> simp [letterMul]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterPhase_zero_left (x : Fin 4) : letterPhase 0 x = 1 := by
  fin_cases x <;> simp [letterPhase]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterPhase_zero_right (x : Fin 4) : letterPhase x 0 = 1 := by
  fin_cases x <;> simp [letterPhase]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma sum_Idx_gen {k : ℕ} {M : Type*} [AddCommMonoid M] (f : Pauli n × Pauli n → M)
    (hf : ∀ P : Pauli n × Pauli n, ¬ (P.1 ≠ 0 ∧ (pairSupport P).card ≤ k) → f P = 0) :
    ∑ b : Idx n k, f b.1 = ∑ P, f P := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (fun P : Pauli n × Pauli n =>
    P.1 ≠ 0 ∧ (pairSupport P).card ≤ k)) (by simp) f]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro P _ hP
  apply hf
  simpa using hP
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma lindbladAdj_eq (x : Pauli n × Pauli n → ℂ) :
    lindbladAdj x = ∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0),
      x P • termAdj P := rfl
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterMul_comm (a b : Fin 4) : letterMul a b = letterMul b a := by
  fin_cases a <;> fin_cases b <;> rfl
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterMul_assoc (a b c : Fin 4) : letterMul (letterMul a b) c = letterMul a (letterMul b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_termAdj (b : Pauli n × Pauli n) (Q : Pauli n) :
    applySuper (termAdj b) (pauliMatrix Q) = adjTermCoeff b Q • pauliMatrix (adjTermPauli b Q) := by
  have e1 : pauliProd (pauliProd b.2 b.1) Q = pauliProd (pauliProd b.2 Q) b.1 := by
    funext i; simp only [pauliProd]
    rw [letterMul_assoc, letterMul_comm (b.1 i), ← letterMul_assoc]
  have e2 : pauliProd (pauliProd Q b.2) b.1 = pauliProd (pauliProd b.2 Q) b.1 := by
    funext i; simp only [pauliProd]; rw [letterMul_comm (Q i)]
  rw [termAdj, applySuper_sub, applySuper_smul, applySuper_add, applySuper_leftRight,
    applySuper_leftRight, applySuper_leftRight]
  simp only [Matrix.mul_one, Matrix.one_mul]
  rw [← Matrix.mul_assoc (pauliMatrix Q)]
  rw [pauliMatrix_mul b.2 Q, pauliMatrix_mul b.2 b.1, pauliMatrix_mul Q b.2]
  simp only [Matrix.smul_mul]
  rw [pauliMatrix_mul (pauliProd b.2 Q) b.1, pauliMatrix_mul (pauliProd b.2 b.1) Q,
    pauliMatrix_mul (pauliProd Q b.2) b.1, e1, e2]
  simp only [adjTermCoeff, adjTermPauli, smul_smul, ← sub_smul, ← add_smul, smul_add]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma adjTermCoeff_disjoint (b : Pauli n × Pauli n) (Q : Pauli n)
    (h : Disjoint (support Q) (pairSupport b)) : adjTermCoeff b Q = 0 := by
  have hs : ∀ i, Q i = 0 ∨ (b.1 i = 0 ∧ b.2 i = 0) := by
    intro i
    by_cases hq : Q i = 0
    · exact Or.inl hq
    · right
      have hi : i ∈ support Q := (mem_support_iff Q i).2 hq
      have : i ∉ pairSupport b := Finset.disjoint_left.1 h hi
      exact (not_mem_pairSupport_iff b i).1 this
  have p1 : pauliPhase b.2 Q * pauliPhase (pauliProd b.2 Q) b.1 = pauliPhase b.2 b.1 := by
    unfold pauliPhase; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rcases hs i with hq | ⟨h1, h2⟩
    · simp [hq, pauliProd, letterMul_zero_right, letterPhase_zero_right]
    · simp [h1, h2, pauliProd, letterMul_zero_left, letterPhase_zero_left, letterPhase_zero_right]
  have p2 : pauliPhase b.2 b.1 * pauliPhase (pauliProd b.2 b.1) Q = pauliPhase b.2 b.1 := by
    unfold pauliPhase; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rcases hs i with hq | ⟨h1, h2⟩
    · simp [hq, letterPhase_zero_right]
    · simp [h1, h2, pauliProd, letterMul_zero_left, letterPhase_zero_left, letterPhase_zero_right]
  have p3 : pauliPhase Q b.2 * pauliPhase (pauliProd Q b.2) b.1 = pauliPhase b.2 b.1 := by
    unfold pauliPhase; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rcases hs i with hq | ⟨h1, h2⟩
    · simp [hq, pauliProd, letterMul_zero_left, letterPhase_zero_left]
    · simp [h1, h2, pauliProd, letterMul_zero_right, letterPhase_zero_left, letterPhase_zero_right]
  rw [adjTermCoeff, p1, p2, p3]
  ring
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma ext_Idx {k : ℕ} (x : Idx n k → ℂ) (b : Idx n k) : ext x b.1 = x b := by
  unfold ext; rw [dif_pos b.2]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_adj {k : ℕ} (x : Idx n k → ℂ) (Q : Pauli n) :
    applySuper (lindbladAdj (ext x)) (pauliMatrix Q) =
      ∑ b : Idx n k, (x b * adjTermCoeff b.1 Q) • pauliMatrix (adjTermPauli b.1 Q) := by
  classical
  rw [lindbladAdj_eq, applySuper_sum]
  simp_rw [applySuper_smul, applySuper_termAdj, smul_smul]
  rw [Finset.sum_filter]
  rw [← sum_Idx_gen (k := k) (fun P => if P.1 ≠ 0 then
    (ext x P * adjTermCoeff P Q) • pauliMatrix (adjTermPauli P Q) else 0)]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [if_pos b.2.1, ext_Idx]
  · intro P hP
    by_cases h1 : P.1 ≠ 0
    · rw [if_pos h1]
      have : ext x P = 0 := by unfold ext; rw [dif_neg hP]
      rw [this, zero_mul, zero_smul]
    · rw [if_neg h1]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma support_pauliProd (P Q : Pauli n) : support (pauliProd P Q) ⊆ support P ∪ support Q := by
  intro i hi
  rw [mem_support_iff] at hi
  rw [Finset.mem_union, mem_support_iff, mem_support_iff]
  by_contra h
  push Not at h
  apply hi
  simp [pauliProd, h.1, h.2, letterMul_self]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma support_adjTermPauli (b : Pauli n × Pauli n) (Q : Pauli n) :
    support (adjTermPauli b Q) ⊆ support Q ∪ pairSupport b := by
  intro i hi
  have h1 := support_pauliProd _ _ hi
  rw [Finset.mem_union] at h1 ⊢
  rcases h1 with h1 | h1
  · have h2 := support_pauliProd _ _ h1
    rw [Finset.mem_union] at h2
    rcases h2 with h2 | h2
    · right; exact Finset.mem_union_right _ h2
    · left; exact h2
  · right; exact Finset.mem_union_left _ h1
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_eq_mulVec (g : Super (Qubits n) (Qubits n)) (X : Op (Qubits n)) (i j : Qubits n) :
    applySuper g X i j = Matrix.mulVec g (fun p => X p.1 p.2) (i, j) := by
  simp [applySuper, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_mul (g h : Super (Qubits n) (Qubits n)) (X : Op (Qubits n)) :
    applySuper (g * h) X = applySuper g (applySuper h X) := by
  ext i j
  rw [applySuper_eq_mulVec, applySuper_eq_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  funext p
  rw [applySuper_eq_mulVec]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma trace_adj_term (b : Pauli n × Pauli n) (Y X : Op (Qubits n)) :
    (applySuper (termAdj b) Y * X).trace = (Y * applySuper (termSuper b) X).trace := by
  rw [termAdj, termSuper, applySuper_sub, applySuper_sub, applySuper_smul, applySuper_smul,
    applySuper_add, applySuper_add]
  simp only [applySuper_leftRight, Matrix.mul_one, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_add]
  have e1 : (pauliMatrix b.2 * Y * pauliMatrix b.1 * X).trace =
      (Y * (pauliMatrix b.1 * X * pauliMatrix b.2)).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (pauliMatrix b.2)]
    simp only [Matrix.mul_assoc]
  have e2 : (pauliMatrix b.2 * pauliMatrix b.1 * Y * X).trace =
      (Y * (X * (pauliMatrix b.2 * pauliMatrix b.1))).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have e3 : (Y * (pauliMatrix b.2 * pauliMatrix b.1) * X).trace =
      (Y * (pauliMatrix b.2 * pauliMatrix b.1 * X)).trace := by
    rw [Matrix.mul_assoc]
  rw [e1, e2, e3]
  ring
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma ntr_adj (x : Pauli n × Pauli n → ℂ) (Y X : Op (Qubits n)) :
    ntr (applySuper (lindbladAdj x) Y * X) = ntr (Y * applySuper (lindbladSuper x) X) := by
  unfold ntr
  congr 1
  rw [lindbladAdj_eq, lindbladSuper_eq, applySuper_sum, applySuper_sum, Finset.sum_mul,
    Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [applySuper_smul, applySuper_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, trace_adj_term]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma ntr_adj_pow (x : Pauli n × Pauli n → ℂ) (r : ℕ) (Y X : Op (Qubits n)) :
    ntr (applySuper (lindbladAdj x ^ r) Y * X) = ntr (Y * applySuper (lindbladSuper x ^ r) X) := by
  induction r generalizing Y X with
  | zero =>
    have h1 : ∀ Z : Op (Qubits n), applySuper (1 : Super (Qubits n) (Qubits n)) Z = Z := by
      intro Z; ext i j
      simp only [applySuper, Matrix.one_apply, Prod.mk.injEq]
      simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
    rw [pow_zero, pow_zero, h1, h1]
  | succ r ih =>
    rw [pow_succ, applySuper_mul, ih, ntr_adj, pow_succ', applySuper_mul]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
/-- Helper A: the term-choice average -/
lemma sum_pick (D : Tables n k) (j : Fin n) (hN : D.N j ≤ 2 ^ D.B')
    (hcell : ∀ c u, D.cell j c = some u → u < D.N j)
    {M : Type*} [AddCommGroup M] [Module ℂ M] (F : Option ℕ → M) (hF : F none = 0) :
    ∑ m ∈ Finset.range 8, ∑ c ∈ Finset.range (2 ^ D.B), ∑ u' ∈ Finset.range (2 ^ D.B'),
      F (pickTerm D j m c u') =
      ((8 * 2 ^ D.B * 2 ^ D.B' : ℕ) : ℂ) • ∑ u ∈ Finset.range (D.N j), (pTerm D j u : ℂ) • F (some u) := by
  classical
  -- split m = 7 from the rest
  rw [Finset.sum_range_succ]
  have h7 : ∑ c ∈ Finset.range (2 ^ D.B), ∑ u' ∈ Finset.range (2 ^ D.B'), F (pickTerm D j 7 c u') =
      ((2 ^ D.B : ℕ) : ℂ) • ∑ u ∈ Finset.range (D.N j), F (some u) := by
    simp only [pickTerm, if_true]
    rw [Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    congr 1
    have hsub : Finset.range (D.N j) ⊆ Finset.range (2 ^ D.B') := Finset.range_subset_range.2 hN
    rw [← Finset.sum_subset hsub (fun u hu hu' => by
      rw [Finset.mem_range] at hu hu'
      simp [hu', hF])]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_range] at hu; simp [hu]
  have hlt : ∀ m ∈ Finset.range 7, ∑ c ∈ Finset.range (2 ^ D.B), ∑ u' ∈ Finset.range (2 ^ D.B'),
      F (pickTerm D j m c u') = ((2 ^ D.B' : ℕ) : ℂ) •
        ∑ u ∈ Finset.range (D.N j), ((cellCnt D j u : ℕ) : ℂ) • F (some u) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hm7 : m ≠ 7 := by omega
    simp only [pickTerm, hm7, if_false]
    rw [Finset.sum_comm' (t' := Finset.range (2 ^ D.B')) (s' := fun _ => Finset.range (2 ^ D.B))
      (by intro a b; simp [and_comm])]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ]
    congr 1
    -- fiberwise over the cell value
    have : ∀ c ∈ Finset.range (2 ^ D.B), F (D.cell j c) =
        ∑ u ∈ Finset.range (D.N j), (if D.cell j c = some u then F (some u) else 0) := by
      intro c _
      rcases hc : D.cell j c with _ | u
      · simp [hF]
      · simp only [Option.some.injEq]
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (hcell c u hc))]
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    rfl
  rw [Finset.sum_congr rfl hlt, Finset.sum_const, Finset.card_range, h7]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_range] at hu
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  simp only [pTerm, if_pos hu]
  push_cast
  field_simp
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
/-- Helper B: the site-position average -/
lemma sum_site (b bmax ℓ : ℕ) (hb : b ≤ bmax) (hℓ : 0 < ℓ)
    {M : Type*} [AddCommGroup M] [Module ℂ M] (G : ℕ → M) :
    ∑ r ∈ Finset.range (2 ^ bmax), G ((r % 2 ^ b) % ℓ) =
      ((2 ^ bmax : ℕ) : ℂ) • ∑ pos ∈ Finset.range ℓ,
        ((siteCnt b ℓ pos : ℝ) / 2 ^ b : ℂ) • G pos := by
  classical
  have hsplit : 2 ^ bmax = 2 ^ b * 2 ^ (bmax - b) := by rw [← pow_add, Nat.add_sub_cancel' hb]
  have hmod : ∀ (m q : ℕ) (f : ℕ → M), ∑ r ∈ Finset.range (m * q), f (r % m) =
      q • ∑ v ∈ Finset.range m, f v := by
    intro m q f
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rw [hsplit, hmod (2 ^ b) (2 ^ (bmax - b)) (fun v => G (v % ℓ))]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range (2 ^ b)) (t := Finset.range ℓ)
    (g := fun v => v % ℓ) (f := fun v => G (v % ℓ))
    (fun v _ => Finset.mem_range.2 (Nat.mod_lt _ hℓ))]
  rw [← Nat.cast_smul_eq_nsmul ℂ, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun pos _ => ?_
  rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.1 hv).2]),
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  simp only [smul_smul]
  congr 1
  try simp only [siteCnt]
  have h2 : (2 : ℂ) ^ b ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  field_simp
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma stepR_val (x : Idx n k → ℂ) (D : Tables n k) (c : ℂ) (Q : Pauli n) (L : List (Fin n))
    (hL : L ≠ []) (ω : ℕ × ℕ × ℕ × ℕ) :
    (stepR x D (c, Q, L) ω).1 • pauliMatrix (stepR x D (c, Q, L) ω).2.1 =
      stepVal x D c Q L ((ω.1 % 2 ^ (D.bsel L.length)) % L.length)
        (pickTerm D (L.get ⟨(ω.1 % 2 ^ (D.bsel L.length)) % L.length,
          Nat.mod_lt _ (List.length_pos_of_ne_nil hL)⟩) ω.2.1 ω.2.2.1 ω.2.2.2) := by
  have hl : ¬ L.length = 0 := by simpa using hL
  have hp : (ω.1 % 2 ^ (D.bsel L.length)) % L.length < L.length :=
    Nat.mod_lt _ (List.length_pos_of_ne_nil hL)
  unfold stepR stepVal
  simp only [hl, dif_neg, not_false_eq_true, dif_pos hp]
  rcases pickTerm D _ ω.2.1 ω.2.2.1 ω.2.2.2 with _ | u
  · simp
  · rfl
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
/-- the step is unbiased for `c · L†(σ_Q)` -/
theorem step_unbiased (x : Idx n k → ℂ) (D : Tables n k) (c : ℂ) (Q : Pauli n) (L : List (Fin n))
    (hL : L ≠ []) (hnd : L.Nodup) (hQ : support Q ⊆ L.toFinset)
    (hb : D.bsel L.length ≤ D.bmax) (hb2 : L.length ≤ 2 ^ D.bsel L.length)
    (hN : ∀ j, D.N j ≤ 2 ^ D.B')
    (hcell : ∀ j c u, D.cell j c = some u → u < D.N j)
    (hinj : ∀ j u u', u < D.N j → u' < D.N j → D.e j u = D.e j u' → u = u')
    (he : ∀ j u, u < D.N j → j ∈ pairSupport (D.e j u).1)
    (hsurj : ∀ j (b : Idx n k), j ∈ pairSupport b.1 → ∃ u < D.N j, D.e j u = b) :
    ∑ ω ∈ Om D, (stepR x D (c, Q, L) ω).1 • pauliMatrix (stepR x D (c, Q, L) ω).2.1 =
      ((Om D).card : ℂ) • (c • applySuper (lindbladAdj (ext x)) (pauliMatrix Q)) := by
  classical
  have hℓ : 0 < L.length := List.length_pos_of_ne_nil hL
  let G : ℕ → Op (Qubits n) := fun pos =>
    if h : pos < L.length then ((8 * 2 ^ D.B * 2 ^ D.B' : ℕ) : ℂ) • ∑ u ∈ Finset.range (D.N (L.get ⟨pos, h⟩)),
      (pTerm D (L.get ⟨pos, h⟩) u : ℂ) • stepVal x D c Q L pos (some u) else 0
  have hinner : ∀ r, ∑ m ∈ Finset.range 8, ∑ cc ∈ Finset.range (2 ^ D.B), ∑ u' ∈ Finset.range (2 ^ D.B'),
      (stepR x D (c, Q, L) (r, m, cc, u')).1 • pauliMatrix (stepR x D (c, Q, L) (r, m, cc, u')).2.1 =
      G ((r % 2 ^ D.bsel L.length) % L.length) := by
    intro r
    have hp : (r % 2 ^ D.bsel L.length) % L.length < L.length := Nat.mod_lt _ hℓ
    simp only [stepR_val x D c Q L hL]
    have hs := sum_pick D (L.get ⟨_, hp⟩) (hN _) (hcell _)
      (fun o => stepVal x D c Q L ((r % 2 ^ D.bsel L.length) % L.length) o) (by simp [stepVal])
    beta_reduce at hs
    rw [hs]
    simp only [G, dif_pos hp]
  unfold Om
  rw [Finset.sum_product]
  simp only [Finset.sum_product]
  rw [Finset.sum_congr rfl (fun r _ => hinner r), sum_site (D.bsel L.length) D.bmax L.length hb hℓ G]
  -- the per-pair value
  let H : Idx n k → Op (Qubits n) := fun bb =>
    (c * x bb * adjTermCoeff bb.1 Q / ((L.toFinset ∩ pairSupport bb.1).card : ℂ)) •
      pauliMatrix (adjTermPauli bb.1 Q)
  have hpos : ∀ pos (h : pos < L.length), ((siteCnt (D.bsel L.length) L.length pos : ℝ) / 2 ^ (D.bsel L.length) : ℂ) • G pos =
      ((8 * 2 ^ D.B * 2 ^ D.B' : ℕ) : ℂ) • ∑ u ∈ Finset.range (D.N (L.get ⟨pos, h⟩)), H (D.e (L.get ⟨pos, h⟩) u) := by
    intro pos h
    simp only [G, dif_pos h]
    rw [smul_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_range] at hu
    simp only [stepVal, dif_pos h, H, smul_smul]
    congr 1
    have hsc : (1 : ℝ) ≤ siteCnt (D.bsel L.length) L.length pos := by
      have : pos ∈ (Finset.range (2 ^ D.bsel L.length)).filter (fun v => v % L.length = pos) := by
        rw [Finset.mem_filter, Finset.mem_range]; exact ⟨lt_of_lt_of_le h hb2, Nat.mod_eq_of_lt h⟩
      exact_mod_cast Finset.card_pos.2 ⟨pos, this⟩
    have hpt : 0 < pTerm D (L.get ⟨pos, h⟩) u := by
      unfold pTerm; rw [if_pos hu]; positivity
    have hcard : ((L.toFinset ∩ pairSupport (D.e (L.get ⟨pos, h⟩) u).1).card : ℂ) ≠ 0 := by
      have : 0 < (L.toFinset ∩ pairSupport (D.e (L.get ⟨pos, h⟩) u).1).card :=
        Finset.card_pos.2 ⟨L.get ⟨pos, h⟩, Finset.mem_inter.2 ⟨List.mem_toFinset.2 (List.get_mem _ _),
          he _ u hu⟩⟩
      exact_mod_cast this.ne'
    have h2 : (2 : ℂ) ^ D.bsel L.length ≠ 0 := pow_ne_zero _ (by norm_num)
    have hs0 : ((siteCnt (D.bsel L.length) L.length pos : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (siteCnt (D.bsel L.length) L.length pos : ℝ) ≠ 0 by linarith)
    have hp0 : ((pTerm D (L.get ⟨pos, h⟩) u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpt.ne'
    have hs0' : ((siteCnt (D.bsel L.length) L.length pos : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (siteCnt (D.bsel L.length) L.length pos) ≠ 0 by
        intro h0; rw [h0] at hsc; norm_num at hsc)
    simp only [piSite]
    push_cast
    field_simp
  -- reindex terms
  have hterms : ∀ (j : Fin n), ∑ u ∈ Finset.range (D.N j), H (D.e j u) =
      ∑ bb ∈ Finset.univ.filter (fun bb : Idx n k => j ∈ pairSupport bb.1), H bb := by
    intro j
    apply Finset.sum_nbij (fun u => D.e j u)
    · intro u hu
      have hu' : u < D.N j := by simpa using hu
      simp [he j u hu']
    · intro u hu u' hu' h
      exact hinj j u u' (by simpa using hu) (by simpa using hu') h
    · intro bb hbb
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hbb
      obtain ⟨u, hu, rfl⟩ := hsurj j bb hbb
      exact ⟨u, by simpa using hu, rfl⟩
    · intro u _; rfl
  have hsum1 : ∑ pos ∈ Finset.range L.length,
      ((siteCnt (D.bsel L.length) L.length pos : ℝ) / 2 ^ (D.bsel L.length) : ℂ) • G pos =
      ((8 * 2 ^ D.B * 2 ^ D.B' : ℕ) : ℂ) • ∑ j ∈ L.toFinset,
        ∑ bb ∈ Finset.univ.filter (fun bb : Idx n k => j ∈ pairSupport bb.1), H bb := by
    let F : Fin n → Op (Qubits n) := fun j =>
      ∑ bb ∈ Finset.univ.filter (fun bb : Idx n k => j ∈ pairSupport bb.1), H bb
    have hK : ∀ pos ∈ Finset.range L.length,
        ((siteCnt (D.bsel L.length) L.length pos : ℝ) / 2 ^ (D.bsel L.length) : ℂ) • G pos =
        ((8 * 2 ^ D.B * 2 ^ D.B' : ℕ) : ℂ) • (if h : pos < L.length then F (L.get ⟨pos, h⟩) else 0) := by
      intro pos hp
      have h := Finset.mem_range.1 hp
      rw [hpos pos h, dif_pos h, hterms]
    rw [Finset.sum_congr rfl hK, ← Finset.smul_sum]
    congr 1
    rw [List.sum_toFinset _ hnd, ← Finset.sum_fin_eq_sum_range (fun i => F (L.get i))]
    simp only [List.get_eq_getElem]
    rw [Fin.sum_univ_fun_getElem]
  rw [hsum1]
  have hswap : ∑ j ∈ L.toFinset, ∑ bb ∈ Finset.univ.filter (fun bb : Idx n k => j ∈ pairSupport bb.1), H bb =
      c • applySuper (lindbladAdj (ext x)) (pauliMatrix Q) := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun bb => L.toFinset ∩ pairSupport bb.1)
      (by intro j bb; simp [Finset.mem_inter, and_comm])]
    rw [applySuper_adj, Finset.smul_sum]
    refine Finset.sum_congr rfl fun bb _ => ?_
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    simp only [H, smul_smul]
    by_cases hd : Disjoint L.toFinset (pairSupport bb.1)
    · rw [adjTermCoeff_disjoint _ _ (Finset.disjoint_of_subset_left hQ hd)]; simp
    · have hcard : ((L.toFinset ∩ pairSupport bb.1).card : ℂ) ≠ 0 := by
        have : 0 < (L.toFinset ∩ pairSupport bb.1).card := by
          obtain ⟨i, hiA, hib⟩ := Finset.not_disjoint_iff.1 hd
          exact Finset.card_pos.2 ⟨i, Finset.mem_inter.2 ⟨hiA, hib⟩⟩
        exact_mod_cast this.ne'
      congr 1
      field_simp
  rw [hswap, smul_smul]
  congr 1
  simp only [Om, Finset.card_product, Finset.card_range]
  push_cast; ring
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma newSites_nodup (L : List (Fin n)) (b : Idx n k) : (newSites L b).Nodup :=
  (Finset.sort_nodup _ _).filter _
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma newSites_length (L : List (Fin n)) (b : Idx n k) : (newSites L b).length ≤ (pairSupport b.1).card :=
  (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma stepR_good (x : Idx n k → ℂ) (D : Tables n k) (σ : ℂ × Pauli n × List (Fin n))
    (ω : ℕ × ℕ × ℕ × ℕ) (h : GoodSt σ) (hk : ∀ b : Idx n k, (pairSupport b.1).card ≤ k) :
    GoodSt (stepR x D σ ω) ∧ (stepR x D σ ω).2.2.length ≤ σ.2.2.length + k := by
  obtain ⟨c, Q, L⟩ := σ
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  have hl : ¬ L.length = 0 := by simpa using h1
  unfold stepR
  simp only [hl, dif_neg, not_false_eq_true]
  rcases pickTerm D _ ω.2.1 ω.2.2.1 ω.2.2.2 with _ | u
  · exact ⟨⟨h1, h2, h3⟩, by simp⟩
  · simp only
    set b := D.e (L.get ⟨(ω.1 % 2 ^ D.bsel L.length) % L.length, _⟩) u
    refine ⟨⟨by simp [h1], ?_, ?_⟩, ?_⟩
    · refine List.Nodup.append h2 (newSites_nodup L b) ?_
      intro a ha hb'
      simp [newSites] at hb'
      exact hb'.2 ha
    · intro i hi
      have := support_adjTermPauli b.1 Q hi
      rw [List.toFinset_append, Finset.mem_union]
      rcases Finset.mem_union.1 this with h | h
      · exact Or.inl (h3 h)
      · by_cases hiL : i ∈ L
        · exact Or.inl (List.mem_toFinset.2 hiL)
        · right; rw [List.mem_toFinset]; simp [newSites, h, hiL]
    · rw [List.length_append]
      have := (newSites_length L b).trans (hk b)
      omega
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma applySuper_finsum {ι : Type*} (s : Finset ι) (g : Super (Qubits n) (Qubits n))
    (X : ι → Op (Qubits n)) : applySuper g (∑ a ∈ s, X a) = ∑ a ∈ s, applySuper g (X a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext i j; simp [applySuper]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, applySuper_add_right, ih]
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma term_R (x : Idx n k → ℂ) (ℓ : ℕ) (P : Pauli n × Pauli n) (R : Pauli n) :
    ntr (applySuper (lindbladAdj (ext x) ^ ℓ) (c0 P R • pauliMatrix (Q0 P R)) * pauliMatrix R) =
      ntr ((chi P.1 P.2 (pauliMatrix R))ᴴ * applySuper (lindbladSuper (ext x) ^ ℓ) (pauliMatrix R)) := by
  rw [ntr_adj_pow]
  congr 2
  simp only [chi, Matrix.conjTranspose_mul, pauliMatrix_conjTranspose, Matrix.mul_assoc, c0, Q0]
  rw [← Matrix.mul_assoc, pauliMatrix_mul P.2, Matrix.smul_mul, pauliMatrix_mul, smul_smul]
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma eell_avg (x : Idx n k → ℂ) (ℓ : ℕ) (P : Pauli n × Pauli n) :
    Eell ℓ (ext x) P = (1 / (4 ^ (pairSupport P).card : ℂ)) * ∑ R ∈ paulisOn (pairSupport P),
      ntr (applySuper (lindbladAdj (ext x) ^ ℓ) (c0 P R • pauliMatrix (Q0 P R)) * pauliMatrix R) := by
  unfold Eell pauliAvg
  simp only [term_R]
  ring
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites)
variable {n k : ℕ}
lemma sum_mod_pow {M : Type*} [AddCommMonoid M] (b B : ℕ) (hb : b ≤ B) (f : ℕ → M) :
    ∑ r ∈ Finset.range (2 ^ B), f (r % 2 ^ b) = (2 ^ (B - b)) • ∑ v ∈ Finset.range (2 ^ b), f v := by
  have hsplit : 2 ^ B = 2 ^ b * 2 ^ (B - b) := by rw [← pow_add, Nat.add_sub_cancel' hb]
  rw [hsplit]
  generalize 2 ^ (B - b) = q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites)
variable {n k : ℕ}
lemma sum_pick (D : Tables n k) (j : Fin n) (hN : D.N j ≤ 2 ^ D.Bp j)
    (hB : D.Bp j + 3 ≤ D.BG) (hB' : D.Bp j ≤ D.BG')
    (hcell : ∀ c u, D.cell j c = some u → u < D.N j)
    {M : Type*} [AddCommGroup M] [Module ℂ M] (F : Option ℕ → M) (hF : F none = 0) :
    ∑ m ∈ Finset.range 8, ∑ c ∈ Finset.range (2 ^ D.BG), ∑ u' ∈ Finset.range (2 ^ D.BG'),
      F (pickTerm D j m c u') =
      ((8 * 2 ^ D.BG * 2 ^ D.BG' : ℕ) : ℂ) • ∑ u ∈ Finset.range (D.N j), (pTerm D j u : ℂ) • F (some u) := by
  have h1 : ∀ m, ∑ c ∈ Finset.range (2 ^ D.BG), ∑ u' ∈ Finset.range (2 ^ D.BG'), F (pickTerm D j m c u') =
      (2 ^ (D.BG - (D.Bp j + 3)) * 2 ^ (D.BG' - D.Bp j)) • ∑ c ∈ Finset.range (2 ^ (D.Bp j + 3)),
        ∑ u' ∈ Finset.range (2 ^ D.Bp j), F (R.pickTerm (oldT D j) j m c u') := by
    intro m
    have e1 : ∀ c, ∑ u' ∈ Finset.range (2 ^ D.BG'), F (pickTerm D j m c u') =
        2 ^ (D.BG' - D.Bp j) • ∑ u' ∈ Finset.range (2 ^ D.Bp j),
          F (if m = 7 then (if u' < D.N j then some u' else none) else D.cell j (c % 2 ^ (D.Bp j + 3))) := by
      intro c
      rw [← sum_mod_pow (D.Bp j) D.BG' hB' (fun u' => F (if m = 7 then (if u' < D.N j then some u' else none)
        else D.cell j (c % 2 ^ (D.Bp j + 3))))]
      refine Finset.sum_congr rfl fun u' _ => ?_
      simp only [pickTerm]
    rw [Finset.sum_congr rfl (fun c _ => e1 c), ← Finset.smul_sum]
    have e2 := sum_mod_pow (D.Bp j + 3) D.BG hB (fun c => ∑ u' ∈ Finset.range (2 ^ D.Bp j),
      F (if m = 7 then (if u' < D.N j then some u' else none) else D.cell j c))
    beta_reduce at e2
    rw [e2, mul_comm, mul_smul]
    congr 2
  rw [Finset.sum_congr rfl (fun m _ => h1 m), ← Finset.smul_sum]
  have hs := R.sum_pick (oldT D j) j hN hcell F hF
  change ∑ m ∈ Finset.range 8, ∑ c ∈ Finset.range (2 ^ (D.Bp j + 3)),
        ∑ u' ∈ Finset.range (2 ^ D.Bp j), F (R.pickTerm (oldT D j) j m c u') = _ at hs
  rw [hs, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  · push_cast
    rw [show (2 : ℂ) ^ D.BG = 2 ^ (D.BG - (D.Bp j + 3)) * 2 ^ (D.Bp j + 3) by
        rw [← pow_add, Nat.sub_add_cancel hB],
      show (2 : ℂ) ^ D.BG' = 2 ^ (D.BG' - D.Bp j) * 2 ^ D.Bp j by
        rw [← pow_add, Nat.sub_add_cancel hB']]
    simp only [oldT]; ring
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites)
variable {n k : ℕ}
lemma sum_site (b ℓ : ℕ) (hℓ : 0 < ℓ) {M : Type*} [AddCommGroup M] [Module ℂ M] (G : ℕ → M) :
    ∑ r ∈ Finset.range (2 ^ b), G (r % ℓ) =
      ((2 ^ b : ℕ) : ℂ) • ∑ pos ∈ Finset.range ℓ, ((siteCnt b ℓ pos : ℝ) / 2 ^ b : ℂ) • G pos := by
  rw [← R.sum_site b b ℓ le_rfl hℓ G]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Nat.mod_eq_of_lt (Finset.mem_range.1 hr)]
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites)
variable {n k : ℕ}
lemma stepR_val (x : Idx n k → ℂ) (D : Tables n k) (s : ℕ) (c : ℂ) (Q : Pauli n) (L : List (Fin n))
    (hL : L ≠ []) (ω : ℕ × ℕ × ℕ × ℕ) :
    (stepR x D s (c, Q, L) ω).1 • pauliMatrix (stepR x D s (c, Q, L) ω).2.1 =
      stepVal x D s c Q L (ω.1 % L.length)
        (pickTerm D (L.get ⟨ω.1 % L.length,
          Nat.mod_lt _ (List.length_pos_of_ne_nil hL)⟩) ω.2.1 ω.2.2.1 ω.2.2.2) := by
  have hl : ¬ L.length = 0 := by simpa using hL
  have hp : ω.1 % L.length < L.length :=
    Nat.mod_lt _ (List.length_pos_of_ne_nil hL)
  unfold stepR stepVal
  simp only [hl, dif_neg, not_false_eq_true, dif_pos hp]
  rcases pickTerm D _ ω.2.1 ω.2.2.1 ω.2.2.2 with _ | u
  · simp
  · rfl
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites)
variable {n k : ℕ}
/-- the step is unbiased for `c · L†(σ_Q)` -/
theorem step_unbiased (x : Idx n k → ℂ) (D : Tables n k) (s : ℕ) (c : ℂ) (Q : Pauli n) (L : List (Fin n))
    (hL : L ≠ []) (hnd : L.Nodup) (hQ : support Q ⊆ L.toFinset)
    (hb2 : L.length ≤ 2 ^ D.bs s)
    (hN : ∀ j, D.N j ≤ 2 ^ D.Bp j) (hB : ∀ j, D.Bp j + 3 ≤ D.BG) (hB' : ∀ j, D.Bp j ≤ D.BG')
    (hcell : ∀ j c u, D.cell j c = some u → u < D.N j)
    (hinj : ∀ j u u', u < D.N j → u' < D.N j → D.e j u = D.e j u' → u = u')
    (he : ∀ j u, u < D.N j → j ∈ pairSupport (D.e j u).1)
    (hsurj : ∀ j (b : Idx n k), j ∈ pairSupport b.1 → ∃ u < D.N j, D.e j u = b) :
    ∑ ω ∈ Om D s, (stepR x D s (c, Q, L) ω).1 • pauliMatrix (stepR x D s (c, Q, L) ω).2.1 =
      ((Om D s).card : ℂ) • (c • applySuper (lindbladAdj (ext x)) (pauliMatrix Q)) := by
  classical
  have hℓ : 0 < L.length := List.length_pos_of_ne_nil hL
  let G : ℕ → Op (Qubits n) := fun pos =>
    if h : pos < L.length then ((8 * 2 ^ D.BG * 2 ^ D.BG' : ℕ) : ℂ) • ∑ u ∈ Finset.range (D.N (L.get ⟨pos, h⟩)),
      (pTerm D (L.get ⟨pos, h⟩) u : ℂ) • stepVal x D s c Q L pos (some u) else 0
  have hinner : ∀ r, ∑ m ∈ Finset.range 8, ∑ cc ∈ Finset.range (2 ^ D.BG), ∑ u' ∈ Finset.range (2 ^ D.BG'),
      (stepR x D s (c, Q, L) (r, m, cc, u')).1 • pauliMatrix (stepR x D s (c, Q, L) (r, m, cc, u')).2.1 =
      G (r % L.length) := by
    intro r
    have hp : r % L.length < L.length := Nat.mod_lt _ hℓ
    simp only [stepR_val x D s c Q L hL]
    have hs := sum_pick D (L.get ⟨_, hp⟩) (hN _) (hB _) (hB' _) (hcell _)
      (fun o => stepVal x D s c Q L (r % L.length) o) (by simp [stepVal])
    beta_reduce at hs
    rw [hs]
    simp only [G, dif_pos hp]
  unfold Om
  rw [Finset.sum_product]
  simp only [Finset.sum_product]
  rw [Finset.sum_congr rfl (fun r _ => hinner r), sum_site (D.bs s) L.length hℓ G]
  -- the per-pair value
  let H : Idx n k → Op (Qubits n) := fun bb =>
    (c * x bb * adjTermCoeff bb.1 Q / ((L.toFinset ∩ pairSupport bb.1).card : ℂ)) •
      pauliMatrix (adjTermPauli bb.1 Q)
  have hpos : ∀ pos (h : pos < L.length), ((siteCnt (D.bs s) L.length pos : ℝ) / 2 ^ (D.bs s) : ℂ) • G pos =
      ((8 * 2 ^ D.BG * 2 ^ D.BG' : ℕ) : ℂ) • ∑ u ∈ Finset.range (D.N (L.get ⟨pos, h⟩)), H (D.e (L.get ⟨pos, h⟩) u) := by
    intro pos h
    simp only [G, dif_pos h]
    rw [smul_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_range] at hu
    simp only [stepVal, dif_pos h, H, smul_smul]
    congr 1
    have hsc : (1 : ℝ) ≤ siteCnt (D.bs s) L.length pos := by
      have : pos ∈ (Finset.range (2 ^ D.bs s)).filter (fun v => v % L.length = pos) := by
        rw [Finset.mem_filter, Finset.mem_range]; exact ⟨lt_of_lt_of_le h hb2, Nat.mod_eq_of_lt h⟩
      exact_mod_cast Finset.card_pos.2 ⟨pos, this⟩
    have hpt : 0 < pTerm D (L.get ⟨pos, h⟩) u := by
      unfold pTerm; rw [if_pos hu]; positivity
    have hcard : ((L.toFinset ∩ pairSupport (D.e (L.get ⟨pos, h⟩) u).1).card : ℂ) ≠ 0 := by
      have : 0 < (L.toFinset ∩ pairSupport (D.e (L.get ⟨pos, h⟩) u).1).card :=
        Finset.card_pos.2 ⟨L.get ⟨pos, h⟩, Finset.mem_inter.2 ⟨List.mem_toFinset.2 (List.get_mem _ _),
          he _ u hu⟩⟩
      exact_mod_cast this.ne'
    have h2 : (2 : ℂ) ^ D.bs s ≠ 0 := pow_ne_zero _ (by norm_num)
    have hs0 : ((siteCnt (D.bs s) L.length pos : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (siteCnt (D.bs s) L.length pos : ℝ) ≠ 0 by linarith)
    have hp0 : ((pTerm D (L.get ⟨pos, h⟩) u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpt.ne'
    have hs0' : ((siteCnt (D.bs s) L.length pos : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (siteCnt (D.bs s) L.length pos) ≠ 0 by
        intro h0; rw [h0] at hsc; norm_num at hsc)
    simp only [piSite]
    push_cast
    field_simp
  -- reindex terms
  have hterms : ∀ (j : Fin n), ∑ u ∈ Finset.range (D.N j), H (D.e j u) =
      ∑ bb ∈ Finset.univ.filter (fun bb : Idx n k => j ∈ pairSupport bb.1), H bb := by
    intro j
    apply Finset.sum_nbij (fun u => D.e j u)
    · intro u hu
      have hu' : u < D.N j := by simpa using hu
      simp [he j u hu']
    · intro u hu u' hu' h
      exact hinj j u u' (by simpa using hu) (by simpa using hu') h
    · intro bb hbb
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hbb
      obtain ⟨u, hu, rfl⟩ := hsurj j bb hbb
      exact ⟨u, by simpa using hu, rfl⟩
    · intro u _; rfl
  have hsum1 : ∑ pos ∈ Finset.range L.length,
      ((siteCnt (D.bs s) L.length pos : ℝ) / 2 ^ (D.bs s) : ℂ) • G pos =
      ((8 * 2 ^ D.BG * 2 ^ D.BG' : ℕ) : ℂ) • ∑ j ∈ L.toFinset,
        ∑ bb ∈ Finset.univ.filter (fun bb : Idx n k => j ∈ pairSupport bb.1), H bb := by
    let F : Fin n → Op (Qubits n) := fun j =>
      ∑ bb ∈ Finset.univ.filter (fun bb : Idx n k => j ∈ pairSupport bb.1), H bb
    have hK : ∀ pos ∈ Finset.range L.length,
        ((siteCnt (D.bs s) L.length pos : ℝ) / 2 ^ (D.bs s) : ℂ) • G pos =
        ((8 * 2 ^ D.BG * 2 ^ D.BG' : ℕ) : ℂ) • (if h : pos < L.length then F (L.get ⟨pos, h⟩) else 0) := by
      intro pos hp
      have h := Finset.mem_range.1 hp
      rw [hpos pos h, dif_pos h, hterms]
    rw [Finset.sum_congr rfl hK, ← Finset.smul_sum]
    congr 1
    rw [List.sum_toFinset _ hnd, ← Finset.sum_fin_eq_sum_range (fun i => F (L.get i))]
    simp only [List.get_eq_getElem]
    rw [Fin.sum_univ_fun_getElem]
  rw [hsum1]
  have hswap : ∑ j ∈ L.toFinset, ∑ bb ∈ Finset.univ.filter (fun bb : Idx n k => j ∈ pairSupport bb.1), H bb =
      c • applySuper (lindbladAdj (ext x)) (pauliMatrix Q) := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun bb => L.toFinset ∩ pairSupport bb.1)
      (by intro j bb; simp [Finset.mem_inter, and_comm])]
    rw [applySuper_adj, Finset.smul_sum]
    refine Finset.sum_congr rfl fun bb _ => ?_
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    simp only [H, smul_smul]
    by_cases hd : Disjoint L.toFinset (pairSupport bb.1)
    · rw [adjTermCoeff_disjoint _ _ (Finset.disjoint_of_subset_left hQ hd)]; simp
    · have hcard : ((L.toFinset ∩ pairSupport bb.1).card : ℂ) ≠ 0 := by
        have : 0 < (L.toFinset ∩ pairSupport bb.1).card := by
          obtain ⟨i, hiA, hib⟩ := Finset.not_disjoint_iff.1 hd
          exact Finset.card_pos.2 ⟨i, Finset.mem_inter.2 ⟨hiA, hib⟩⟩
        exact_mod_cast this.ne'
      congr 1
      field_simp
  rw [hswap, smul_smul]
  congr 1
  simp only [Om, Finset.card_product, Finset.card_range]
  push_cast; ring
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt newSites_nodup newSites_length applySuper_finsum c0 Q0 sitesL eell_avg)
variable {n k : ℕ}
lemma stepR_good (x : Idx n k → ℂ) (D : Tables n k) (s : ℕ) (σ : ℂ × Pauli n × List (Fin n))
    (ω : ℕ × ℕ × ℕ × ℕ) (h : GoodSt σ) (hk : ∀ b : Idx n k, (pairSupport b.1).card ≤ k) :
    GoodSt (stepR x D s σ ω) ∧ (stepR x D s σ ω).2.2.length ≤ σ.2.2.length + k := by
  obtain ⟨c, Q, L⟩ := σ
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  have hl : ¬ L.length = 0 := by simpa using h1
  unfold stepR
  simp only [hl, dif_neg, not_false_eq_true]
  rcases pickTerm D _ ω.2.1 ω.2.2.1 ω.2.2.2 with _ | u
  · exact ⟨⟨h1, h2, h3⟩, by simp⟩
  · simp only
    set b := D.e (L.get ⟨ω.1 % L.length, _⟩) u
    refine ⟨⟨by simp [h1], ?_, ?_⟩, ?_⟩
    · refine List.Nodup.append h2 (newSites_nodup L b) ?_
      intro a ha hb'
      simp [newSites] at hb'
      exact hb'.2 ha
    · intro i hi
      have := support_adjTermPauli b.1 Q hi
      rw [List.toFinset_append, Finset.mem_union]
      rcases Finset.mem_union.1 this with h | h
      · exact Or.inl (h3 h)
      · by_cases hiL : i ∈ L
        · exact Or.inl (List.mem_toFinset.2 hiL)
        · right; rw [List.mem_toFinset]; simp [newSites, h, hiL]
    · rw [List.length_append]
      have := (newSites_length L b).trans (hk b)
      omega
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt newSites_nodup newSites_length applySuper_finsum c0 Q0 sitesL eell_avg)
variable {n k : ℕ}
lemma sum_OmP_succ {M : Type*} [AddCommMonoid M] (D : Tables n k) (s ℓ : ℕ)
    (f : (Fin (ℓ + 1) → ℕ × ℕ × ℕ × ℕ) → M) :
    ∑ ω ∈ OmP D s (ℓ + 1), f ω = ∑ a ∈ Om D s, ∑ ω' ∈ OmP D (s + 1) ℓ, f (Fin.cons a ω') := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun p _ => Fin.cons p.1 p.2) (fun ω _ => (ω 0, Fin.tail ω)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [OmP, Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro i; refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hp.1
    · have := hp.2 j
      simp only [Fin.cons_succ, Fin.val_succ]
      rwa [show s + (j + 1) = s + 1 + j by ring]
  · intro ω hω
    simp only [OmP, Finset.mem_product, Fintype.mem_piFinset] at hω ⊢
    refine ⟨by simpa using hω 0, fun j => ?_⟩
    have := hω j.succ
    simp only [Fin.val_succ] at this
    simp only [Fin.tail]
    rwa [show s + 1 + j = s + (j + 1) by ring]
  · intro p _; simp
  · intro ω _; simp
  · intro p _; rfl
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt newSites_nodup newSites_length applySuper_finsum c0 Q0 sitesL eell_avg)
variable {n k : ℕ}
theorem path_expect (x : Idx n k → ℂ) (D : Tables n k) (hT : TabOK D)
    (hk : ∀ b : Idx n k, (pairSupport b.1).card ≤ k) :
    ∀ ℓ s (σ : ℂ × Pauli n × List (Fin n)), GoodSt σ → σ.2.2.length ≤ k + k * s →
      ∑ ω ∈ OmP D s ℓ, (pathC x D s ℓ ω σ).1 • pauliMatrix (pathC x D s ℓ ω σ).2.1 =
        ((cardP D s ℓ : ℕ) : ℂ) • (σ.1 • applySuper (lindbladAdj (ext x) ^ ℓ) (pauliMatrix σ.2.1)) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro s σ _ _
    simp only [OmP, pathC, cardP, Finset.range_zero, Finset.prod_empty, Nat.cast_one, one_smul, pow_zero]
    rw [Finset.sum_const]
    rw [Fintype.card_piFinset, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    congr 1
    ext i j
    simp only [applySuper, Matrix.one_apply, Prod.mk.injEq]
    simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  | succ ℓ ih =>
    intro s σ hg hlen
    rw [sum_OmP_succ]
    obtain ⟨c, Q, L⟩ := σ
    have hstep : ∀ a ∈ Om D s, ∑ ω' ∈ OmP D (s + 1) ℓ,
        (pathC x D s (ℓ + 1) (Fin.cons a ω') (c, Q, L)).1 •
          pauliMatrix (pathC x D s (ℓ + 1) (Fin.cons a ω') (c, Q, L)).2.1 =
        ((cardP D (s + 1) ℓ : ℕ) : ℂ) • applySuper (lindbladAdj (ext x) ^ ℓ)
          ((stepR x D s (c, Q, L) a).1 • pauliMatrix (stepR x D s (c, Q, L) a).2.1) := by
      intro a _
      obtain ⟨g1, g2⟩ := stepR_good x D s (c, Q, L) a hg hk
      simp only [pathC, Fin.cons_zero, Fin.tail_cons]
      rw [ih (s + 1) _ g1 (by simp only at hlen ⊢; nlinarith), applySuper_smul_right]
    rw [Finset.sum_congr rfl hstep, ← Finset.smul_sum, ← applySuper_finsum]
    obtain ⟨h1, h2, h3⟩ := hg
    simp only at h1 h2 h3 hlen
    have hlpos : 0 < L.length := List.length_pos_of_ne_nil h1
    have hb2 : L.length ≤ 2 ^ D.bs s := by have := hT.len_le s L.length hlpos hlen; omega
    rw [step_unbiased x D s c Q L h1 h2 h3 hb2 hT.N_le hT.BG_le hT.BG'_le
      hT.cell_lt hT.inj hT.mem hT.surj]
    rw [applySuper_smul_right, applySuper_smul_right,
      show lindbladAdj (ext x) ^ (ℓ + 1) = lindbladAdj (ext x) ^ ℓ * lindbladAdj (ext x) from pow_succ _ _,
      applySuper_mul]
    simp only [smul_smul]
    congr 1
    simp only [cardP]
    rw [Finset.prod_range_succ']
    push_cast
    simp only [add_zero]
    rw [Finset.prod_congr rfl (fun i _ => show ((Om D (s + 1 + i)).card : ℂ) = (Om D (s + (i + 1))).card by
      rw [show s + 1 + i = s + (i + 1) by ring])]
    ring
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt applySuper_finsum c0 Q0 sitesL eell_avg)
variable {n k : ℕ}
lemma st0_good (P : Pauli n × Pauli n) (hP0 : P.1 ≠ 0) (ρ : Pauli n) : GoodSt (st0 P ρ) := by
  have hS : (sitesL P).toFinset = pairSupport P := by simp [sitesL]
  have hR : restrict (pairSupport P) ρ ∈ paulisOn (pairSupport P) := mem_paulisOn_restrict _ _
  show sitesL P ≠ [] ∧ (sitesL P).Nodup ∧ support (Q0 P (restrict (pairSupport P) ρ)) ⊆ (sitesL P).toFinset
  refine ⟨?_, Finset.sort_nodup _ _, ?_⟩
  · intro h
    have : pairSupport P = ∅ := by rw [← hS, h]; rfl
    apply hP0
    funext i; by_contra hi
    have : i ∈ pairSupport P := Finset.mem_union_left _ (by simpa [support] using hi)
    simp_all
  · rw [hS]
    simp only [paulisOn, Finset.mem_filter, Finset.mem_univ, true_and] at hR
    exact pauliProd_mem _ _ _ (pauliProd_mem _ _ _ Finset.subset_union_right hR) Finset.subset_union_left
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt applySuper_finsum c0 Q0 sitesL eell_avg)
variable {n k : ℕ}
lemma st0_len (P : Pauli n × Pauli n) (ρ : Pauli n) : (st0 P ρ).2.2.length = (pairSupport P).card := by
  simp [st0, sitesL]
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt applySuper_finsum c0 Q0 sitesL eell_avg)
variable {n k : ℕ}
theorem level_expect (x : Idx n k → ℂ) (D : Tables n k) (hT : TabOK D)
    (hk : ∀ b : Idx n k, (pairSupport b.1).card ≤ k) (t : ℝ)
    (P : Pauli n × Pauli n) (hP0 : P.1 ≠ 0) (hP : (pairSupport P).card ≤ k) (ℓ : ℕ) :
    ∑ ρ : Pauli n, ∑ ω ∈ OmP D 0 ℓ, lval x D t P ℓ ρ ω =
      ((4 ^ n * cardP D 0 ℓ : ℕ) : ℂ) * (((t : ℂ) ^ ℓ / (ℓ.factorial : ℂ)) * Eell ℓ (ext x) P) := by
  classical
  simp only [lval]
  simp_rw [← Finset.mul_sum]
  have hpath : ∀ ρ : Pauli n, ∑ ω ∈ OmP D 0 ℓ,
      (pathC x D 0 ℓ ω (st0 P ρ)).1 *
        ntr (pauliMatrix (pathC x D 0 ℓ ω (st0 P ρ)).2.1 * pauliMatrix (restrict (pairSupport P) ρ)) =
      ((cardP D 0 ℓ : ℕ) : ℂ) * ntr (applySuper (lindbladAdj (ext x) ^ ℓ)
        (c0 P (restrict (pairSupport P) ρ) • pauliMatrix (Q0 P (restrict (pairSupport P) ρ))) *
          pauliMatrix (restrict (pairSupport P) ρ)) := by
    intro ρ
    have h := path_expect x D hT hk ℓ 0 (st0 P ρ) (st0_good P hP0 ρ) (by rw [st0_len]; omega)
    have h2 := congrArg (fun X => ntr (X * pauliMatrix (restrict (pairSupport P) ρ))) h
    have lin : ∀ (s : Finset (Fin ℓ → ℕ × ℕ × ℕ × ℕ)) (c : (Fin ℓ → ℕ × ℕ × ℕ × ℕ) → ℂ)
        (X : (Fin ℓ → ℕ × ℕ × ℕ × ℕ) → Op (Qubits n)) (Y : Op (Qubits n)),
        ntr ((∑ ω ∈ s, c ω • X ω) * Y) = ∑ ω ∈ s, c ω * ntr (X ω * Y) := by
      intro s c X Y
      simp only [ntr, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ => by ring
    simp only [lin] at h2
    rw [h2]
    simp only [ntr, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, applySuper_smul_right, st0]
    ring
  rw [Finset.sum_congr rfl (fun ρ _ => hpath ρ), ← Finset.mul_sum]
  rw [sum_restrict (pairSupport P) (fun R => ntr (applySuper (lindbladAdj (ext x) ^ ℓ)
    (c0 P R • pauliMatrix (Q0 P R)) * pauliMatrix R))]
  rw [eell_avg]
  have hcard : (pairSupport P).card ≤ n := by
    calc (pairSupport P).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  have h4 : (4 : ℂ) ^ (n - (pairSupport P).card) * 4 ^ (pairSupport P).card = 4 ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hcard]
  have h4' : (4 : ℂ) ^ (pairSupport P).card ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  field_simp
  rw [← h4]; ring
end LindbladStructLearn.Mach.U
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
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn Matrix LindbladStructLearn.AAux
variable {n : ℕ}
lemma applySuper_leftRight (a b y : Op (Qubits n)) : applySuper (leftRight a b) y = a * y * b := by
  funext i j
  simp only [applySuper, leftRight, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)); ring
end LindbladStructLearn.CPT

namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt c0 Q0 sitesL)
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (x : Idx n k → ℂ) (D : Tables n k) (hT : TabOK D)
    (hk : ∀ b : Idx n k, (pairSupport b.1).card ≤ k) (t : ℝ)
    (P : Pauli n × Pauli n) (hP0 : P.1 ≠ 0) (hP : (pairSupport P).card ≤ k) (ℓ : ℕ),
    ∑ ρ : Pauli n, ∑ ω ∈ OmP D 0 ℓ, lval x D t P ℓ ρ ω =
      ((4 ^ n * cardP D 0 ℓ : ℕ) : ℂ) * (((t : ℂ) ^ ℓ / (ℓ.factorial : ℂ)) * Eell ℓ (ext x) P) :=
  @LindbladStructLearn.Mach.U.level_expect
end LindbladStructLearn.Mach.U
