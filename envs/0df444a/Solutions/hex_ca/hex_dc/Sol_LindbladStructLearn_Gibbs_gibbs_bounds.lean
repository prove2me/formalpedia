-- Prove2me | solution 1 for LindbladStructLearn.Gibbs.gibbs_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:42:48.270186+00:00
-- url     : https://prove2.me/submissions/c4d50962-42bb-4739-995a-bbac7ab2831b

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Theorems.hex_96.hex_62.Thm_LindbladStructLearn_Mach_A1_tail

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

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
lemma tens_trace {n : ℕ} (a : Fin n → Op Bool) :
    (tens a).trace = ∏ i, (a i).trace := by
  simp only [Matrix.trace, Matrix.diag, tens]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma ntr_tens {n : ℕ} (a : Fin n → Op Bool) :
    ntr (tens a) = ∏ i, (a i).trace / 2 := by
  rw [ntr, tens_trace, Finset.prod_div_distrib]
  simp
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
lemma onePauli_zero : onePauli 0 = 1 := by
  ext x y; cases x <;> cases y <;> simp [onePauli]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma trace_onePauli_mul (a c : Fin 4) :
    (onePauli a * onePauli c).trace = if a = c then 2 else 0 := by
  fin_cases a <;> fin_cases c <;>
    simp [onePauli, Matrix.trace, Matrix.mul_apply] <;> norm_num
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
lemma Runs.mono {st : Stmt2} {s : MState} {Q Q' : MState → Prop} {c c' : ℕ} (h : Runs st s Q c)
    (hQ : ∀ s', Q s' → Q' s') (hc : c ≤ c') : Runs st s Q' c' := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', m, he, hm.trans hc, hQ s' hq⟩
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
lemma FrP.mono {s t : MState} {S S' : Set ℕ} (h : FrP s t S) (hS : S ⊆ S') : FrP s t S' :=
  ⟨h.intMem, h.mem, h.regs, fun q hq => h.ptrs q (fun h' => hq (hS h')), h.output, h.durations⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliMatrix_zero : pauliMatrix (0 : Pauli n) = 1 := by
  rw [pauliMatrix_eq_tens]
  simp only [Pi.zero_apply, onePauli_zero]
  ext x y
  simp only [tens, Matrix.one_apply]
  rw [Finset.prod_boole]
  simp [funext_iff]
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
lemma norm_letterPhase (a b : Fin 4) : ‖letterPhase a b‖ = 1 := by
  fin_cases a <;> fin_cases b <;> simp [letterPhase]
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
lemma norm_pauliPhase (P Q : Pauli n) : ‖pauliPhase P Q‖ = 1 := by
  rw [pauliPhase, norm_prod]; simp [norm_letterPhase]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma ntr_pauli_eq' (Q R : Pauli n) : ntr (pauliMatrix Q * pauliMatrix R) = if Q = R then 1 else 0 := by
  rw [pauliMatrix_eq_tens, pauliMatrix_eq_tens, tens_mul, ntr_tens]
  simp only [trace_onePauli_mul]
  by_cases h : Q = R
  · rw [if_pos h]; subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, Q i ≠ R i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi]; simp)
end LindbladStructLearn.Supplement.H513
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
lemma PB.smul {X : Op (Qubits n)} {m : ℕ} {B : ℝ} (h : PB X m B) (a : ℂ) : PB (a • X) m (‖a‖ * B) := by
  obtain ⟨c, hX, hb, hs⟩ := h
  refine ⟨fun R => a * c R, ?_, ?_, ?_⟩
  · rw [hX, Finset.smul_sum]; simp [smul_smul]
  · simp only [norm_mul]; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  · intro R hR; exact hs R (right_ne_zero_of_mul hR)
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma pauliProd_comm (P Q : Pauli n) : pauliProd P Q = pauliProd Q P := by
  funext i; simp [pauliProd, letterMul_comm]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma pauliPhase_comm_of_disjoint (P R : Pauli n) (h : Disjoint (support P) (support R)) :
    pauliPhase P R = pauliPhase R P := by
  unfold pauliPhase
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hP : P i = 0
  · rw [hP, letterPhase_zero_left, letterPhase_zero_right]
  · have hR : R i = 0 := by
      by_contra hR
      exact Finset.disjoint_left.1 h ((mem_support_iff _ _).2 hP) ((mem_support_iff _ _).2 hR)
    rw [hR, letterPhase_zero_left, letterPhase_zero_right]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma ntr_sum' {ι : Type*} (s : Finset ι) (f : ι → Op (Qubits n)) : ntr (∑ i ∈ s, f i) = ∑ i ∈ s, ntr (f i) := by
  unfold ntr; rw [Matrix.trace_sum, Finset.sum_div]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma comp_subset (X : Finset V) (q : V) : comp adj X q ⊆ X := Finset.filter_subset _ _
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma mem_comp_root {X : Finset V} {q : V} (hq : q ∈ X) : q ∈ comp adj X q := by
  simp only [comp, Finset.mem_filter]
  exact ⟨hq, fun Y _ hY _ => hY⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma comp_subset_of {X Y : Finset V} {q : V} (hY : Y ⊆ X) (hqY : q ∈ Y)
    (hs : Sep adj Y (X \ Y)) : comp adj X q ⊆ Y := by
  intro i hi
  simp only [comp, Finset.mem_filter] at hi
  exact hi.2 Y (Finset.mem_powerset.2 hY) hqY hs
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma comp_sep (X : Finset V) (q : V) : Sep adj (comp adj X q) (X \ comp adj X q) := by
  intro a ha b hb
  simp only [comp, Finset.mem_filter, Finset.mem_sdiff, not_and, not_forall] at ha hb
  obtain ⟨hbX, hb⟩ := hb
  obtain ⟨Y, hY, hqY, hsY, hbY⟩ := hb hbX
  exact hsY a (ha.2 Y hY hqY hsY) b (Finset.mem_sdiff.2 ⟨hbX, hbY⟩)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma comp_conn {X : Finset V} {q : V} (hq : q ∈ X) : Conn adj (comp adj X q) q := by
  refine ⟨mem_comp_root hq, fun Y hY hqY hs => ?_⟩
  refine le_antisymm hY (comp_subset_of (hY.trans (comp_subset X q)) hqY ?_)
  intro a ha b hb
  rw [Finset.mem_sdiff] at hb
  by_cases hbc : b ∈ comp adj X q
  · exact hs a ha b (Finset.mem_sdiff.2 ⟨hbc, hb.2⟩)
  · exact comp_sep X q a (hY ha) b (Finset.mem_sdiff.2 ⟨hb.1, hbc⟩)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma comp_union {C U : Finset V} {q : V} (hC : Conn adj C q) (hd : Disjoint C U)
    (hs : Sep adj C U) : comp adj (C ∪ U) q = C := by
  have h1 : comp adj (C ∪ U) q ⊆ C := by
    refine comp_subset_of Finset.subset_union_left hC.1 ?_
    intro a ha b hb
    rw [Finset.union_sdiff_left] at hb
    exact hs a ha b (Finset.mem_sdiff.1 hb).1
  refine hC.2 _ h1 (mem_comp_root (Finset.mem_union_left _ hC.1)) ?_
  intro a ha b hb
  rw [Finset.mem_sdiff] at hb
  exact comp_sep (C ∪ U) q a ha b (Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hb.1, hb.2⟩)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma sep_mono {A B A' B' : Finset V} (h : Sep adj A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    Sep adj A' B' := fun a ha b hb => h a (hA ha) b (hB hb)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma sub_compl_nbhd {C T U : Finset V} :
    U ⊆ T \ nbhd adj C T ↔ U ⊆ T ∧ Disjoint C U ∧ Sep adj C U := by
  constructor
  · intro h
    refine ⟨h.trans Finset.sdiff_subset, Finset.disjoint_left.2 fun a ha haU => ?_,
      fun a ha b hb hab => ?_⟩
    · have := Finset.mem_sdiff.1 (h haU)
      exact this.2 (Finset.mem_filter.2 ⟨this.1, Or.inl ha⟩)
    · have := Finset.mem_sdiff.1 (h hb)
      exact this.2 (Finset.mem_filter.2 ⟨this.1, Or.inr ⟨a, ha, hab⟩⟩)
  · rintro ⟨hU, hd, hs⟩ b hb
    refine Finset.mem_sdiff.2 ⟨hU hb, fun hn => ?_⟩
    rcases (Finset.mem_filter.1 hn).2 with h | ⟨a, ha, hab⟩
    · exact Finset.disjoint_left.1 hd h hb
    · exact hs a ha b hb hab
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma sum_decomp {M : Type*} [AddCommMonoid M] (T : Finset V) (q : V) (f : Finset V → M) :
    ∑ X ∈ T.powerset.filter (fun X => q ∈ X), f X =
      ∑ C ∈ T.powerset.filter (fun C => Conn adj C q),
        ∑ U ∈ (T \ nbhd adj C T).powerset, f (C ∪ U) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun X => comp adj X q)
    (t := T.powerset.filter (fun C => Conn adj C q))]
  · refine Finset.sum_congr rfl fun C hC => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hC
    symm
    refine Finset.sum_nbij' (fun U => C ∪ U) (fun X => X \ C) ?_ ?_ ?_ ?_ ?_
    · intro U hU
      rw [Finset.mem_powerset, sub_compl_nbhd] at hU
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨⟨Finset.union_subset hC.1 hU.1, Finset.mem_union_left _ hC.2.1⟩,
        comp_union hC.2 hU.2.1 hU.2.2⟩
    · intro X hX
      simp only [Finset.mem_filter, Finset.mem_powerset] at hX
      obtain ⟨⟨hXT, hqX⟩, hcomp⟩ := hX
      rw [Finset.mem_powerset, sub_compl_nbhd]
      refine ⟨Finset.sdiff_subset.trans hXT, Finset.disjoint_sdiff, ?_⟩
      rw [← hcomp]; exact comp_sep X q
    · intro U hU
      rw [Finset.mem_powerset, sub_compl_nbhd] at hU
      exact Finset.union_sdiff_cancel_left hU.2.1
    · intro X hX
      simp only [Finset.mem_filter, Finset.mem_powerset] at hX
      rw [← hX.2]
      exact Finset.union_sdiff_of_subset (comp_subset X q)
    · intro U _; rfl
  · intro X hX
    simp only [Finset.mem_filter, Finset.mem_powerset] at hX ⊢
    exact ⟨(comp_subset X q).trans hX.1, comp_conn hX.2⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma card_nbhd_le (Δ : ℕ) {C T : Finset V} (hdeg : ∀ i ∈ C, ((T.filter (adj i)).erase i).card ≤ Δ) :
    (nbhd adj C T \ C).card ≤ Δ * C.card := by
  have hsub : nbhd adj C T \ C ⊆ C.biUnion (fun i => (T.filter (adj i)).erase i) := by
    intro j hj
    rw [Finset.mem_sdiff] at hj
    rcases (Finset.mem_filter.1 hj.1).2 with h | ⟨a, ha, hab⟩
    · exact absurd h hj.2
    · refine Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_erase.2 ⟨?_, ?_⟩⟩
      · rintro rfl; exact hj.2 ha
      · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj.1).1, hab⟩
  calc (nbhd adj C T \ C).card ≤ (C.biUnion (fun i => (T.filter (adj i)).erase i)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ C, ((T.filter (adj i)).erase i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ C, Δ := Finset.sum_le_sum hdeg
    _ = Δ * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma nbhd_eq_union (C T : Finset V) (hC : C ⊆ T) : nbhd adj C T = C ∪ (nbhd adj C T \ C) := by
  rw [Finset.union_sdiff_of_subset]
  intro i hi; exact Finset.mem_filter.2 ⟨hC hi, Or.inl hi⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma percolation (T : Finset V) {q : V} (hq : q ∈ T) (p : ℝ) :
    ∑ C ∈ T.powerset.filter (fun C => Conn adj C q),
      p ^ C.card * (1 - p) ^ (nbhd adj C T \ C).card = p := by
  have hall : ∀ R : Finset V, ∑ U ∈ R.powerset, p ^ U.card * (1 - p) ^ (R \ U).card = 1 := by
    intro R
    have := Finset.sum_pow_mul_eq_add_pow p (1 - p) R
    rw [show p + (1 - p) = 1 by ring, one_pow] at this
    refine Eq.trans ?_ this
    refine Finset.sum_congr rfl fun U hU => ?_
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hU)]
  have key := sum_decomp (adj := adj) T q (fun X => p ^ X.card * (1 - p) ^ (T \ X).card)
  have lhs : ∑ X ∈ T.powerset.filter (fun X => q ∈ X), p ^ X.card * (1 - p) ^ (T \ X).card = p := by
    have h1 := hall (T.erase q)
    have : ∑ X ∈ T.powerset.filter (fun X => q ∈ X), p ^ X.card * (1 - p) ^ (T \ X).card =
        ∑ U ∈ (T.erase q).powerset, p * (p ^ U.card * (1 - p) ^ ((T.erase q) \ U).card) := by
      symm
      refine Finset.sum_nbij' (fun U => insert q U) (fun X => X.erase q) ?_ ?_ ?_ ?_ ?_
      · intro U hU
        simp only [Finset.mem_powerset, Finset.mem_filter] at hU ⊢
        exact ⟨Finset.insert_subset hq (hU.trans (Finset.erase_subset _ _)), Finset.mem_insert_self _ _⟩
      · intro X hX
        simp only [Finset.mem_powerset, Finset.mem_filter] at hX ⊢
        exact Finset.erase_subset_erase _ hX.1
      · intro U hU
        simp only [Finset.mem_powerset] at hU
        exact Finset.erase_insert (fun h => by simpa using hU h)
      · intro X hX
        simp only [Finset.mem_powerset, Finset.mem_filter] at hX
        exact Finset.insert_erase hX.2
      · intro U hU
        simp only [Finset.mem_powerset] at hU
        have hqU : q ∉ U := fun h => by simpa using hU h
        rw [Finset.card_insert_of_notMem hqU, pow_succ]
        have : T \ insert q U = T.erase q \ U := by
          ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [this]; ring
    rw [this, ← Finset.mul_sum, h1, mul_one]
  rw [lhs] at key
  refine Eq.trans ?_ key.symm
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hC
  have hrest := hall (T \ nbhd adj C T)
  refine Eq.trans (b := (p ^ C.card * (1 - p) ^ (nbhd adj C T \ C).card) *
    ∑ U ∈ (T \ nbhd adj C T).powerset, p ^ U.card * (1 - p) ^ ((T \ nbhd adj C T) \ U).card)
    (by rw [hrest, mul_one]) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [Finset.mem_powerset, sub_compl_nbhd] at hU
  rw [Finset.card_union_of_disjoint hU.2.1, pow_add]
  have hCN : C ⊆ nbhd adj C T := fun i hi => Finset.mem_filter.2 ⟨hC.1 hi, Or.inl hi⟩
  have e : (T \ (C ∪ U)).card = (nbhd adj C T \ C).card + ((T \ nbhd adj C T) \ U).card := by
    have hU' : U ⊆ T \ nbhd adj C T := sub_compl_nbhd.2 hU
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxT, hx⟩
        push Not at hx
        by_cases hxN : x ∈ nbhd adj C T
        · exact Or.inl ⟨hxN, hx.1⟩
        · exact Or.inr ⟨⟨hxT, hxN⟩, hx.2⟩
      · rintro (⟨hxN, hxC⟩ | ⟨⟨hxT, hxN⟩, hxU⟩)
        · refine ⟨(Finset.mem_filter.1 hxN).1, ?_⟩
          rintro (h | h)
          · exact hxC h
          · exact (Finset.mem_sdiff.1 (hU' h)).2 hxN
        · refine ⟨hxT, ?_⟩
          rintro (h | h)
          · exact hxN (hCN h)
          · exact hxU h
    · rw [Finset.disjoint_left]
      intro x hx hx'
      exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hx').1).2 (Finset.mem_sdiff.1 hx).1
  rw [e, pow_add]; ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma Wt_insert (Z : Finset V → ℂ) {a : V} {X : Finset V} (ha : a ∉ X) :
    Wt Z (insert a X) = Wt (fun Y => Z (insert a Y)) X - Wt Z X := by
  unfold Wt
  rw [Finset.sum_powerset_insert ha, sub_eq_neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun Y hY => ?_
    have hY' := Finset.mem_powerset.1 hY
    have : insert a X \ Y = insert a (X \ Y) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩; · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · subst h; exact ⟨Or.inl rfl, fun h => ha (hY' h)⟩
        · exact ⟨Or.inr h1, h2⟩
    rw [this, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_sdiff.1 h).1), pow_succ]
    ring
  · refine Finset.sum_congr rfl fun Y hY => ?_
    have hY' := Finset.mem_powerset.1 hY
    have : insert a X \ insert a Y = X \ Y := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (Or.inl h1) h2
        · exact ⟨h1, fun h => h2 (Or.inr h)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Or.inr h1, ?_⟩
        rintro (h | h)
        · subst h; exact ha h1
        · exact h2 h
    rw [this]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma moebius (T : Finset V) : ∀ Z : Finset V → ℂ, ∑ X ∈ T.powerset, Wt Z X = Z T := by
  induction T using Finset.induction_on with
  | empty => intro Z; simp [Wt]
  | insert a T ha ih =>
    intro Z
    rw [Finset.sum_powerset_insert ha]
    have h2 : ∑ X ∈ T.powerset, Wt Z (insert a X) =
        ∑ X ∈ T.powerset, (Wt (fun Y => Z (insert a Y)) X - Wt Z X) := by
      refine Finset.sum_congr rfl fun X hX => ?_
      exact Wt_insert Z (fun h => ha (Finset.mem_powerset.1 hX h))
    rw [h2, Finset.sum_sub_distrib, ih Z, ih (fun Y => Z (insert a Y))]
    ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma sum_powerset_union {M : Type*} [AddCommMonoid M] {A B : Finset V} (hd : Disjoint A B)
    (g : Finset V → M) :
    ∑ Y ∈ (A ∪ B).powerset, g Y = ∑ Y1 ∈ A.powerset, ∑ Y2 ∈ B.powerset, g (Y1 ∪ Y2) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => p.1 ∪ p.2) (fun Y => (Y ∩ A, Y ∩ B)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
    exact Finset.union_subset_union hp.1 hp.2
  · intro Y hY
    simp only [Finset.mem_product, Finset.mem_powerset] at hY ⊢
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    have h1 : (p.1 ∪ p.2) ∩ A = p.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hp.1]
      have : p.2 ∩ A = ∅ := Finset.disjoint_iff_inter_eq_empty.1
        ((hd.symm.mono_left hp.2))
      rw [this, Finset.union_empty]
    have h2 : (p.1 ∪ p.2) ∩ B = p.2 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hp.2]
      have : p.1 ∩ B = ∅ := Finset.disjoint_iff_inter_eq_empty.1 (hd.mono_left hp.1)
      rw [this, Finset.empty_union]
    simp [h1, h2]
  · intro Y hY
    simp only [Finset.mem_powerset] at hY
    simp only
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hY]
  · intro p _; rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma Wt_mul {Z : Finset V → ℂ} (hZ : Mult adj Z) {A B : Finset V} (hd : Disjoint A B)
    (hs : Sep adj A B) : Wt Z (A ∪ B) = Wt Z A * Wt Z B := by
  unfold Wt
  rw [sum_powerset_union hd, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun Y1 hY1 => Finset.sum_congr rfl fun Y2 hY2 => ?_
  rw [Finset.mem_powerset] at hY1 hY2
  have hd' : Disjoint (A \ Y1) (B \ Y2) := hd.mono Finset.sdiff_subset Finset.sdiff_subset
  have e : (A ∪ B) \ (Y1 ∪ Y2) = (A \ Y1) ∪ (B \ Y2) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨h1, fun h => h2 (Or.inl h)⟩
      · exact Or.inr ⟨h1, fun h => h2 (Or.inr h)⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨Or.inl h1, ?_⟩
        rintro (h | h)
        · exact h2 h
        · exact Finset.disjoint_left.1 hd h1 (hY2 h)
      · refine ⟨Or.inr h1, ?_⟩
        rintro (h | h)
        · exact Finset.disjoint_left.1 hd (hY1 h) h1
        · exact h2 h
  rw [e, Finset.card_union_of_disjoint hd', pow_add,
    hZ Y1 Y2 (hd.mono hY1 hY2) (sep_mono hs hY1 hY2)]
  ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma cluster_rec {Z : Finset V → ℂ} (hZ : Mult adj Z) (T : Finset V) (q : V) :
    Z T = Z (T.erase q) + ∑ C ∈ T.powerset.filter (fun C => Conn adj C q),
      Wt Z C * Z (T \ nbhd adj C T) := by
  rw [← moebius T Z, ← Finset.sum_filter_add_sum_filter_not T.powerset (fun X => q ∈ X), add_comm]
  congr 1
  · rw [← moebius (T.erase q) Z]
    congr 1
    ext X; simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨h1, h2⟩ x hx => Finset.mem_erase.2 ⟨fun e => h2 (e ▸ hx), h1 hx⟩,
      fun h => ⟨h.trans (Finset.erase_subset _ _), fun hq => (Finset.mem_erase.1 (h hq)).1 rfl⟩⟩
  · rw [sum_decomp (adj := adj)]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [← moebius (T \ nbhd adj C T) Z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    rw [Finset.mem_powerset, sub_compl_nbhd] at hU
    exact Wt_mul hZ hU.2.1 hU.2.2
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma one_sub_inv_pow_ge (Δ : ℕ) : Real.exp (-1) ≤ (1 - 1 / ((Δ : ℝ) + 1)) ^ Δ := by
  rcases Nat.eq_zero_or_pos Δ with h | h
  · subst h; simp [Real.exp_le_one_iff]
  · have hΔ : (0 : ℝ) < Δ := by exact_mod_cast h
    set u : ℝ := 1 / Δ with hu
    have hu0 : 0 < u := by positivity
    have e : 1 - 1 / ((Δ : ℝ) + 1) = 1 / (1 + u) := by rw [hu]; field_simp; ring
    have h1 : 1 + u ≤ Real.exp u := by have := Real.add_one_le_exp u; linarith
    have h2 : 1 / Real.exp u ≤ 1 / (1 + u) := one_div_le_one_div_of_le (by positivity) h1
    rw [e]
    calc Real.exp (-1) = (1 / Real.exp u) ^ Δ := by
          rw [one_div, ← Real.exp_neg, ← Real.exp_nat_mul, hu]; congr 1; field_simp
      _ ≤ (1 / (1 + u)) ^ Δ := pow_le_pow_left₀ (by positivity) h2 Δ
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma one_add_inv_pow_le (Δ : ℕ) : (1 + 1 / ((Δ : ℝ) + 1)) ^ (Δ + 1) ≤ Real.exp 1 := by
  have h1 : 1 + 1 / ((Δ : ℝ) + 1) ≤ Real.exp (1 / ((Δ : ℝ) + 1)) := by
    have := Real.add_one_le_exp (1 / ((Δ : ℝ) + 1)); linarith
  calc (1 + 1 / ((Δ : ℝ) + 1)) ^ (Δ + 1) ≤ Real.exp (1 / ((Δ : ℝ) + 1)) ^ (Δ + 1) :=
        pow_le_pow_left₀ (by positivity) h1 _
    _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma ratio_chain (Z : Finset V → ℂ) (L : ℝ) (hL : 1 ≤ L) (R : Finset V)
    (hP : ∀ T ⊆ R, Z T ≠ 0 ∧ ∀ q ∈ T, ‖Z (T.erase q) / Z T‖ ≤ L) (A : Finset V) :
    ‖Z (R \ A) / Z R‖ ≤ L ^ (A ∩ R).card := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.sdiff_empty, Finset.empty_inter, Finset.card_empty, pow_zero]
    rw [div_self (hP R le_rfl).1, norm_one]
  | insert a A ha ih =>
    by_cases har : a ∈ R \ A
    · have e : R \ insert a A = (R \ A).erase a := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      have hc : (insert a A ∩ R).card = (A ∩ R).card + 1 := by
        rw [Finset.insert_inter_of_mem (Finset.mem_sdiff.1 har).1, Finset.card_insert_of_notMem]
        exact fun h => ha (Finset.mem_inter.1 h).1
      have hRA := hP (R \ A) Finset.sdiff_subset
      rw [e, hc, pow_succ]
      calc ‖Z ((R \ A).erase a) / Z R‖ = ‖Z ((R \ A).erase a) / Z (R \ A)‖ * ‖Z (R \ A) / Z R‖ := by
            rw [← norm_mul, div_mul_div_cancel₀ hRA.1]
        _ ≤ L * L ^ (A ∩ R).card := by
            gcongr
            exact hRA.2 a har
        _ = L ^ (A ∩ R).card * L := mul_comm _ _
    · have haR : a ∉ R := fun h => har (Finset.mem_sdiff.2 ⟨h, ha⟩)
      have e : R \ insert a A = R \ A := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Or.inr h)⟩
        · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rintro (h | h)
          · subst h; exact haR h1
          · exact h2 h
      have hc : insert a A ∩ R = A ∩ R := Finset.insert_inter_of_notMem haR
      rw [e, hc]; exact ih
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
theorem zero_free {Z : Finset V → ℂ} (hZm : Mult adj Z) (hZ0 : Z ∅ = 1) (S : Finset V) (Δ : ℕ)
    (hdeg : ∀ i ∈ S, ((S.filter (adj i)).erase i).card ≤ Δ) (y : ℝ) (hy0 : 0 ≤ y)
    (hy : y * Real.exp 2 * ((Δ : ℝ) + 2) ≤ 1)
    (hW : ∀ C ⊆ S, ∀ q, Conn adj C q → ‖Wt Z C‖ ≤ y ^ C.card) :
    ∀ T ⊆ S, Z T ≠ 0 ∧ ∀ q ∈ T, ‖Z (T.erase q) / Z T‖ ≤ ((Δ : ℝ) + 2) / ((Δ : ℝ) + 1) ∧
      ‖Z T / Z (T.erase q) - 1‖ ≤ 1 / ((Δ : ℝ) + 2) := by
  set L : ℝ := ((Δ : ℝ) + 2) / ((Δ : ℝ) + 1) with hLdef
  have hL1 : 1 ≤ L := by rw [hLdef, le_div_iff₀ (by positivity)]; linarith
  have hLe : L ^ (Δ + 1) ≤ Real.exp 1 := by
    have : L = 1 + 1 / ((Δ : ℝ) + 1) := by rw [hLdef]; field_simp; ring
    rw [this]; exact one_add_inv_pow_le Δ
  set p : ℝ := 1 / ((Δ : ℝ) + 1) with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one (by positivity)]; linarith
  set x : ℝ := y * L ^ (Δ + 1) with hx
  have hx0 : 0 ≤ x := by positivity
  set κ : ℝ := ((Δ : ℝ) + 1) / ((Δ : ℝ) + 2) with hκ
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one (by positivity)]; linarith
  have hκ0 : 0 ≤ κ := by positivity
  have hxκ : x ≤ κ * (p * (1 - p) ^ Δ) := by
    have h1 := one_sub_inv_pow_ge Δ
    have hyb : y ≤ 1 / (Real.exp 2 * ((Δ : ℝ) + 2)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc x ≤ y * Real.exp 1 := by rw [hx]; gcongr
      _ ≤ 1 / (Real.exp 2 * ((Δ : ℝ) + 2)) * Real.exp 1 := by gcongr
      _ = κ * p * Real.exp (-1) := by
          rw [hκ, hp, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, Real.exp_neg]
          field_simp
      _ ≤ κ * (p * (1 - p) ^ Δ) := by rw [← mul_assoc]; gcongr
  
  have step : ∀ T ⊆ S, ∀ q ∈ T,
      (∀ T' ⊆ T.erase q, Z T' ≠ 0 ∧ ∀ r ∈ T', ‖Z (T'.erase r) / Z T'‖ ≤ L) →
      ‖Z T / Z (T.erase q) - 1‖ ≤ 1 / ((Δ : ℝ) + 2) := by
    intro T hTS q hq hIH
    have hZq := (hIH _ le_rfl).1
    rw [cluster_rec hZm T q, add_div, div_self hZq, add_sub_cancel_left, Finset.sum_div]
    have hterm : ∀ C ∈ T.powerset.filter (fun C => Conn adj C q),
        ‖Wt Z C * Z (T \ nbhd adj C T) / Z (T.erase q)‖ ≤ κ * (p ^ C.card * (1 - p) ^ (nbhd adj C T \ C).card) := by
      intro C hC
      rw [Finset.mem_filter, Finset.mem_powerset] at hC
      have hCS : C ⊆ S := hC.1.trans hTS
      have hqC := hC.2.1
      have hcard1 : 1 ≤ C.card := Finset.card_pos.2 ⟨q, hqC⟩
      have hdegC : ∀ i ∈ C, ((T.filter (adj i)).erase i).card ≤ Δ := by
        intro i hi
        refine le_trans (Finset.card_le_card ?_) (hdeg i (hCS hi))
        exact Finset.erase_subset_erase _ (Finset.filter_subset_filter _ hTS)
      have hbd := card_nbhd_le (adj := adj) Δ hdegC
      have e1 : T \ nbhd adj C T = (T.erase q) \ nbhd adj C T := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2⟩; refine ⟨⟨?_, h1⟩, h2⟩; rintro rfl
          exact h2 (Finset.mem_filter.2 ⟨h1, Or.inl hqC⟩)
        · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
      have hchain := ratio_chain Z L hL1 (T.erase q) hIH (nbhd adj C T)
      have hcardN : (nbhd adj C T ∩ T.erase q).card ≤ (Δ + 1) * C.card := by
        calc (nbhd adj C T ∩ T.erase q).card ≤ (nbhd adj C T).card :=
              Finset.card_le_card Finset.inter_subset_left
          _ ≤ C.card + (nbhd adj C T \ C).card := by
              exact (congrArg Finset.card (nbhd_eq_union (adj := adj) C T hC.1)).le.trans (Finset.card_union_le _ _)
          _ ≤ (Δ + 1) * C.card := by nlinarith
      have hW' := hW C hCS q hC.2
      rw [mul_div_assoc, norm_mul, e1]
      calc ‖Wt Z C‖ * ‖Z ((T.erase q) \ nbhd adj C T) / Z (T.erase q)‖
          ≤ y ^ C.card * L ^ ((Δ + 1) * C.card) := by
            gcongr
            exact hchain.trans (pow_le_pow_right₀ hL1 hcardN)
        _ = x ^ C.card := by rw [hx, mul_pow, ← pow_mul]
        _ ≤ (κ * (p * (1 - p) ^ Δ)) ^ C.card := pow_le_pow_left₀ hx0 hxκ _
        _ = κ ^ C.card * (p ^ C.card * ((1 - p) ^ (Δ * C.card))) := by
            rw [mul_pow, mul_pow, ← pow_mul]
        _ ≤ κ * (p ^ C.card * (1 - p) ^ (nbhd adj C T \ C).card) := by
            have h1 : κ ^ C.card ≤ κ := pow_le_of_le_one hκ0 hκ1 (by omega)
            have h2 : (1 - p) ^ (Δ * C.card) ≤ (1 - p) ^ (nbhd adj C T \ C).card :=
              pow_le_pow_of_le_one (by linarith) (by linarith) hbd
            have h3 : 0 ≤ p ^ C.card := by positivity
            exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 h3) (by positivity) hκ0
    calc ‖∑ C ∈ T.powerset.filter (fun C => Conn adj C q),
          Wt Z C * Z (T \ nbhd adj C T) / Z (T.erase q)‖
        ≤ ∑ C ∈ T.powerset.filter (fun C => Conn adj C q),
          κ * (p ^ C.card * (1 - p) ^ (nbhd adj C T \ C).card) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = κ * p := by rw [← Finset.mul_sum, percolation (adj := adj) T hq p]
      _ = 1 / ((Δ : ℝ) + 2) := by rw [hκ, hp]; field_simp
  
  have main : ∀ c : ℕ, ∀ T ⊆ S, T.card = c →
      Z T ≠ 0 ∧ ∀ q ∈ T, ‖Z (T.erase q) / Z T‖ ≤ L ∧ ‖Z T / Z (T.erase q) - 1‖ ≤ 1 / ((Δ : ℝ) + 2) := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro T hTS hc
      have hsmall : ∀ q ∈ T, ∀ T' ⊆ T.erase q, Z T' ≠ 0 ∧ ∀ r ∈ T', ‖Z (T'.erase r) / Z T'‖ ≤ L := by
        intro q hq T' hT'
        have hlt : T'.card < c := by
          rw [← hc]
          exact lt_of_le_of_lt (Finset.card_le_card hT') (Finset.card_erase_lt_of_mem hq)
        have := ih T'.card hlt T' (hT'.trans ((Finset.erase_subset _ _).trans hTS)) rfl
        exact ⟨this.1, fun r hr => (this.2 r hr).1⟩
      have hstep : ∀ q ∈ T, ‖Z T / Z (T.erase q) - 1‖ ≤ 1 / ((Δ : ℝ) + 2) :=
        fun q hq => step T hTS q hq (hsmall q hq)
      have hθ : 1 / ((Δ : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have hne : Z T ≠ 0 := by
        rcases T.eq_empty_or_nonempty with h | ⟨q, hq⟩
        · rw [h, hZ0]; exact one_ne_zero
        · have hZq := (hsmall q hq _ le_rfl).1
          intro h0
          have := hstep q hq
          rw [h0, zero_div, zero_sub, norm_neg, norm_one] at this
          linarith
      refine ⟨hne, fun q hq => ⟨?_, hstep q hq⟩⟩
      have hZq := (hsmall q hq _ le_rfl).1
      have h1 := hstep q hq
      have hlow : 1 - 1 / ((Δ : ℝ) + 2) ≤ ‖Z T / Z (T.erase q)‖ := by
        have := norm_sub_norm_le (1 : ℂ) (1 - Z T / Z (T.erase q))
        rw [sub_sub_cancel, norm_one, norm_sub_rev] at this
        linarith
      have hpos : 0 < 1 - 1 / ((Δ : ℝ) + 2) := by linarith
      rw [← inv_div, norm_inv]
      calc ‖Z T / Z (T.erase q)‖⁻¹ ≤ (1 - 1 / ((Δ : ℝ) + 2))⁻¹ := inv_anti₀ hpos hlow
        _ = L := by
          rw [hLdef, show 1 - 1 / ((Δ : ℝ) + 2) = ((Δ : ℝ) + 1) / ((Δ : ℝ) + 2) by field_simp; ring,
            inv_div]
  intro T hTS
  exact main T.card T hTS rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma pauli_mem_OpOn {U : Finset (Fin n)} {R : Pauli n} (h : support R ⊆ U) :
    pauliMatrix R ∈ OpOn U :=
  Submodule.subset_span ⟨R, h, rfl⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma one_mem_OpOn (U : Finset (Fin n)) : (1 : Op (Qubits n)) ∈ OpOn U := by
  rw [← pauliMatrix_zero]; exact pauli_mem_OpOn (by rw [support_zero']; exact Finset.empty_subset _)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma OpOn_mono {U U' : Finset (Fin n)} (h : U ⊆ U') : OpOn U ≤ OpOn U' := by
  apply Submodule.span_mono
  rintro _ ⟨R, hR, rfl⟩; exact ⟨R, hR.trans h, rfl⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma mul_mem_OpOn {U : Finset (Fin n)} {a b : Op (Qubits n)} (ha : a ∈ OpOn U)
    (hb : b ∈ OpOn U) : a * b ∈ OpOn U := by
  have h : OpOn U * OpOn U ≤ OpOn U := by
    unfold OpOn
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.2
    rintro _ ⟨x, ⟨R, hR, rfl⟩, y, ⟨R', hR', rfl⟩, rfl⟩
    show pauliMatrix R * pauliMatrix R' ∈ _
    rw [pauliMatrix_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, (support_pauliProd R R').trans (Finset.union_subset hR hR'), rfl⟩)
  exact h (Submodule.mul_mem_mul ha hb)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma pow_mem_OpOn {U : Finset (Fin n)} {a : Op (Qubits n)} (ha : a ∈ OpOn U) (m : ℕ) :
    a ^ m ∈ OpOn U := by
  induction m with
  | zero => rw [pow_zero]; exact one_mem_OpOn U
  | succ m ih => rw [pow_succ]; exact mul_mem_OpOn ih ha
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma exp_mem_OpOn {U : Finset (Fin n)} {a : Op (Qubits n)} (ha : a ∈ OpOn U) :
    NormedSpace.exp a ∈ OpOn U := by
  let _ : NormedRing (Op (Qubits n)) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Op (Qubits n)) := Matrix.linftyOpNormedAlgebra
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a
  have hc : IsClosed (OpOn U : Set (Op (Qubits n))) := Submodule.closed_of_finiteDimensional _
  refine hc.mem_of_tendsto h1.tendsto_sum_nat (Filter.Eventually.of_forall fun m => ?_)
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (pow_mem_OpOn ha j)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma letterMul_zero_left' (x : Fin 4) : letterMul 0 x = x := by
  fin_cases x <;> rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma letterMul_zero_right' (x : Fin 4) : letterMul x 0 = x := by
  fin_cases x <;> rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma pauli_disj {R R' : Pauli n} (h : Disjoint (support R) (support R')) :
    pauliMatrix R * pauliMatrix R' = pauliMatrix (pauliProd R R') ∧
      pauliMatrix R * pauliMatrix R' = pauliMatrix R' * pauliMatrix R ∧
      (pauliProd R R' = 0 ↔ R = 0 ∧ R' = 0) := by
  have hz : ∀ i, R i = 0 ∨ R' i = 0 := by
    intro i
    by_contra hc; push Not at hc
    exact Finset.disjoint_left.1 h ((mem_support_iff _ _).2 hc.1) ((mem_support_iff _ _).2 hc.2)
  have hph : pauliPhase R R' = 1 := by
    unfold pauliPhase
    refine Finset.prod_eq_one fun i _ => ?_
    rcases hz i with h0 | h0
    · rw [h0, letterPhase_zero_left]
    · rw [h0, letterPhase_zero_right]
  refine ⟨by rw [pauliMatrix_mul, hph, one_smul], ?_, ?_⟩
  · rw [pauliMatrix_mul, pauliMatrix_mul, pauliProd_comm R' R, pauliPhase_comm_of_disjoint _ _ h]
  · constructor
    · intro h0
      constructor <;> funext i <;> have := congrFun h0 i <;> simp only [pauliProd, Pi.zero_apply] at this ⊢
      · rcases hz i with h1 | h1
        · exact h1
        · rwa [h1, letterMul_zero_right'] at this
      · rcases hz i with h1 | h1
        · rwa [h1, letterMul_zero_left'] at this
        · exact h1
    · rintro ⟨rfl, rfl⟩; funext i; simp [pauliProd, letterMul_zero_left']
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma ntr_pauliMatrix (R : Pauli n) : ntr (pauliMatrix R) = if R = 0 then 1 else 0 := by
  have := ntr_pauli_eq' R 0
  rwa [pauliMatrix_zero, mul_one] at this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma ntr_one' : ntr (1 : Op (Qubits n)) = 1 := by
  rw [← pauliMatrix_zero, ntr_pauliMatrix, if_pos rfl]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma ntr_mul_disj {U U' : Finset (Fin n)} (hU : Disjoint U U') {a b : Op (Qubits n)}
    (ha : a ∈ OpOn U) (hb : b ∈ OpOn U') : ntr (a * b) = ntr a * ntr b ∧ a * b = b * a := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨R, hR, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨R', hR', rfl⟩ := hy
      have hd : Disjoint (support R) (support R') := hU.mono hR hR'
      obtain ⟨h1, h2, h3⟩ := pauli_disj hd
      refine ⟨?_, h2⟩
      rw [h1, ntr_pauliMatrix, ntr_pauliMatrix, ntr_pauliMatrix]
      by_cases hr : R = 0 <;> by_cases hr' : R' = 0
      · rw [if_pos (h3.2 ⟨hr, hr'⟩), if_pos hr, if_pos hr', one_mul]
      · rw [if_neg (fun h => hr' (h3.1 h).2), if_neg hr', mul_zero]
      · rw [if_neg (fun h => hr (h3.1 h).1), if_neg hr, zero_mul]
      · rw [if_neg (fun h => hr (h3.1 h).1), if_neg hr, zero_mul]
    | zero => simp [ntr]
    | add y y' _ _ hy hy' =>
      refine ⟨?_, by rw [mul_add, add_mul, hy.2, hy'.2]⟩
      rw [mul_add, ntr_add, ntr_add, hy.1, hy'.1, mul_add]
    | smul c y _ hy =>
      refine ⟨?_, by rw [mul_smul_comm, smul_mul_assoc, hy.2]⟩
      rw [mul_smul_comm, ntr_smul, ntr_smul, hy.1]; ring
  | zero => simp [ntr]
  | add x x' _ _ hx hx' =>
    refine ⟨?_, by rw [mul_add, add_mul, hx.2, hx'.2]⟩
    rw [add_mul, ntr_add, ntr_add, hx.1, hx'.1, add_mul]
  | smul c x _ hx =>
    refine ⟨?_, by rw [mul_smul_comm, smul_mul_assoc, hx.2]⟩
    rw [smul_mul_assoc, ntr_smul, ntr_smul, hx.1]; ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
lemma Aop_mem (Y : Finset ι) : Aop Q z Y ∈ OpOn (qsupp Q Y) := by
  unfold Aop
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (pauli_mem_OpOn ?_)
  exact Finset.subset_biUnion_of_mem (fun i => support (Q i)) hi
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
lemma qsupp_disj {A B : Finset ι} (hs : Sep (ovl Q) A B) : Disjoint (qsupp Q A) (qsupp Q B) := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hxA
  obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.1 hxB
  exact hs a ha b hb (Finset.not_disjoint_iff.2 ⟨x, hxa, hxb⟩)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
lemma Zf_mul {U : Finset (Fin n)} {X : Op (Qubits n)} (hX : X ∈ OpOn U) {A B : Finset ι}
    (hUB : Disjoint U (qsupp Q B)) (hd : Disjoint A B) (hs : Sep (ovl Q) A B) :
    Zf Q z X (A ∪ B) = Zf Q z X A * Zf Q z 1 B := by
  unfold Zf
  have hAB := qsupp_disj Q hs
  have hc : Commute (Aop Q z A) (Aop Q z B) := (ntr_mul_disj hAB (Aop_mem Q z A) (Aop_mem Q z B)).2
  have e : Aop Q z (A ∪ B) = Aop Q z A + Aop Q z B := Finset.sum_union hd
  rw [e, Matrix.exp_add_of_commute _ _ hc, ← mul_assoc, one_mul]
  have h1 : X * NormedSpace.exp (Aop Q z A) ∈ OpOn (U ∪ qsupp Q A) :=
    mul_mem_OpOn (OpOn_mono Finset.subset_union_left hX)
      (OpOn_mono Finset.subset_union_right (exp_mem_OpOn (Aop_mem Q z A)))
  exact (ntr_mul_disj (Finset.disjoint_union_left.2 ⟨hUB, hAB⟩) h1
    (exp_mem_OpOn (Aop_mem Q z B))).1
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
lemma Zf_mult : Mult (ovl Q) (Zf Q z 1) := by
  intro A B hd hs
  exact Zf_mul Q z (U := ∅) (one_mem_OpOn ∅) (Finset.disjoint_empty_left _) hd hs
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
lemma Zf_empty (X : Op (Qubits n)) : Zf Q z X ∅ = ntr X := by
  simp [Zf, Aop, NormedSpace.exp_zero]
end LindbladStructLearn.Gibbs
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
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
lemma sum_piFinset_succ {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] (Y : Finset ι) (m : ℕ)
    (g : (Fin (m + 1) → ι) → M) :
    ∑ w ∈ Fintype.piFinset (fun _ : Fin (m + 1) => Y), g w =
      ∑ i ∈ Y, ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Y), g (Fin.cons i w) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => Fin.cons p.1 p.2) (fun w => (w 0, Fin.tail w)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro l
    refine Fin.cases ?_ (fun l => ?_) l
    · simpa using hp.1
    · simpa using hp.2 l
  · intro w hw
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hw ⊢
    exact ⟨hw 0, fun l => hw l.succ⟩
  · intro p _; simp
  · intro w _; simp
  · intro p _; rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
lemma pow_sum_words {ι R : Type*} [DecidableEq ι] [Ring R] (Y : Finset ι) (a : ι → R) (m : ℕ) :
    (∑ i ∈ Y, a i) ^ m =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Y), (List.ofFn fun l => a (w l)).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ih, sum_piFinset_succ, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
    rw [List.ofFn_succ, List.prod_cons]
    simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
lemma prod_ofFn_smul {R : Type*} [Ring R] [Algebra ℂ R] {m : ℕ} (c : Fin m → ℂ) (M : Fin m → R) :
    (List.ofFn fun l => c l • M l).prod = (∏ l, c l) • (List.ofFn M).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
      smul_mul_smul_comm, mul_smul]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma pauli_word {m : ℕ} (R : Fin m → Pauli n) :
    ∃ c : ℂ, ∃ S : Pauli n, ‖c‖ = 1 ∧ (List.ofFn fun l => pauliMatrix (R l)).prod = c • pauliMatrix S := by
  induction m with
  | zero => exact ⟨1, 0, by simp, by simp [pauliMatrix_zero]⟩
  | succ m ih =>
    obtain ⟨c, S, hc, h⟩ := ih (fun l => R l.succ)
    refine ⟨c * pauliPhase (R 0) S, pauliProd (R 0) S, ?_, ?_⟩
    · rw [norm_mul, hc, norm_pauliPhase, one_mul]
    · rw [List.ofFn_succ, List.prod_cons, h, mul_smul_comm, pauliMatrix_mul, smul_smul, mul_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma norm_ntr_word_le (P : Pauli n) {m : ℕ} (R : Fin m → Pauli n) :
    ‖ntr (pauliMatrix P * (List.ofFn fun l => pauliMatrix (R l)).prod)‖ ≤ 1 := by
  obtain ⟨c, S, hc, h⟩ := pauli_word R
  rw [h, mul_smul_comm, ntr_smul, ntr_pauli_eq', norm_mul, hc, one_mul]
  split_ifs <;> simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma sum_sup_sign {ι : Type*} [DecidableEq ι] (X : Finset ι) :
    ∀ R ⊆ X, ∑ Y ∈ X.powerset, (if R ⊆ Y then (-1 : ℤ) ^ (X \ Y).card else 0) =
      if R = X then 1 else 0 := by
  induction X using Finset.induction_on with
  | empty =>
    intro R hR
    rw [Finset.subset_empty] at hR; subst hR; simp
  | insert a X ha ih =>
    intro R hR
    rw [Finset.sum_powerset_insert ha]
    have hsd1 : ∀ Y ⊆ X, insert a X \ Y = insert a (X \ Y) := by
      intro Y hY; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · subst h; exact ⟨Or.inl rfl, fun h => ha (hY h)⟩
        · exact ⟨Or.inr h1, h2⟩
    have hsd2 : ∀ Y ⊆ X, insert a X \ insert a Y = X \ Y := by
      intro Y hY; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (Or.inl h1) h2
        · exact ⟨h1, fun h => h2 (Or.inr h)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Or.inr h1, ?_⟩
        rintro (h | h)
        · subst h; exact ha h1
        · exact h2 h
    by_cases haR : a ∈ R
    ·
      have h1 : ∑ Y ∈ X.powerset, (if R ⊆ Y then (-1 : ℤ) ^ (insert a X \ Y).card else 0) = 0 := by
        refine Finset.sum_eq_zero fun Y hY => ?_
        rw [if_neg]; intro h; exact ha (Finset.mem_powerset.1 hY (h haR))
      have hR' : R.erase a ⊆ X := by
        intro x hx
        obtain ⟨hxa, hxR⟩ := Finset.mem_erase.1 hx
        rcases Finset.mem_insert.1 (hR hxR) with h | h
        · exact absurd h hxa
        · exact h
      have h2 : ∑ Y ∈ X.powerset, (if R ⊆ insert a Y then (-1 : ℤ) ^ (insert a X \ insert a Y).card else 0)
          = ∑ Y ∈ X.powerset, (if R.erase a ⊆ Y then (-1 : ℤ) ^ (X \ Y).card else 0) := by
        refine Finset.sum_congr rfl fun Y hY => ?_
        rw [hsd2 Y (Finset.mem_powerset.1 hY)]
        congr 1
        exact propext ⟨fun h x hx => by
          obtain ⟨hxa, hxR⟩ := Finset.mem_erase.1 hx
          rcases Finset.mem_insert.1 (h hxR) with h' | h'
          · exact absurd h' hxa
          · exact h', fun h x hx => by
          by_cases hxa : x = a
          · subst hxa; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.2 ⟨hxa, hx⟩))⟩
      rw [h1, h2, ih _ hR', zero_add]
      congr 1
      exact propext ⟨fun h => by rw [← h, Finset.insert_erase haR], fun h => by
        rw [h, Finset.erase_insert ha]⟩
    · have hRX : R ⊆ X := by
        intro x hx
        rcases Finset.mem_insert.1 (hR hx) with h | h
        · subst h; exact absurd hx haR
        · exact h
      have h1 : ∑ Y ∈ X.powerset, (if R ⊆ Y then (-1 : ℤ) ^ (insert a X \ Y).card else 0) =
          - ∑ Y ∈ X.powerset, (if R ⊆ Y then (-1 : ℤ) ^ (X \ Y).card else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun Y hY => ?_
        rw [hsd1 Y (Finset.mem_powerset.1 hY),
          Finset.card_insert_of_notMem (fun h => ha (Finset.mem_sdiff.1 h).1)]
        split_ifs <;> ring
      have h2 : ∑ Y ∈ X.powerset, (if R ⊆ insert a Y then (-1 : ℤ) ^ (insert a X \ insert a Y).card else 0)
          = ∑ Y ∈ X.powerset, (if R ⊆ Y then (-1 : ℤ) ^ (X \ Y).card else 0) := by
        refine Finset.sum_congr rfl fun Y hY => ?_
        rw [hsd2 Y (Finset.mem_powerset.1 hY)]
        congr 1
        exact propext ⟨fun h x hx => by
          rcases Finset.mem_insert.1 (h hx) with h' | h'
          · subst h'; exact absurd hx haR
          · exact h', fun h => h.trans (Finset.subset_insert _ _)⟩
      rw [h1, h2, neg_add_cancel, if_neg]
      intro h; exact haR (h ▸ Finset.mem_insert_self a X)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma words_incl_excl {ι M : Type*} [DecidableEq ι] [AddCommGroup M] (X : Finset ι) (m : ℕ)
    (g : (Fin m → ι) → M) :
    ∑ Y ∈ X.powerset, (-1 : ℤ) ^ (X \ Y).card • ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Y), g w =
      ∑ w ∈ (Fintype.piFinset (fun _ : Fin m => X)).filter (fun w => Finset.univ.image w = X), g w := by
  have e : ∀ Y ∈ X.powerset, ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Y), g w =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin m => X), if Finset.univ.image w ⊆ Y then g w else 0 := by
    intro Y hY
    rw [← Finset.sum_filter]
    congr 1
    ext w
    simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.image_subset_iff, Finset.mem_univ,
      true_implies]
    exact ⟨fun h => ⟨fun l => Finset.mem_powerset.1 hY (h l), h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl fun Y hY => by rw [e Y hY]]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hsub : Finset.univ.image w ⊆ X := by
    intro x hx
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hx
    exact Fintype.mem_piFinset.1 hw l
  have := sum_sup_sign X _ hsub
  calc ∑ Y ∈ X.powerset, (-1 : ℤ) ^ (X \ Y).card • (if Finset.univ.image w ⊆ Y then g w else 0)
      = (∑ Y ∈ X.powerset, (if Finset.univ.image w ⊆ Y then (-1 : ℤ) ^ (X \ Y).card else 0)) • g w := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun Y _ => ?_
        split_ifs <;> simp
    _ = if Finset.univ.image w = X then g w else 0 := by
        rw [this]; split_ifs <;> simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
lemma Zf_hasSum (X : Op (Qubits n)) (Y : Finset ι) :
    HasSum (fun m : ℕ => ((m.factorial : ℂ))⁻¹ * ntr (X * Aop Q z Y ^ m)) (Zf Q z X Y) := by
  let _ : NormedRing (Op (Qubits n)) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Op (Qubits n)) := Matrix.linftyOpNormedAlgebra
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Aop Q z Y)
  let L : Op (Qubits n) →ₗ[ℂ] ℂ :=
    { toFun := fun M => ntr (X * M)
      map_add' := fun a b => by rw [mul_add, ntr_add]
      map_smul' := fun c a => by rw [mul_smul_comm, ntr_smul]; rfl }
  have h2 := h1.mapL (LinearMap.toContinuousLinearMap L)
  simp only [LinearMap.coe_toContinuousLinearMap', L, LinearMap.coe_mk, AddHom.coe_mk,
    mul_smul_comm, ntr_smul] at h2
  exact h2
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
lemma ntr_Aop_pow (P : Pauli n) (Y : Finset ι) (m : ℕ) :
    ntr (pauliMatrix P * Aop Q z Y ^ m) =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Y), wc Q z P w := by
  unfold Aop wc
  rw [pow_sum_words, Finset.mul_sum, ntr_sum']
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [prod_ofFn_smul (fun l => z (w l)) (fun l => pauliMatrix (Q (w l))), mul_smul_comm, ntr_smul]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
lemma norm_wc_le (P : Pauli n) {m : ℕ} (w : Fin m → ι) : ‖wc Q z P w‖ ≤ ∏ l, ‖z (w l)‖ := by
  unfold wc
  rw [norm_mul, norm_prod]
  exact mul_le_of_le_one_right (by positivity) (norm_ntr_word_le P (fun l => Q (w l)))
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
lemma sign_smul_eq (k : ℕ) (x : ℂ) : (-1 : ℤ) ^ k • x = (-1 : ℂ) ^ k * x := by
  rw [zsmul_eq_mul]; push_cast; ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
lemma sign_smul_eq_real (k : ℕ) (x : ℝ) : (-1 : ℤ) ^ k • x = (-1 : ℝ) ^ k * x := by
  rw [zsmul_eq_mul]; push_cast; ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
lemma alt_exp_sum (C : Finset ι) (r : ι → ℝ) :
    ∑ Y ∈ C.powerset, (-1 : ℝ) ^ (C \ Y).card * Real.exp (∑ i ∈ Y, r i) =
      ∏ i ∈ C, (Real.exp (r i) - 1) := by
  have := Finset.prod_add (fun i => Real.exp (r i)) (fun _ => (-1 : ℝ)) C
  simp only [Finset.prod_const] at this
  rw [show (∏ i ∈ C, (Real.exp (r i) - 1)) = ∏ i ∈ C, (Real.exp (r i) + -1) by simp [sub_eq_add_neg],
    this]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [Real.exp_sum, mul_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
theorem Wt_bound (P : Pauli n) (C : Finset ι) :
    ‖Wt (Zf Q z (pauliMatrix P)) C‖ ≤ ∏ i ∈ C, (Real.exp ‖z i‖ - 1) := by
  set r : ι → ℝ := fun i => ‖z i‖ with hr
  
  have hs : ∀ Y : Finset ι, HasSum (fun m : ℕ => ((m.factorial : ℂ))⁻¹ *
      ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Y), wc Q z P w) (Zf Q z (pauliMatrix P) Y) := by
    intro Y
    have := Zf_hasSum Q z (pauliMatrix P) Y
    simp only [ntr_Aop_pow] at this
    exact this
  have hW : HasSum (fun m : ℕ => ∑ Y ∈ C.powerset, (-1 : ℂ) ^ (C \ Y).card * (((m.factorial : ℂ))⁻¹ *
      ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Y), wc Q z P w)) (Wt (Zf Q z (pauliMatrix P)) C) := by
    unfold Wt
    exact hasSum_sum fun Y _ => (hs Y).mul_left _
  have hterm : ∀ m : ℕ, ∑ Y ∈ C.powerset, (-1 : ℂ) ^ (C \ Y).card * (((m.factorial : ℂ))⁻¹ *
      ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Y), wc Q z P w) =
      ((m.factorial : ℂ))⁻¹ * ∑ w ∈ (Fintype.piFinset (fun _ : Fin m => C)).filter
        (fun w => Finset.univ.image w = C), wc Q z P w := by
    intro m
    rw [← words_incl_excl C m (fun w => wc Q z P w), Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [sign_smul_eq]; ring
  
  have hrs : ∀ Y : Finset ι, HasSum (fun m : ℕ => ((m.factorial : ℝ))⁻¹ * (∑ i ∈ Y, r i) ^ m)
      (Real.exp (∑ i ∈ Y, r i)) := by
    intro Y
    have := NormedSpace.expSeries_div_hasSum_exp (∑ i ∈ Y, r i)
    rw [← Real.exp_eq_exp_ℝ] at this
    have e : (fun m : ℕ => ((m.factorial : ℝ))⁻¹ * (∑ i ∈ Y, r i) ^ m) =
        fun m : ℕ => (∑ i ∈ Y, r i) ^ m / (m.factorial : ℝ) := by
      funext m; rw [div_eq_inv_mul]
    rw [e]; exact this
  have hB : HasSum (fun m : ℕ => ((m.factorial : ℝ))⁻¹ * ∑ w ∈ (Fintype.piFinset (fun _ : Fin m => C)).filter
        (fun w => Finset.univ.image w = C), ∏ l, r (w l)) (∏ i ∈ C, (Real.exp (r i) - 1)) := by
    rw [← alt_exp_sum]
    have h := hasSum_sum (fun Y (_ : Y ∈ C.powerset) => (hrs Y).mul_left ((-1 : ℝ) ^ (C \ Y).card))
    have e : (fun m : ℕ => ((m.factorial : ℝ))⁻¹ * ∑ w ∈ (Fintype.piFinset (fun _ : Fin m => C)).filter
        (fun w => Finset.univ.image w = C), ∏ l, r (w l)) = fun m : ℕ => ∑ Y ∈ C.powerset,
          (-1 : ℝ) ^ (C \ Y).card * (((m.factorial : ℝ))⁻¹ * (∑ i ∈ Y, r i) ^ m) := by
      funext m
      rw [← words_incl_excl C m (fun w => ∏ l, r (w l)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [sign_smul_eq_real, Finset.sum_pow']
      ring
    rw [e]; exact h
  refine hW.norm_le_of_bounded hB fun m => ?_
  rw [hterm, norm_mul, norm_inv, Complex.norm_natCast]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  exact norm_wc_le Q z P w
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma Wt_mul2 {N Z : Finset V → ℂ} {A B : Finset V} (hd : Disjoint A B)
    (hN : ∀ A' ⊆ A, ∀ B' ⊆ B, N (A' ∪ B') = N A' * Z B') : Wt N (A ∪ B) = Wt N A * Wt Z B := by
  unfold Wt
  rw [sum_powerset_union hd, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun Y1 hY1 => Finset.sum_congr rfl fun Y2 hY2 => ?_
  rw [Finset.mem_powerset] at hY1 hY2
  have hd' : Disjoint (A \ Y1) (B \ Y2) := hd.mono Finset.sdiff_subset Finset.sdiff_subset
  have e : (A ∪ B) \ (Y1 ∪ Y2) = (A \ Y1) ∪ (B \ Y2) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨h1, fun h => h2 (Or.inl h)⟩
      · exact Or.inr ⟨h1, fun h => h2 (Or.inr h)⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨Or.inl h1, ?_⟩
        rintro (h | h)
        · exact h2 h
        · exact Finset.disjoint_left.1 hd h1 (hY2 h)
      · refine ⟨Or.inr h1, ?_⟩
        rintro (h | h)
        · exact Finset.disjoint_left.1 hd (hY1 h) h1
        · exact h2 h
  rw [e, Finset.card_union_of_disjoint hd', pow_add, hN Y1 hY1 Y2 hY2]
  ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma numer_expand {N Z : Finset V → ℂ} (s : V) (S : Finset V) (hs : s ∉ S)
    (hN : ∀ A B : Finset V, A ⊆ S → B ⊆ S → Disjoint A B → Sep adj (insert s A) B →
      N (A ∪ B) = N A * Z B) :
    N S = ∑ C ∈ (insert s S).powerset.filter (fun C => Conn adj C s),
      Wt N (C.erase s) * Z (S \ nbhd adj C (insert s S)) := by
  rw [← moebius S N]
  have h1 : ∑ X ∈ S.powerset, Wt N X =
      ∑ X ∈ (insert s S).powerset.filter (fun X => s ∈ X), Wt N (X.erase s) := by
    refine Finset.sum_nbij' (fun X => insert s X) (fun X => X.erase s) ?_ ?_ ?_ ?_ ?_
    · intro X hX
      simp only [Finset.mem_powerset, Finset.mem_filter] at hX ⊢
      exact ⟨Finset.insert_subset_insert s hX, Finset.mem_insert_self _ _⟩
    · intro X hX
      simp only [Finset.mem_powerset, Finset.mem_filter] at hX ⊢
      intro x hx
      obtain ⟨hxs, hxX⟩ := Finset.mem_erase.1 hx
      rcases Finset.mem_insert.1 (hX.1 hxX) with h | h
      · exact absurd h hxs
      · exact h
    · intro X hX
      simp only [Finset.mem_powerset] at hX
      exact Finset.erase_insert (fun h => hs (hX h))
    · intro X hX
      simp only [Finset.mem_powerset, Finset.mem_filter] at hX
      exact Finset.insert_erase hX.2
    · intro X hX
      simp only [Finset.mem_powerset] at hX
      rw [Finset.erase_insert (fun h => hs (hX h))]
  rw [h1, sum_decomp (adj := adj)]
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hC
  have hsC := hC.2.1
  have hsN : s ∈ nbhd adj C (insert s S) :=
    Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, Or.inl hsC⟩
  have e2 : insert s S \ nbhd adj C (insert s S) = S \ nbhd adj C (insert s S) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · subst h1; exact absurd hsN h2
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
  rw [e2, ← moebius (S \ nbhd adj C (insert s S)) Z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [Finset.mem_powerset] at hU
  have hU' : U ⊆ insert s S \ nbhd adj C (insert s S) := e2 ▸ hU
  rw [sub_compl_nbhd] at hU'
  have hsU : s ∉ U := fun h => Finset.disjoint_left.1 hU'.2.1 hsC h
  have e3 : (C ∪ U).erase s = C.erase s ∪ U := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hsU]
  have hCS : C.erase s ⊆ S := by
    intro x hx
    obtain ⟨hxs, hxC⟩ := Finset.mem_erase.1 hx
    rcases Finset.mem_insert.1 (hC.1 hxC) with h | h
    · exact absurd h hxs
    · exact h
  have hUS : U ⊆ S := hU.trans Finset.sdiff_subset
  rw [e3]
  refine Wt_mul2 (hU'.2.1.mono_left (Finset.erase_subset _ _)) fun A' hA' B' hB' => ?_
  refine hN A' B' (hA'.trans hCS) (hB'.trans hUS)
    ((hU'.2.1.mono_left (Finset.erase_subset _ _)).mono hA' hB') ?_
  refine sep_mono hU'.2.2 ?_ hB'
  intro x hx
  rcases Finset.mem_insert.1 hx with h | h
  · rw [h]; exact hsC
  · exact Finset.mem_of_mem_erase (hA' h)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
theorem ratio_bound {N Z : Finset V → ℂ} (hZm : Mult adj Z) (hZ0 : Z ∅ = 1) (s : V) (S : Finset V)
    (hs : s ∉ S) (Δ : ℕ)
    (hdeg : ∀ i ∈ insert s S, (((insert s S).filter (adj i)).erase i).card ≤ Δ) (y : ℝ) (hy0 : 0 ≤ y)
    (hy : y * Real.exp 2 * ((Δ : ℝ) + 2) ≤ 1)
    (hWZ : ∀ C ⊆ S, ∀ q, Conn adj C q → ‖Wt Z C‖ ≤ y ^ C.card)
    (hWN : ∀ X ⊆ S, ‖Wt N X‖ ≤ y ^ X.card) (hN0 : N ∅ = 0)
    (hN : ∀ A B : Finset V, A ⊆ S → B ⊆ S → Disjoint A B → Sep adj (insert s A) B →
      N (A ∪ B) = N A * Z B) :
    ‖N S / Z S‖ ≤ Real.exp 4 * ((Δ : ℝ) + 1) * y := by
  set T' := insert s S with hT'
  have hdegS : ∀ i ∈ S, ((S.filter (adj i)).erase i).card ≤ Δ := by
    intro i hi
    refine le_trans (Finset.card_le_card ?_) (hdeg i (Finset.mem_insert_of_mem hi))
    exact Finset.erase_subset_erase _ (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  have hzf := zero_free hZm hZ0 S Δ hdegS y hy0 hy hWZ
  set L : ℝ := ((Δ : ℝ) + 2) / ((Δ : ℝ) + 1) with hLdef
  have hL1 : 1 ≤ L := by rw [hLdef, le_div_iff₀ (by positivity)]; linarith
  have hLe : L ^ (Δ + 1) ≤ Real.exp 1 := by
    have : L = 1 + 1 / ((Δ : ℝ) + 1) := by rw [hLdef]; field_simp; ring
    rw [this]; exact one_add_inv_pow_le Δ
  set p : ℝ := 1 / ((Δ : ℝ) + 1) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one (by positivity)]; linarith
  set κ : ℝ := ((Δ : ℝ) + 1) / ((Δ : ℝ) + 2) with hκ
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one (by positivity)]; linarith
  have hκ0 : 0 < κ := by positivity
  have hq := one_sub_inv_pow_ge Δ
  have hq0 : 0 < (1 - p) ^ Δ := lt_of_lt_of_le (Real.exp_pos _) hq
  set xm : ℝ := κ * (p * (1 - p) ^ Δ) with hxm
  have hxm0 : 0 < xm := by positivity
  set x : ℝ := y * L ^ (Δ + 1) with hx
  have hx0 : 0 ≤ x := by positivity
  have hxe : x ≤ y * Real.exp 1 := by rw [hx]; gcongr
  have hxxm : x ≤ xm := by
    have hyb : y ≤ 1 / (Real.exp 2 * ((Δ : ℝ) + 2)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc x ≤ y * Real.exp 1 := hxe
      _ ≤ 1 / (Real.exp 2 * ((Δ : ℝ) + 2)) * Real.exp 1 := by gcongr
      _ = κ * p * Real.exp (-1) := by
          rw [hκ, hp, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, Real.exp_neg]
          field_simp
      _ ≤ xm := by rw [hxm, ← mul_assoc]; gcongr
  
  rw [numer_expand s S hs hN, Finset.sum_div]
  have hterm : ∀ C ∈ T'.powerset.filter (fun C => Conn adj C s),
      ‖Wt N (C.erase s) * Z (S \ nbhd adj C T') / Z S‖ ≤
        L ^ (Δ + 1) * (x / xm ^ 2) * κ ^ 2 * (p ^ C.card * (1 - p) ^ (nbhd adj C T' \ C).card) := by
    intro C hC
    rw [Finset.mem_filter, Finset.mem_powerset] at hC
    have hsC := hC.2.1
    have hCS : C.erase s ⊆ S := by
      intro a ha
      obtain ⟨has, haC⟩ := Finset.mem_erase.1 ha
      rcases Finset.mem_insert.1 (hC.1 haC) with h | h
      · exact absurd h has
      · exact h
    have hnn : 0 ≤ L ^ (Δ + 1) * (x / xm ^ 2) * κ ^ 2 * (p ^ C.card * (1 - p) ^ (nbhd adj C T' \ C).card) := by
      have : 0 ≤ 1 - p := by linarith
      positivity
    by_cases hC1 : C.card = 1
    · have : C = {s} := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hC1
        rw [ha] at hsC ⊢; rw [Finset.mem_singleton.1 hsC]
      have hz : Wt N (C.erase s) = 0 := by rw [this, Finset.erase_singleton]; simp [Wt, hN0]
      rw [hz, zero_mul, zero_div, norm_zero]; exact hnn
    have hC2 : 2 ≤ C.card := by
      have : 1 ≤ C.card := Finset.card_pos.2 ⟨s, hsC⟩
      omega
    have hce : (C.erase s).card = C.card - 1 := Finset.card_erase_of_mem hsC
    have hdegC : ∀ i ∈ C, ((T'.filter (adj i)).erase i).card ≤ Δ := fun i hi => hdeg i (hC.1 hi)
    have hbd := card_nbhd_le (adj := adj) Δ hdegC
    have hchain := ratio_chain Z L hL1 S (fun T hT => ⟨(hzf T hT).1, fun q hq => ((hzf T hT).2 q hq).1⟩)
      (nbhd adj C T')
    have e1 : S \ nbhd adj C T' = S \ nbhd adj C T' := rfl
    have hcardN : (nbhd adj C T' ∩ S).card ≤ (Δ + 1) * C.card := by
      calc (nbhd adj C T' ∩ S).card ≤ (nbhd adj C T').card :=
            Finset.card_le_card Finset.inter_subset_left
        _ ≤ C.card + (nbhd adj C T' \ C).card :=
            (congrArg Finset.card (nbhd_eq_union (adj := adj) C T' hC.1)).le.trans
              (Finset.card_union_le _ _)
        _ ≤ (Δ + 1) * C.card := by nlinarith
    rw [mul_div_assoc, norm_mul]
    have hW1 : ‖Wt N (C.erase s)‖ ≤ y ^ (C.card - 1) := by
      rw [← hce]; exact hWN _ hCS
    have hR : ‖Z (S \ nbhd adj C T') / Z S‖ ≤ L ^ ((Δ + 1) * C.card) :=
      hchain.trans (pow_le_pow_right₀ hL1 hcardN)
    set j := C.card - 1 with hj
    have hCj : C.card = j + 1 := by omega
    have hj1 : 1 ≤ j := by omega
    calc ‖Wt N (C.erase s)‖ * ‖Z (S \ nbhd adj C T') / Z S‖
        ≤ y ^ j * L ^ ((Δ + 1) * C.card) := by gcongr
      _ = L ^ (Δ + 1) * x ^ j := by
          rw [hx, mul_pow, ← pow_mul, hCj, mul_add, mul_one, pow_add]; ring
      _ ≤ L ^ (Δ + 1) * ((x / xm) * xm ^ j) := by
          gcongr
          obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          rw [hi]
          calc x ^ (i + 1) = x * x ^ i := pow_succ' _ _
            _ ≤ x * xm ^ i := by gcongr
            _ = (x / xm) * xm ^ (i + 1) := by rw [pow_succ']; field_simp
      _ = L ^ (Δ + 1) * (x / xm ^ 2) * xm ^ C.card := by
          rw [hCj, pow_succ]; field_simp; ring
      _ ≤ L ^ (Δ + 1) * (x / xm ^ 2) * (κ ^ 2 * (p ^ C.card * (1 - p) ^ (nbhd adj C T' \ C).card)) := by
          gcongr
          rw [hxm, mul_pow, mul_pow, ← pow_mul]
          have h1 : κ ^ C.card ≤ κ ^ 2 := pow_le_pow_of_le_one hκ0.le hκ1 hC2
          have h2 : (1 - p) ^ (Δ * C.card) ≤ (1 - p) ^ (nbhd adj C T' \ C).card :=
            pow_le_pow_of_le_one (by linarith) (by linarith) hbd
          have h3 : 0 ≤ p ^ C.card := by positivity
          exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 h3) (by positivity) (by positivity)
      _ = L ^ (Δ + 1) * (x / xm ^ 2) * κ ^ 2 * (p ^ C.card * (1 - p) ^ (nbhd adj C T' \ C).card) := by
          ring
  calc ‖∑ C ∈ T'.powerset.filter (fun C => Conn adj C s), Wt N (C.erase s) * Z (S \ nbhd adj C T') / Z S‖
      ≤ ∑ C ∈ T'.powerset.filter (fun C => Conn adj C s),
          L ^ (Δ + 1) * (x / xm ^ 2) * κ ^ 2 * (p ^ C.card * (1 - p) ^ (nbhd adj C T' \ C).card) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = L ^ (Δ + 1) * (x / xm ^ 2) * κ ^ 2 * p := by
        rw [← Finset.mul_sum, percolation (adj := adj) T' (Finset.mem_insert_self s S) p]
    _ = L ^ (Δ + 1) * x * (1 / (p * ((1 - p) ^ Δ) ^ 2)) := by
        rw [hxm]; field_simp
    _ ≤ Real.exp 1 * (y * Real.exp 1) * (((Δ : ℝ) + 1) * Real.exp 2) := by
        have h3 : 1 / (p * ((1 - p) ^ Δ) ^ 2) ≤ ((Δ : ℝ) + 1) * Real.exp 2 := by
          rw [div_le_iff₀ (by positivity)]
          have h4 : Real.exp (-1) ^ 2 ≤ ((1 - p) ^ Δ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hq 2
          have e2 : Real.exp 2 * Real.exp (-1) ^ 2 = 1 := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
          have e3 : ((Δ : ℝ) + 1) * Real.exp 2 * (p * ((1 - p) ^ Δ) ^ 2) =
              Real.exp 2 * ((1 - p) ^ Δ) ^ 2 := by rw [hp]; field_simp
          rw [e3]
          nlinarith [Real.exp_pos 2]
        have h5 : 0 ≤ L ^ (Δ + 1) * x := by positivity
        calc L ^ (Δ + 1) * x * (1 / (p * ((1 - p) ^ Δ) ^ 2))
            ≤ L ^ (Δ + 1) * x * (((Δ : ℝ) + 1) * Real.exp 2) := by gcongr
          _ ≤ Real.exp 1 * (y * Real.exp 1) * (((Δ : ℝ) + 1) * Real.exp 2) := by
            gcongr
    _ = Real.exp 4 * ((Δ : ℝ) + 1) * y := by
        rw [show (4 : ℝ) = 1 + 1 + 2 by norm_num, Real.exp_add, Real.exp_add]; ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Aop_map (P : Pauli n) (Q : ι → Pauli n) (z : ι → ℂ) (Y : Finset ι) :
    Aop (Qo P Q) (zo z) (Y.map Function.Embedding.some) = Aop Q z Y := by
  unfold Aop; rw [Finset.sum_map]; rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Zf_map (P : Pauli n) (Q : ι → Pauli n) (z : ι → ℂ) (X : Op (Qubits n)) (Y : Finset ι) :
    Zf (Qo P Q) (zo z) X (Y.map Function.Embedding.some) = Zf Q z X Y := by
  unfold Zf; rw [Aop_map]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma prod_exp_sub_le {κ : Type*} (C : Finset κ) (r : κ → ℝ) (ρ : ℝ) (hr0 : ∀ i ∈ C, 0 ≤ r i)
    (hr : ∀ i ∈ C, r i ≤ ρ) : ∏ i ∈ C, (Real.exp (r i) - 1) ≤ (Real.exp ρ - 1) ^ C.card := by
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod (fun i hi => ?_) (fun i hi => ?_)
  · have := Real.add_one_le_exp (r i); linarith [hr0 i hi]
  · have := Real.exp_le_exp.2 (hr i hi); linarith
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
theorem gibbs_bounds (P : Pauli n) (hP : P ≠ 0) (Q : ι → Pauli n) (z : ι → ℂ) (S : Finset ι)
    (Δ : ℕ)
    (hdeg : ∀ o ∈ insert none (S.map Function.Embedding.some),
      (((insert none (S.map Function.Embedding.some)).filter (ovl (Qo P Q) o)).erase o).card ≤ Δ)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hz : ∀ i ∈ S, ‖z i‖ ≤ ρ)
    (hρ : (Real.exp ρ - 1) * Real.exp 2 * ((Δ : ℝ) + 2) ≤ 1) :
    Zf Q z 1 S ≠ 0 ∧
      ‖Zf Q z (pauliMatrix P) S / Zf Q z 1 S‖ ≤ Real.exp 4 * ((Δ : ℝ) + 1) * (Real.exp ρ - 1) := by
  set S' := S.map Function.Embedding.some with hS'
  set y : ℝ := Real.exp ρ - 1 with hy
  have hy0 : 0 ≤ y := by have := Real.add_one_le_exp ρ; rw [hy]; linarith
  set Zo := Zf (Qo P Q) (zo z) 1 with hZo
  set No := Zf (Qo P Q) (zo z) (pauliMatrix P) with hNo
  have hZm : Mult (ovl (Qo P Q)) Zo := Zf_mult _ _
  have hZ0 : Zo ∅ = 1 := by rw [hZo, Zf_empty, ntr_one']
  have hnone : none ∉ S' := by simp [hS']
  have hzS : ∀ o ∈ S', ‖zo z o‖ ≤ ρ := by
    intro o ho
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ho
    exact hz i hi
  have hW : ∀ (X : Pauli n) (C : Finset (Option ι)), C ⊆ S' →
      ‖Wt (Zf (Qo P Q) (zo z) (pauliMatrix X)) C‖ ≤ y ^ C.card := by
    intro X C hC
    exact (Wt_bound (Qo P Q) (zo z) X C).trans
      (prod_exp_sub_le C _ ρ (fun _ _ => norm_nonneg _) (fun o ho => hzS o (hC ho)))
  have hWZ : ∀ C ⊆ S', ∀ q, Conn (ovl (Qo P Q)) C q → ‖Wt Zo C‖ ≤ y ^ C.card := by
    intro C hC _ _
    have := hW 0 C hC
    rwa [pauliMatrix_zero] at this
  have hWN : ∀ X ⊆ S', ‖Wt No X‖ ≤ y ^ X.card := fun X hX => hW P X hX
  have hN0 : No ∅ = 0 := by rw [hNo, Zf_empty, ntr_pauliMatrix, if_neg hP]
  have hN : ∀ A B : Finset (Option ι), A ⊆ S' → B ⊆ S' → Disjoint A B →
      Sep (ovl (Qo P Q)) (insert none A) B → No (A ∪ B) = No A * Zo B := by
    intro A B _ _ hd hsep
    have hUB : Disjoint (support P) (qsupp (Qo P Q) B) := by
      rw [Finset.disjoint_left]
      intro x hxP hxB
      obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.1 hxB
      exact hsep none (Finset.mem_insert_self _ _) b hb (Finset.not_disjoint_iff.2 ⟨x, hxP, hxb⟩)
    exact Zf_mul (Qo P Q) (zo z) (pauli_mem_OpOn subset_rfl) hUB hd
      (sep_mono hsep (Finset.subset_insert _ _) subset_rfl)
  have hdegS : ∀ i ∈ S', ((S'.filter (ovl (Qo P Q) i)).erase i).card ≤ Δ := by
    intro i hi
    refine le_trans (Finset.card_le_card ?_) (hdeg i (Finset.mem_insert_of_mem hi))
    exact Finset.erase_subset_erase _ (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  have hzf := zero_free hZm hZ0 S' Δ hdegS y hy0 hρ hWZ
  have hrb := ratio_bound hZm hZ0 none S' hnone Δ hdeg y hy0 hρ hWZ hWN hN0 hN
  have h1 := (hzf S' subset_rfl).1
  rw [hZo, hS', Zf_map] at h1
  rw [hZo, hNo, hS', Zf_map, Zf_map] at hrb
  exact ⟨h1, hrb⟩
end LindbladStructLearn.Gibbs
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

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
theorem _root_.solution :
    ∀ {n : ℕ} {ι : Type*} [DecidableEq ι] (P : Pauli n) (hP : P ≠ 0) (Q : ι → Pauli n) (z : ι → ℂ) (S : Finset ι)
    (Δ : ℕ)
    (hdeg : ∀ o ∈ insert none (S.map Function.Embedding.some),
      (((insert none (S.map Function.Embedding.some)).filter (ovl (Qo P Q) o)).erase o).card ≤ Δ)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hz : ∀ i ∈ S, ‖z i‖ ≤ ρ)
    (hρ : (Real.exp ρ - 1) * Real.exp 2 * ((Δ : ℝ) + 2) ≤ 1),
    Zf Q z 1 S ≠ 0 ∧
      ‖Zf Q z (pauliMatrix P) S / Zf Q z 1 S‖ ≤ Real.exp 4 * ((Δ : ℝ) + 1) * (Real.exp ρ - 1) :=
  @LindbladStructLearn.Gibbs.gibbs_bounds
end LindbladStructLearn.Gibbs
