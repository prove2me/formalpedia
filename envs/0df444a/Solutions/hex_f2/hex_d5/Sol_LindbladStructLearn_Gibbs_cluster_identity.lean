-- Prove2me | solution 1 for LindbladStructLearn.Gibbs.cluster_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:23:12.035952+00:00
-- url     : https://prove2.me/submissions/4aa74f9a-f7b2-4573-91ab-cbe576451068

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
lemma qcoef_eq (nc zc : ℕ → ℂ) (j : ℕ) :
    qcoef nc zc j = nc j - ∑ i ∈ Finset.range j, qcoef nc zc i * zc (j - i) := by
  rw [qcoef, Finset.sum_range (fun i => qcoef nc zc i * zc (j - i))]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
lemma qcoef_unique (nc zc a : ℕ → ℂ) (hz : zc 0 = 1)
    (h : ∀ j, nc j = ∑ i ∈ Finset.range (j + 1), a i * zc (j - i)) : ∀ j, a j = qcoef nc zc j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [qcoef_eq, h j, Finset.sum_range_succ, Nat.sub_self, hz, mul_one]
    have : ∑ i ∈ Finset.range j, qcoef nc zc i * zc (j - i) = ∑ i ∈ Finset.range j, a i * zc (j - i) :=
      Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.1 hi)]
    rw [this]; ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
theorem quot_coef (N Z : ℂ → ℂ) (hN : ContDiff ℂ ⊤ N) (hZ : ContDiff ℂ ⊤ Z) (hZ0 : Z 0 = 1) (j : ℕ) :
    ((j.factorial : ℂ))⁻¹ * iteratedDeriv j (fun w => N w / Z w) 0 =
      qcoef (fun i => ((i.factorial : ℂ))⁻¹ * iteratedDeriv i N 0)
        (fun i => ((i.factorial : ℂ))⁻¹ * iteratedDeriv i Z 0) j := by
  set f : ℂ → ℂ := fun w => N w / Z w with hf
  refine qcoef_unique _ _ (fun i => ((i.factorial : ℂ))⁻¹ * iteratedDeriv i f 0) (by simp [hZ0]) ?_ j
  intro j
  have hev : N =ᶠ[nhds 0] (f * Z) := by
    have hc : ∀ᶠ w in nhds (0 : ℂ), Z w ≠ 0 :=
      hZ.continuous.continuousAt.eventually_ne (by rw [hZ0]; exact one_ne_zero)
    filter_upwards [hc] with w hw
    simp only [hf, Pi.mul_apply]; field_simp
  have hfc : ContDiffAt ℂ (j : WithTop ℕ∞) f 0 := by
    have := (hN.contDiffAt (x := 0)).div (hZ.contDiffAt (x := 0)) (by rw [hZ0]; exact one_ne_zero)
    exact this.of_le le_top
  have hZc : ContDiffAt ℂ (j : WithTop ℕ∞) Z 0 := (hZ.contDiffAt).of_le le_top
  rw [hev.iteratedDeriv_eq, iteratedDeriv_mul hfc hZc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Nat.cast_choose ℂ hij]
  have h1 : ((i.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : (((j - i).factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : ((j.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp
end LindbladStructLearn.Gibbs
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
lemma sign_smul_eq (k : ℕ) (x : ℂ) : (-1 : ℤ) ^ k • x = (-1 : ℂ) ^ k * x := by
  rw [zsmul_eq_mul]; push_cast; ring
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
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma Aop_affine (c0 c1 : ι → ℂ) (w : ℂ) (S : Finset ι) :
    Aop Q (fun i => c0 i + w * c1 i) S = Aop Q c0 S + w • Aop Q c1 S := by
  unfold Aop
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_smul, mul_smul]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma Aop_scale (c : ι → ℂ) (w : ℂ) (S : Finset ι) :
    Aop Q (fun i => w * c i) S = w • Aop Q c S := by
  have := Aop_affine Q 0 c w S
  simp only [Pi.zero_apply, zero_add] at this
  rw [this]; unfold Aop; simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma ntrX_differentiable (X B C : Op (Qubits n)) :
    Differentiable ℂ (fun w : ℂ => ntr (X * NormedSpace.exp (B + w • C))) := by
  let _ : NormedRing (Op (Qubits n)) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Op (Qubits n)) := Matrix.linftyOpNormedAlgebra
  let Lc := LinearMap.toContinuousLinearMap (ntrL X)
  intro w
  have h1 : DifferentiableAt ℂ (fun w : ℂ => B + w • C) w := by fun_prop
  have h2 : DifferentiableAt ℂ NormedSpace.exp (B + w • C) :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) (B + w • C)).differentiableAt
  exact Lc.differentiableAt.comp w (h2.comp w h1)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma Zf_affine_differentiable (c0 c1 : ι → ℂ) (X : Op (Qubits n)) (S : Finset ι) :
    Differentiable ℂ (fun w : ℂ => Zf Q (fun i => c0 i + w * c1 i) X S) := by
  unfold Zf
  simp_rw [Aop_affine]
  exact ntrX_differentiable X _ _
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma iteratedDeriv_ntr_exp (X A : Op (Qubits n)) (j : ℕ) :
    iteratedDeriv j (fun w : ℂ => ntr (X * NormedSpace.exp (w • A))) =
      fun w => ntr (X * A ^ j * NormedSpace.exp (w • A)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext w
    let _ : NormedRing (Op (Qubits n)) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Op (Qubits n)) := Matrix.linftyOpNormedAlgebra
    let Lc := LinearMap.toContinuousLinearMap (ntrL (X * A ^ j))
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) A w)
    have h2 : HasDerivAt (fun u : ℂ => Lc (NormedSpace.exp (u • A))) (Lc (A * NormedSpace.exp (w • A))) w :=
      Lc.hasFDerivAt.comp_hasDerivAt w h
    have e : (fun w : ℂ => ntr (X * A ^ j * NormedSpace.exp (w • A))) =
        (fun w => Lc (NormedSpace.exp (w • A))) := rfl
    rw [e, h2.deriv]
    show ntr (X * A ^ j * (A * NormedSpace.exp (w • A))) = _
    rw [pow_succ]; simp only [mul_assoc]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma iteratedDeriv_Zf_scale (c : ι → ℂ) (X : Op (Qubits n)) (S : Finset ι) (j : ℕ) :
    iteratedDeriv j (fun w : ℂ => Zf Q (fun i => w * c i) X S) 0 = ntr (X * Aop Q c S ^ j) := by
  unfold Zf
  simp_rw [Aop_scale]
  rw [iteratedDeriv_ntr_exp]
  simp [NormedSpace.exp_zero]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Zf_line_contDiff (Q : ι → Pauli n) (z : ι → ℂ) (X : Op (Qubits n)) (S : Finset ι) :
    ContDiff ℂ ⊤ (fun w : ℂ => Zf Q (fun i => w * z i) X S) := by
  have h := Zf_affine_differentiable Q 0 z X S
  simp only [Pi.zero_apply, zero_add] at h
  exact h.contDiff
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Zf_line_zero (Q : ι → Pauli n) (z : ι → ℂ) (X : Op (Qubits n)) (S : Finset ι) :
    Zf Q (fun i => (0 : ℂ) * z i) X S = ntr X := by
  unfold Zf Aop; simp [NormedSpace.exp_zero]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma acoef_eq (P : Pauli n) (Q : ι → Pauli n) (u : ι → ℂ) (S : Finset ι) (j : ℕ) :
    acoef P Q u S j = qcoef (fun i => ((i.factorial : ℂ))⁻¹ * ntr (pauliMatrix P * Aop Q u S ^ i))
      (fun i => ((i.factorial : ℂ))⁻¹ * ntr (1 * Aop Q u S ^ i)) j := by
  unfold acoef Eline
  rw [quot_coef _ _ (Zf_line_contDiff Q u _ S) (Zf_line_contDiff Q u _ S)
    (by rw [Zf_line_zero, ntr_one'])]
  congr 1
  · funext i; rw [iteratedDeriv_Zf_scale]
  · funext i; rw [iteratedDeriv_Zf_scale]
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
lemma WordRep.sum {j : ℕ} {κ : Type*} (s : Finset κ) (F : κ → Finset ι → ℂ)
    (h : ∀ a ∈ s, WordRep j (F a)) : WordRep j (fun Y => ∑ a ∈ s, F a Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WordRep.zero (ι := ι) j
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    have := h1.add h2
    simpa [Finset.sum_insert ha] using this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.cast {i j : ℕ} (h : i = j) {F : Finset ι → ℂ} (hF : WordRep i F) : WordRep j F := by
  subst h; exact hF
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
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma Wt_wordRep_zero {j : ℕ} {F : Finset ι → ℂ} (hF : WordRep j F) (X : Finset ι) (hX : j < X.card) :
    Wt F X = 0 := by
  obtain ⟨c, hc⟩ := hF
  unfold Wt
  have e : ∀ Y ∈ X.powerset, (-1 : ℂ) ^ (X \ Y).card * F Y =
      (-1 : ℤ) ^ (X \ Y).card • ∑ w ∈ Fintype.piFinset (fun _ : Fin j => Y), c w := by
    intro Y _; rw [hc, sign_smul_eq]
  rw [Finset.sum_congr rfl e, words_incl_excl]
  refine Finset.sum_eq_zero fun w hw => ?_
  exfalso
  rw [Finset.mem_filter] at hw
  have := Finset.card_image_le (s := Finset.univ) (f := w)
  rw [hw.2, Finset.card_univ, Fintype.card_fin] at this
  omega
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma qcoef_wordRep (nc zc : Finset ι → ℕ → ℂ) (hn : ∀ i, WordRep i (fun Y => nc Y i))
    (hz : ∀ i, WordRep i (fun Y => zc Y i)) : ∀ j, WordRep j (fun Y => qcoef (nc Y) (zc Y) j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have e : (fun Y => qcoef (nc Y) (zc Y) j) =
        fun Y => nc Y j - ∑ i ∈ Finset.range j, qcoef (nc Y) (zc Y) i * zc Y (j - i) := by
      funext Y; rw [qcoef_eq]
    rw [e]
    refine (hn j).sub (WordRep.sum _ _ fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    exact ((ih i hi').mul (hz (j - i))).cast (by omega)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma Wt_const_one {B : Finset ι} (hB : B.Nonempty) : Wt (fun _ => (1 : ℂ)) B = 0 := by
  unfold Wt
  have := Finset.prod_add (fun _ : ι => (1 : ℂ)) (fun _ => (-1 : ℂ)) B
  simp only [Finset.prod_const_one, Finset.prod_const, one_mul, add_neg_cancel] at this
  rw [zero_pow (Finset.card_ne_zero.2 hB)] at this
  simp only [mul_one]
  exact this.symm
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma Wt_factor_zero (T : Finset ι → ℂ) (X X1 : Finset ι) (hX1 : X1 ⊆ X) (hne : (X \ X1).Nonempty)
    (hT : ∀ A ⊆ X1, ∀ B ⊆ X \ X1, T (A ∪ B) = T A) : Wt T X = 0 := by
  have hd : Disjoint X1 (X \ X1) := Finset.disjoint_sdiff
  have e : X = X1 ∪ (X \ X1) := (Finset.union_sdiff_of_subset hX1).symm
  rw [e, Wt_mul2 (Z := fun _ => (1 : ℂ)) hd (fun A hA B hB => by rw [hT A hA B hB, mul_one]),
    Wt_const_one hne, mul_zero]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma acoef_wordRep (P : Pauli n) (Q : ι → Pauli n) (u : ι → ℂ) (j : ℕ) :
    WordRep j (fun Y => acoef P Q u Y j) := by
  have e : (fun Y => acoef P Q u Y j) = fun Y =>
      qcoef ((fun Y i => ((i.factorial : ℂ))⁻¹ * ntr (pauliMatrix P * Aop Q u Y ^ i)) Y)
        ((fun Y i => ((i.factorial : ℂ))⁻¹ * ntr (pauliMatrix 0 * Aop Q u Y ^ i)) Y) j := by
    funext Y; rw [acoef_eq, pauliMatrix_zero]
  rw [e]
  refine qcoef_wordRep _ _ (fun i => ?_) (fun i => ?_) j
  · exact ⟨fun w => ((i.factorial : ℂ))⁻¹ * wc Q u P w, fun Y => by
      beta_reduce; rw [ntr_Aop_pow, Finset.mul_sum]⟩
  · exact ⟨fun w => ((i.factorial : ℂ))⁻¹ * wc Q u 0 w, fun Y => by
      beta_reduce; rw [ntr_Aop_pow, Finset.mul_sum]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
@[simp] lemma toFinset_snoc (l : List V) (f : V) : (l ++ [f]).toFinset = insert f l.toFinset := by
  ext x; simp [or_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Wt_sum {κ : Type*} (s : Finset κ) (F : κ → Finset ι → ℂ) (X : Finset ι) :
    Wt (fun Y => ∑ a ∈ s, F a Y) X = ∑ a ∈ s, Wt (F a) X := by
  unfold Wt
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Wt_Tm_large (P : Pauli n) (Q : ι → Pauli n) (u : ι → ℂ) (m : ℕ) (X : Finset ι)
    (hX : m ≤ X.card) : Wt (Tm P Q u m) X = 0 := by
  unfold Tm
  rw [Wt_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  exact Wt_wordRep_zero (acoef_wordRep P Q u j) X (by have := Finset.mem_range.1 hj; omega)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Eline_split (P : Pauli n) (Q : ι → Pauli n) (u : ι → ℂ) (A B : Finset ι)
    (hd : Disjoint A B) (hs : Sep (ovl Q) A B) (hPB : Disjoint (support P) (qsupp Q B)) (j : ℕ) :
    acoef P Q u (A ∪ B) j = acoef P Q u A j := by
  unfold acoef
  congr 1
  refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
  have hc : ∀ᶠ w in nhds (0 : ℂ), Zf Q (fun i => w * u i) 1 B ≠ 0 := by
    refine (Zf_line_contDiff Q u 1 B).continuous.continuousAt.eventually_ne ?_
    rw [Zf_line_zero, ntr_one']; exact one_ne_zero
  filter_upwards [hc] with w hw
  unfold Eline
  rw [Zf_mul Q _ (pauli_mem_OpOn subset_rfl) hPB hd hs,
    Zf_mul Q _ (U := ∅) (one_mem_OpOn ∅) (Finset.disjoint_empty_left _) hd hs]
  rw [mul_div_mul_right _ _ hw]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Wt_Tm_disconn (P : Pauli n) (Q : ι → Pauli n) (u : ι → ℂ) (m : ℕ) (X : Finset ι)
    (hX : ¬ Conn (ovl (Qo P Q)) (rootSet X) none) : Wt (Tm P Q u m) X = 0 := by
  set X' := rootSet X with hX'
  set K := comp (ovl (Qo P Q)) X' none with hK
  have hnK : none ∈ K := mem_comp_root (Finset.mem_insert_self _ _)
  set X1 := X.filter (fun i => some i ∈ K) with hX1
  have hX1s : X1 ⊆ X := Finset.filter_subset _ _
  have hne : (X \ X1).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hcon
    apply hX
    have hKX : K = X' := by
      refine le_antisymm (comp_subset _ _) ?_
      intro o ho
      rcases Finset.mem_insert.1 ho with h | h
      · rw [h]; exact hnK
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 h
        exact (Finset.mem_filter.1 (hcon hi)).2
    rw [← hKX]; exact comp_conn (Finset.mem_insert_self _ _)
  have hsep := comp_sep (adj := ovl (Qo P Q)) X' none
  have hout : ∀ b ∈ X \ X1, some b ∈ X' \ K := by
    intro b hb
    rw [Finset.mem_sdiff, hX1, Finset.mem_filter] at hb
    refine Finset.mem_sdiff.2 ⟨Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hb.1), ?_⟩
    exact fun h => hb.2 ⟨hb.1, h⟩
  refine Wt_factor_zero _ X X1 hX1s hne fun A hA B hB => ?_
  unfold Tm
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Eline_split P Q u A B ?_ ?_ ?_ j
  · exact (Finset.disjoint_sdiff (s := X1) (t := X)).mono hA hB
  · intro a ha b hb
    have h1 : some a ∈ K := (Finset.mem_filter.1 (hA ha)).2
    exact hsep (some a) h1 (some b) (hout b (hB hb))
  · rw [Finset.disjoint_left]
    intro x hxP hxB
    obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.1 hxB
    exact hsep none hnK (some b) (hout b (hB hb)) (Finset.not_disjoint_iff.2 ⟨x, hxP, hxb⟩)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
theorem cluster_identity (P : Pauli n) (Q : ι → Pauli n) (u : ι → ℂ) (m : ℕ) (S : Finset ι) :
    Tm P Q u m S = ∑ X ∈ S.powerset.filter
      (fun X => X.card < m ∧ Conn (ovl (Qo P Q)) (rootSet X) none), Wt (Tm P Q u m) X := by
  rw [← moebius S (Tm P Q u m)]
  symm
  refine Finset.sum_filter_of_ne fun X _ hne => ⟨?_, ?_⟩
  · by_contra h; exact hne (Wt_Tm_large P Q u m X (by omega))
  · by_contra h; exact hne (Wt_Tm_disconn P Q u m X h)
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
    ∀ {n : ℕ} {ι : Type*} [DecidableEq ι] (P : Pauli n) (Q : ι → Pauli n) (u : ι → ℂ) (m : ℕ) (S : Finset ι),
    Tm P Q u m S = ∑ X ∈ S.powerset.filter
      (fun X => X.card < m ∧ Conn (ovl (Qo P Q)) (rootSet X) none), Wt (Tm P Q u m) X :=
  @LindbladStructLearn.Gibbs.cluster_identity
end LindbladStructLearn.Gibbs
