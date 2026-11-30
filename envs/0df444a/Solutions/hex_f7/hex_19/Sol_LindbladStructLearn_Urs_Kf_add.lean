-- Prove2me | solution 1 for LindbladStructLearn.Urs.Kf_add
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:37:50.131336+00:00
-- url     : https://prove2.me/submissions/bc3403fb-f8db-4bed-902d-2ed1d328384e

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Theorems.hex_2f.hex_f8.Thm_LindbladStructLearn_Urs_Ef_split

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
lemma tens_conjTranspose {n : ℕ} (a : Fin n → Op Bool) :
    (tens a)ᴴ = tens (fun i => (a i)ᴴ) := by
  ext x y
  simp [tens, Matrix.conjTranspose_apply]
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
lemma onePauli_conjTranspose (a : Fin 4) : (onePauli a)ᴴ = onePauli a := by
  ext x y
  fin_cases a <;> cases x <;> cases y <;> simp [onePauli, Matrix.conjTranspose_apply]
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
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma twirl (M : Op Bool) :
    ∑ r : Fin 4, onePauli r * M * onePauli r = (2 * M.trace) • (1 : Op Bool) := by
  ext x y
  simp only [Fin.sum_univ_four, Matrix.add_apply]
  cases x <;> cases y <;>
    simp [onePauli, Matrix.mul_apply, Matrix.trace] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma single_avg (a b c d : Fin 4) :
    (∑ r : Fin 4, ((onePauli a * onePauli r * onePauli b)ᴴ *
        (onePauli c * onePauli r * onePauli d)).trace / 2) / 4 =
      if a = c ∧ b = d then 1 else 0 := by
  have key : ∀ r : Fin 4, ((onePauli a * onePauli r * onePauli b)ᴴ *
        (onePauli c * onePauli r * onePauli d)).trace =
      (onePauli r * (onePauli a * onePauli c) * onePauli r * (onePauli d * onePauli b)).trace := by
    intro r
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, onePauli_conjTranspose,
      onePauli_conjTranspose, onePauli_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (onePauli b)]
    simp only [Matrix.mul_assoc]
  simp_rw [key]
  rw [← Finset.sum_div, ← Matrix.trace_sum, ← Finset.sum_mul, twirl]
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, trace_onePauli_mul, trace_onePauli_mul]
  by_cases h1 : a = c <;> by_cases h2 : b = d
  · subst h1; subst h2; simp; norm_num
  · have h2' : ¬ d = b := fun h => h2 h.symm
    simp [h1, h2, h2']
  · simp [h1, h2]
  · simp [h1, h2]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma paulisOn_eq_piFinset {n : ℕ} (S : Finset (Fin n)) :
    paulisOn S = Fintype.piFinset (fun i => if i ∈ S then (Finset.univ : Finset (Fin 4)) else {0}) := by
  ext R
  rw [paulisOn, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_univ, true_and, support, Finset.subset_iff, Finset.mem_filter]
  constructor
  · intro h i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [hi, if_false, Finset.mem_singleton]
      by_contra hR
      exact hi (h hR)
  · intro h i hi
    by_contra hiS
    have := h i
    simp [hiS] at this
    exact hi this
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma pauliAvg_prod {n : ℕ} (S : Finset (Fin n)) (f : Fin n → Fin 4 → ℂ) :
    pauliAvg S (fun R => ∏ i, f i (R i)) =
      ∏ i, (if i ∈ S then (∑ r, f i r) / 4 else f i 0) := by
  rw [pauliAvg, paulisOn_eq_piFinset, ← Finset.prod_univ_sum]
  have h4 : (4 : ℂ) ^ S.card = ∏ i, (if i ∈ S then (4 : ℂ) else 1) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [h4, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ S <;> simp [hi]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
theorem lemma_2_8_aux {n : ℕ} (P1 P2 Q1 Q2 : Pauli n) (S : Finset (Fin n))
    (hS : pairSupport (P1, P2) ⊆ S) :
    pauliAvg S (fun R => ntr ((chi P1 P2 (pauliMatrix R))ᴴ * chi Q1 Q2 (pauliMatrix R))) =
      if restrict S Q1 = P1 ∧ restrict S Q2 = P2 ∧ restrict Sᶜ Q1 = restrict Sᶜ Q2 then 1 else 0 := by
  have hP : ∀ i, i ∉ S → P1 i = 0 ∧ P2 i = 0 := by
    intro i hi
    constructor
    · by_contra h
      exact hi (hS (by simp [pairSupport, support, h]))
    · by_contra h
      exact hi (hS (by simp [pairSupport, support, h]))
  have hexpr : ∀ R : Pauli n, ntr ((chi P1 P2 (pauliMatrix R))ᴴ * chi Q1 Q2 (pauliMatrix R)) =
      ∏ i, ((onePauli (P1 i) * onePauli (R i) * onePauli (P2 i))ᴴ *
        (onePauli (Q1 i) * onePauli (R i) * onePauli (Q2 i))).trace / 2 := by
    intro R
    simp only [chi, pauliMatrix_eq_tens, tens_mul, tens_conjTranspose, ntr_tens]
  simp_rw [hexpr]
  rw [pauliAvg_prod S (fun i r => ((onePauli (P1 i) * onePauli r * onePauli (P2 i))ᴴ *
        (onePauli (Q1 i) * onePauli r * onePauli (Q2 i))).trace / 2)]
  have hfac : ∀ i, (if i ∈ S then (∑ r, ((onePauli (P1 i) * onePauli r * onePauli (P2 i))ᴴ *
        (onePauli (Q1 i) * onePauli r * onePauli (Q2 i))).trace / 2) / 4 else
        ((onePauli (P1 i) * onePauli 0 * onePauli (P2 i))ᴴ *
        (onePauli (Q1 i) * onePauli 0 * onePauli (Q2 i))).trace / 2) =
      if (if i ∈ S then (P1 i = Q1 i ∧ P2 i = Q2 i) else Q1 i = Q2 i) then 1 else 0 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, if_true]
      exact single_avg _ _ _ _
    · simp only [hi, if_false]
      obtain ⟨h1, h2⟩ := hP i hi
      rw [h1, h2, onePauli_zero]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one]
      rw [trace_onePauli_mul]
      by_cases h : Q1 i = Q2 i <;> simp [h]
  simp_rw [hfac]
  rw [Finset.prod_boole]
  congr 1
  apply propext
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · funext i
      by_cases hi : i ∈ S
      · have := h i; simp [hi] at this; simp [restrict, hi, this.1]
      · simp [restrict, hi, (hP i hi).1]
    · funext i
      by_cases hi : i ∈ S
      · have := h i; simp [hi] at this; simp [restrict, hi, this.2]
      · simp [restrict, hi, (hP i hi).2]
    · funext i
      by_cases hi : i ∈ S
      · simp [restrict, hi]
      · have := h i; simp [hi] at this; simp [restrict, hi, this]
  · rintro ⟨h1, h2, h3⟩ i
    by_cases hi : i ∈ S
    · have e1 := congrFun h1 i
      have e2 := congrFun h2 i
      simp [restrict, hi] at e1 e2
      simp [hi, e1, e2]
    · have e3 := congrFun h3 i
      simp [restrict, hi] at e3
      simp [hi, e3]
end LindbladStructLearn.FourierAux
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
lemma pauliMatrix_conjTranspose (P : Pauli n) : (pauliMatrix P)ᴴ = pauliMatrix P := by
  rw [pauliMatrix_eq_tens, tens_conjTranspose]
  simp_rw [onePauli_conjTranspose]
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
lemma applySuper_sub {I : Type*} [Fintype I] [DecidableEq I] (g h : Super I I) (X : Op I) :
    applySuper (g - h) X = applySuper g X - applySuper h X := by
  ext i j
  simp [applySuper, sub_mul, Finset.sum_sub_distrib]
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
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma applySuper_lr (a b X : Op (Qubits n)) : applySuper (leftRight a b) X = a * X * b := by
  ext i j
  simp only [applySuper, leftRight, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
end LindbladStructLearn.Supplement.H513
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
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_empty (E : Finset α → ℂ) : urs E ∅ = 0 := by
  rw [urs, dif_neg (by simp)]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_unfold (E : Finset α → ℂ) (S : Finset α) (hS : S.Nonempty) :
    urs E S = E S - ∑ V ∈ S.powerset.filter (fun V => V ≠ S ∧ S.min' hS ∈ V), urs E V * E (S \ V) := by
  rw [urs, dif_pos hS]
  congr 1
  exact Finset.sum_attach _ (fun V => urs E V * E (S \ V))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_rec (E : Finset α → ℂ) (h0 : E ∅ = 1) (S : Finset α) (hS : S.Nonempty) :
    E S = ∑ V ∈ S.powerset.filter (fun V => S.min' hS ∈ V), urs E V * E (S \ V) := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun V => V = S)]
  have e1 : (S.powerset.filter (fun V => S.min' hS ∈ V)).filter (fun V => V = S) = {S} := by
    ext V
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; rw [h]; exact ⟨⟨subset_rfl, Finset.min'_mem S hS⟩, rfl⟩
  have e2 : (S.powerset.filter (fun V => S.min' hS ∈ V)).filter (fun V => ¬ V = S) =
      S.powerset.filter (fun V => V ≠ S ∧ S.min' hS ∈ V) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun V _ => ?_
    exact and_comm
  rw [e1, e2, Finset.sum_singleton, sdiff_self, Finset.bot_eq_empty, h0, mul_one,
    urs_unfold E S hS]
  ring
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_congr (E E' : Finset α → ℂ) (S : Finset α) (h : ∀ U ⊆ S, E U = E' U) :
    urs E S = urs E' S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S.Nonempty
    · rw [urs_unfold E S hS, urs_unfold E' S hS, h S subset_rfl]
      congr 1
      refine Finset.sum_congr rfl fun V hV => ?_
      simp only [Finset.mem_filter, Finset.mem_powerset] at hV
      have hss : V ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hV.1, hV.2.1⟩
      rw [ih V hss (fun U hU => h U (hU.trans hV.1)), h (S \ V) Finset.sdiff_subset]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS; rw [urs_empty, urs_empty]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_of_vanish (E : Finset α → ℂ) (S : Finset α) (h : ∀ U ⊆ S, U.Nonempty → E U = 0) :
    urs E S = 0 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S.Nonempty
    · rw [urs_unfold E S hS, h S subset_rfl hS, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun V hV => ?_
      simp only [Finset.mem_filter, Finset.mem_powerset] at hV
      have hss : V ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hV.1, hV.2.1⟩
      rw [ih V hss (fun U hU hne => h U (hU.trans hV.1) hne), zero_mul]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS; exact urs_empty E
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_sub_self (E : Finset α → ℂ) (S : Finset α) (hS : S.Nonempty)
    (h : ∀ U ⊆ S, U.Nonempty → U ≠ S → E U = 0) : urs E S = E S := by
  rw [urs_unfold E S hS, sub_eq_self]
  refine Finset.sum_eq_zero fun V hV => ?_
  simp only [Finset.mem_filter, Finset.mem_powerset] at hV
  have hss : V ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hV.1, hV.2.1⟩
  rw [urs_of_vanish E V (fun U hU hne => h U (hU.trans hV.1) hne
    (fun hUS => (hss.trans_le' (hUS ▸ hU)).ne rfl)), zero_mul]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_split_step (E : Finset α → ℂ) (h0 : E ∅ = 1) (S X U : Finset α) (hUS : U ⊆ S)
    (hmul : ∀ U' ⊆ S, E U' = E (U' ∩ X) * E (U' \ X))
    (hU1 : (U ∩ X).Nonempty) (hU2 : (U \ X).Nonempty) (hU : U.Nonempty) (hr : U.min' hU ∈ X)
    (IH : ∀ V ⊂ U, (V ∩ X).Nonempty → (V \ X).Nonempty → urs E V = 0) : urs E U = 0 := by
  set r := U.min' hU with hrdef
  have hrU : r ∈ U := U.min'_mem hU
  have hUX : ¬ U ⊆ X := by
    obtain ⟨x, hx⟩ := hU2
    rw [Finset.mem_sdiff] at hx
    exact fun h => hx.2 (h hx.1)
  have key := urs_rec E h0 U hU
  have hterm : ∀ V ∈ U.powerset.filter (fun V => r ∈ V), urs E V * E (U \ V) =
      (if V = U then urs E U else 0) +
        (if V ⊆ X then urs E V * E ((U ∩ X) \ V) * E (U \ X) else 0) := by
    intro V hV
    simp only [Finset.mem_filter, Finset.mem_powerset] at hV
    by_cases hVU : V = U
    · subst hVU
      rw [if_pos rfl, if_neg hUX, sdiff_self, Finset.bot_eq_empty, h0]; ring
    · rw [if_neg hVU, zero_add]
      by_cases hVX : V ⊆ X
      · rw [if_pos hVX, hmul (U \ V) (Finset.sdiff_subset.trans hUS)]
        have s1 : (U \ V) ∩ X = (U ∩ X) \ V := by
          ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
        have s2 : (U \ V) \ X = U \ X := by
          ext x; simp only [Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩; exact ⟨⟨h1, fun h => h3 (hVX h)⟩, h3⟩
        rw [s1, s2]; ring
      · rw [if_neg hVX]
        have hss : V ⊂ U := Finset.ssubset_iff_subset_ne.2 ⟨hV.1, hVU⟩
        have h1 : (V ∩ X).Nonempty := ⟨r, Finset.mem_inter.2 ⟨hV.2, hr⟩⟩
        have h2 : (V \ X).Nonempty := by
          rw [Finset.not_subset] at hVX
          obtain ⟨x, hx, hxX⟩ := hVX
          exact ⟨x, Finset.mem_sdiff.2 ⟨hx, hxX⟩⟩
        rw [IH V hss h1 h2, zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    Finset.sum_ite_eq' _ U (fun _ => urs E U), if_pos (by simp [hrU]), ← Finset.sum_filter] at key
  have hfil : (U.powerset.filter (fun V => r ∈ V)).filter (fun V => V ⊆ X) =
      (U ∩ X).powerset.filter (fun V => (U ∩ X).min' hU1 ∈ V) := by
    have hm : (U ∩ X).min' hU1 = r := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_inter.2 ⟨hrU, hr⟩)
      · exact Finset.min'_le _ _ (Finset.mem_inter.1 ((U ∩ X).min'_mem hU1)).1
    rw [hm, Finset.filter_filter]
    ext V
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
    tauto
  rw [hfil, ← Finset.sum_mul, ← urs_rec E h0 (U ∩ X) hU1, ← hmul U hUS] at key
  linear_combination -key
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
theorem urs_split (E : Finset α → ℂ) (h0 : E ∅ = 1) (S W : Finset α)
    (hmul : ∀ U ⊆ S, E U = E (U ∩ W) * E (U \ W))
    (h1 : (S ∩ W).Nonempty) (h2 : (S \ W).Nonempty) : urs E S = 0 := by
  suffices H : ∀ U, U ⊆ S → (U ∩ W).Nonempty → (U \ W).Nonempty → urs E U = 0 from
    H S subset_rfl h1 h2
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hUS hU1 hU2
    have hU : U.Nonempty := hU1.mono Finset.inter_subset_left
    by_cases hr : U.min' hU ∈ W
    · exact urs_split_step E h0 S W U hUS hmul hU1 hU2 hU hr
        (fun V hV a b => ih V hV (hV.subset.trans hUS) a b)
    · have hA : ∀ U' ⊆ S, U' ∩ (S \ W) = U' \ W := by
        intro U' hU'; ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨a, -, c⟩; exact ⟨a, c⟩
        · rintro ⟨a, c⟩; exact ⟨a, hU' a, c⟩
      have hB : ∀ U' ⊆ S, U' \ (S \ W) = U' ∩ W := by
        intro U' hU'; ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨a, c⟩; exact ⟨a, by by_contra hw; exact c ⟨hU' a, hw⟩⟩
        · rintro ⟨a, c⟩; exact ⟨a, fun h => h.2 c⟩
      refine urs_split_step E h0 S (S \ W) U hUS ?_ ?_ ?_ hU ?_ ?_
      · intro U' hU'; rw [hA U' hU', hB U' hU', mul_comm]; exact hmul U' hU'
      · rw [hA U hUS]; exact hU2
      · rw [hB U hUS]; exact hU1
      · exact Finset.mem_sdiff.2 ⟨hUS (U.min'_mem hU), hr⟩
      · intro V hV a b
        have hVS : V ⊆ S := hV.subset.trans hUS
        rw [hA V hVS] at a; rw [hB V hVS] at b
        exact ih V hV hVS b a
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma applySuper_one (X : Op (Qubits n)) : applySuper (1 : Super (Qubits n) (Qubits n)) X = X := by
  ext i j
  simp only [applySuper, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · simp
  · intro r _ hr; simp [Ne.symm hr]
  · simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Ef_empty (t : ℝ) (y : ι → ℂ) (Q : Pauli n × Pauli n) :
    Ef T t y ∅ Q = if Q.1 = 0 ∧ Q.2 = 0 then 1 else 0 := by
  unfold Ef Lsum
  rw [Finset.sum_empty, smul_zero, NormedSpace.exp_zero]
  unfold locFourier
  have e : ∀ R : Pauli n, applySuper (1 : Super (Qubits n) (Qubits n)) (pauliMatrix R) =
      chi 0 0 (pauliMatrix R) := by
    intro R; rw [applySuper_one]; simp [chi, pauliMatrix_zero]
  simp_rw [e]
  rw [lemma_2_8_aux Q.1 Q.2 0 0 (pairSupport Q) (by simp)]
  have hr : ∀ S : Finset (Fin n), restrict S (0 : Pauli n) = 0 := by
    intro S; funext i; simp [restrict]
  simp only [hr, true_and, and_true]
  by_cases h1 : Q.1 = 0 <;> by_cases h2 : Q.2 = 0 <;> simp [h1, h2, eq_comm]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma applySuper_oneD (X : Op (Qubits n)) : applySuper (1 : Super (Qubits n) (Qubits n)) X = X := by
  funext i j
  simp only [applySuper, Matrix.one_apply, Prod.ext_iff]
  rw [Finset.sum_eq_single i (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
  rw [Finset.sum_eq_single j (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
  simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma applySuper_Lt (P : Pauli n × Pauli n) (X : Op (Qubits n)) :
    applySuper (Lt P) X = pauliMatrix P.1 * X * pauliMatrix P.2 -
      (1 / 2 : ℂ) • (pauliMatrix P.2 * pauliMatrix P.1 * X + X * (pauliMatrix P.2 * pauliMatrix P.1)) := by
  rw [Lt, applySuper_sub, applySuper_smul, applySuper_add, applySuper_lr, applySuper_lr, applySuper_lr,
    Matrix.mul_one, Matrix.one_mul]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma chi_conjTranspose (P1 P2 R : Pauli n) :
    (chi P1 P2 (pauliMatrix R))ᴴ = pauliMatrix P2 * pauliMatrix R * pauliMatrix P1 := by
  simp only [chi, Matrix.conjTranspose_mul, pauliMatrix_conjTranspose, mul_assoc]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma ntr_sub' (a b : Op (Qubits n)) : ntr (a - b) = ntr a - ntr b := by
  simp [ntr, Matrix.trace_sub, sub_div]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma Lt_mem_Ann (P : Pauli n × Pauli n) : Lt P ∈ Ann := by
  intro X
  rw [applySuper_Lt, ntr_sub', ntr_smul, ntr_add]
  have e1 : ntr (pauliMatrix P.1 * X * pauliMatrix P.2) = ntr (pauliMatrix P.2 * pauliMatrix P.1 * X) := by
    unfold ntr; rw [Matrix.trace_mul_comm, ← mul_assoc]
  have e2 : ntr (X * (pauliMatrix P.2 * pauliMatrix P.1)) = ntr (pauliMatrix P.2 * pauliMatrix P.1 * X) := by
    unfold ntr; rw [Matrix.trace_mul_comm]
  rw [e1, e2]; ring
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma mul_mem_Ann {g : Super (Qubits n) (Qubits n)} (hg : g ∈ Ann) (h : Super (Qubits n) (Qubits n)) :
    g * h ∈ Ann := fun X => by rw [applySuper_mul]; exact hg _
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma exp_sub_one_mem_Ann {g : Super (Qubits n) (Qubits n)} (hg : g ∈ Ann) :
    NormedSpace.exp g - 1 ∈ Ann := by
  let _ : NormedRing (Super (Qubits n) (Qubits n)) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Super (Qubits n) (Qubits n)) := Matrix.linftyOpNormedAlgebra
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) g
  have hc : IsClosed ((Ann (n := n)) : Set (Super (Qubits n) (Qubits n))) :=
    Submodule.closed_of_finiteDimensional (Ann (n := n))
  have ht := ((Filter.tendsto_add_atTop_iff_nat 1).2 h1.tendsto_sum_nat).sub_const 1
  refine hc.mem_of_tendsto ht (Filter.Eventually.of_forall fun m => ?_)
  simp only [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    add_sub_cancel_right]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  rw [pow_succ']; exact mul_mem_Ann hg _
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma Ef_triv (T : ι → Pauli n × Pauli n) (t : ℝ) (y : ι → ℂ) (Y : Finset ι) :
    Ef T t y Y (0, 0) = 1 := by
  have hL : (t : ℂ) • Lsum T y Y ∈ Ann :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Lt_mem_Ann _))
  have hE := exp_sub_one_mem_Ann hL
  have hs : pairSupport ((0, 0) : Pauli n × Pauli n) = ∅ := by
    simp [pairSupport, support_zero']
  have hp : paulisOn (∅ : Finset (Fin n)) = {0} := by
    ext R; simp only [paulisOn, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.subset_empty, Finset.mem_singleton]
    constructor
    · intro h; funext i; by_contra hi
      have : i ∈ support R := (mem_support_iff _ _).2 hi
      rw [h] at this; simp at this
    · rintro rfl; exact support_zero'
  unfold Ef locFourier pauliAvg
  rw [hs, hp, Finset.sum_singleton, Finset.card_empty, pow_zero, div_one, chi_conjTranspose,
    pauliMatrix_zero, one_mul, mul_one, one_mul]
  have := hE 1
  rw [applySuper_sub, ntr_sub', applySuper_oneD, ntr_one', sub_eq_zero] at this
  exact this
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
lemma restrict_restrict (U V : Finset (Fin n)) (P : Pauli n) :
    restrict V (restrict U P) = restrict (U ∩ V) P := by
  funext i; simp only [restrict, Finset.mem_inter]; by_cases hU : i ∈ U <;> by_cases hV : i ∈ V <;> simp [hU, hV]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
lemma rpair_rpair (U V : Finset (Fin n)) (Q : Pauli n × Pauli n) :
    rpair V (rpair U Q) = rpair (U ∩ V) Q := by
  simp only [rpair, restrict_restrict]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
lemma rpair_eq_zero {U : Finset (Fin n)} {Q : Pauli n × Pauli n} (h : Disjoint U (pairSupport Q)) :
    rpair U Q = (0, 0) := by
  simp only [rpair, Prod.mk.injEq]
  constructor <;> funext i <;> simp only [restrict, Pi.zero_apply] <;> split_ifs with hi
  · by_contra hne
    exact Finset.disjoint_left.1 h hi (Finset.mem_union_left _ (by simp [support, hne]))
  · rfl
  · by_contra hne
    exact Finset.disjoint_left.1 h hi (Finset.mem_union_right _ (by simp [support, hne]))
  · rfl
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
lemma rpair_ne_zero {U : Finset (Fin n)} {Q : Pauli n × Pauli n} {s : Fin n} (hs : s ∈ pairSupport Q)
    (hU : s ∈ U) : ¬ ((rpair U Q).1 = 0 ∧ (rpair U Q).2 = 0) := by
  rintro ⟨h1, h2⟩
  rcases Finset.mem_union.1 hs with h | h
  · have := congrFun h1 s; simp only [rpair, restrict, if_pos hU, Pi.zero_apply] at this
    simp [support, this] at h
  · have := congrFun h2 s; simp only [rpair, restrict, if_pos hU, Pi.zero_apply] at this
    simp [support, this] at h
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma sub_tsupp {A : Finset ι} {a : ι} (ha : a ∈ A) : pairSupport (T a) ⊆ tsupp T A := by
  intro i hi; exact Finset.mem_biUnion.2 ⟨a, ha, hi⟩
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma tsupp_disj {A B : Finset ι} (h : Sep2 T A B) :
    ∀ b ∈ B, Disjoint (pairSupport (T b)) (tsupp T A) := by
  intro b hb
  rw [Finset.disjoint_right]
  intro i hi hib
  obtain ⟨a, ha, hia⟩ := Finset.mem_biUnion.1 hi
  exact Finset.disjoint_left.1 (h a ha b hb) hia hib
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Ef_empty_rpair (t : ℝ) (y : ι → ℂ) (U : Finset (Fin n)) (Q : Pauli n × Pauli n) :
    Ef T t y ∅ (rpair U Q) = if Disjoint U (pairSupport Q) then 1 else 0 := by
  rw [Ef_empty]
  by_cases h : Disjoint U (pairSupport Q)
  · rw [if_pos h, rpair_eq_zero h, if_pos ⟨rfl, rfl⟩]
  · rw [if_neg h, if_neg]
    obtain ⟨s, hsU, hsQ⟩ := Finset.not_disjoint_iff.1 h
    exact rpair_ne_zero hsQ hsU
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Kf_empty (t : ℝ) (y : ι → ℂ) (Q : Pauli n × Pauli n) : Kf T t y ∅ Q = 0 := by
  unfold Kf
  apply urs_of_vanish
  intro U hU hne
  rw [Ef_empty_rpair, if_neg]
  obtain ⟨s, hs⟩ := hne
  exact Finset.not_disjoint_iff.2 ⟨s, hs, hU hs⟩
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Ef_split_rpair (t : ℝ) (y : ι → ℂ) (A B : Finset ι) (hd : Disjoint A B) (V : Finset (Fin n))
    (hA : ∀ a ∈ A, pairSupport (T a) ⊆ V) (hB : ∀ b ∈ B, Disjoint (pairSupport (T b)) V)
    (U : Finset (Fin n)) (Q : Pauli n × Pauli n) :
    Ef T t y (A ∪ B) (rpair U Q) =
      Ef T t y A (rpair (U ∩ V) Q) * Ef T t y B (rpair (U \ V) Q) := by
  rw [Ef_split T t y A B hd V hA hB, rpair_rpair, rpair_rpair,
    show U ∩ (Finset.univ \ V) = U \ V by ext i; simp [Finset.mem_sdiff, Finset.mem_inter]]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Kf_untouched (t : ℝ) (y : ι → ℂ) (Y : Finset ι) (Q : Pauli n × Pauli n) (s : Fin n)
    (hs : s ∈ pairSupport Q) (hsY : s ∉ tsupp T Y) : Kf T t y Y Q = 0 := by
  unfold Kf
  set V : Finset (Fin n) := Finset.univ \ {s} with hV
  have hA : ∀ a ∈ Y, pairSupport (T a) ⊆ V := by
    intro a ha i hi
    simp only [hV, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    rintro rfl; exact hsY (sub_tsupp T ha hi)
  have hE : ∀ U : Finset (Fin n), Ef T t y Y (rpair U Q) =
      Ef T t y Y (rpair (U \ {s}) Q) * (if s ∈ U then 0 else 1) := by
    intro U
    have h := Ef_split_rpair T t y Y ∅ (Finset.disjoint_empty_right _) V hA (by simp) U Q
    rw [Finset.union_empty] at h
    rw [h]
    have e1 : U ∩ V = U \ {s} := by ext i; simp [hV, Finset.mem_sdiff]
    have e2 : U \ V = U ∩ {s} := by ext i; simp [hV, Finset.mem_sdiff, Finset.mem_inter]
    rw [e1, e2, Ef_empty_rpair]
    congr 1
    by_cases hsU : s ∈ U
    · rw [if_pos hsU, if_neg]
      rw [Finset.not_disjoint_iff]; exact ⟨s, by simp [hsU], hs⟩
    · rw [if_neg hsU, if_pos]
      rw [Finset.disjoint_left]; intro i hi; simp only [Finset.mem_inter, Finset.mem_singleton] at hi
      exact absurd (hi.2 ▸ hi.1) hsU
  by_cases hS : (pairSupport Q \ {s}).Nonempty
  · apply urs_split _ (by rw [rpair_eq_zero (Finset.disjoint_empty_left _)]; exact Ef_triv T t y Y)
      (pairSupport Q) {s}
    · intro U _
      have h1 := hE U
      have h2 := hE (U ∩ {s})
      have e3 : (U ∩ {s}) \ {s} = (∅ : Finset (Fin n)) := by ext i; simp
      rw [e3, rpair_eq_zero (Finset.disjoint_empty_left _), Ef_triv, one_mul] at h2
      rw [h1, h2]
      by_cases hsU : s ∈ U
      · simp [hsU]
      · simp [hsU, mul_comm]
    · exact ⟨s, by simp [hs]⟩
    · exact hS
  · have hSs : pairSupport Q = {s} := by
      apply Finset.eq_singleton_iff_unique_mem.2 ⟨hs, fun x hx => ?_⟩
      by_contra hxs; exact hS ⟨x, by simp [hx, hxs]⟩
    rw [hSs, urs_sub_self _ _ ⟨s, Finset.mem_singleton_self s⟩]
    · rw [hE, if_pos (Finset.mem_singleton_self s), mul_zero]
    · intro U hU hne hUs
      rcases Finset.subset_singleton_iff.1 hU with h | h
      · exact absurd h hne.ne_empty
      · exact absurd h hUs
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Kf_far (t : ℝ) (y : ι → ℂ) (A B : Finset ι) (hd : Disjoint A B) (hs : Sep2 T A B)
    (Q : Pauli n × Pauli n) (hQ : Disjoint (tsupp T A) (pairSupport Q)) :
    Kf T t y (A ∪ B) Q = Kf T t y B Q := by
  unfold Kf
  apply urs_congr
  intro U hU
  have hUA : Disjoint (U ∩ tsupp T A) (pairSupport Q) := by
    rw [Finset.disjoint_left]; intro i hi hiQ
    exact Finset.disjoint_left.1 hQ (Finset.mem_inter.1 hi).2 hiQ
  have heq : U \ tsupp T A = U := by
    ext i; simp only [Finset.mem_sdiff]
    exact ⟨fun h => h.1, fun hi => ⟨hi, fun hiA => Finset.disjoint_left.1 hQ hiA (hU hi)⟩⟩
  rw [Ef_split_rpair T t y A B hd (tsupp T A) (fun a ha => sub_tsupp T ha) (tsupp_disj T hs) U Q,
    rpair_eq_zero hUA, Ef_triv, one_mul, heq]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Sep2_symm {A B : Finset ι} (h : Sep2 T A B) : Sep2 T B A :=
  fun b hb a ha => (h a ha b hb).symm
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
theorem Kf_add (t : ℝ) (y : ι → ℂ) (A B : Finset ι) (hd : Disjoint A B) (hs : Sep2 T A B)
    (Q : Pauli n × Pauli n) :
    Kf T t y (A ∪ B) Q = Kf T t y A Q + Kf T t y B Q - Kf T t y ∅ Q := by
  rw [Kf_empty, sub_zero]
  by_cases hA : Disjoint (tsupp T A) (pairSupport Q)
  · rw [Kf_far T t y A B hd hs Q hA]
    have := Kf_far T t y A ∅ (Finset.disjoint_empty_right _) (fun _ _ _ hb => absurd hb (by simp)) Q hA
    rw [Finset.union_empty, Kf_empty] at this
    rw [this, zero_add]
  by_cases hB : Disjoint (tsupp T B) (pairSupport Q)
  · rw [Finset.union_comm, Kf_far T t y B A hd.symm (Sep2_symm T hs) Q hB]
    have := Kf_far T t y B ∅ (Finset.disjoint_empty_right _) (fun _ _ _ hb => absurd hb (by simp)) Q hB
    rw [Finset.union_empty, Kf_empty] at this
    rw [this, add_zero]
  
  obtain ⟨a, haA, haQ⟩ := Finset.not_disjoint_iff.1 hA
  obtain ⟨b, hbB, hbQ⟩ := Finset.not_disjoint_iff.1 hB
  have hbA : b ∉ tsupp T A := fun h => Finset.disjoint_left.1
    (tsupp_disj T hs _ (Finset.mem_biUnion.1 hbB).choose_spec.1)
    (Finset.mem_biUnion.1 hbB).choose_spec.2 h
  have haB : a ∉ tsupp T B := fun h => Finset.disjoint_left.1
    (tsupp_disj T (Sep2_symm T hs) _ (Finset.mem_biUnion.1 haA).choose_spec.1)
    (Finset.mem_biUnion.1 haA).choose_spec.2 h
  rw [Kf_untouched T t y A Q b hbQ hbA, Kf_untouched T t y B Q a haQ haB, add_zero]
  
  unfold Kf
  have hmulE : ∀ U : Finset (Fin n), Ef T t y (A ∪ B) (rpair U Q) =
      Ef T t y A (rpair (U ∩ tsupp T A) Q) * Ef T t y B (rpair (U \ tsupp T A) Q) :=
    fun U => Ef_split_rpair T t y A B hd (tsupp T A) (fun a ha => sub_tsupp T ha) (tsupp_disj T hs) U Q
  apply urs_split _ (by rw [rpair_eq_zero (Finset.disjoint_empty_left _)]; exact Ef_triv T t y _)
    (pairSupport Q) (tsupp T A)
  · intro U _
    rw [hmulE U, hmulE (U ∩ tsupp T A), hmulE (U \ tsupp T A)]
    have e1 : (U ∩ tsupp T A) ∩ tsupp T A = U ∩ tsupp T A := by ext i; simp
    have e2 : (U ∩ tsupp T A) \ tsupp T A = (∅ : Finset (Fin n)) := by ext i; simp
    have e3 : (U \ tsupp T A) ∩ tsupp T A = (∅ : Finset (Fin n)) := by ext i; simp
    have e4 : (U \ tsupp T A) \ tsupp T A = U \ tsupp T A := by ext i; simp
    rw [e1, e2, e3, e4, rpair_eq_zero (Finset.disjoint_empty_left _), Ef_triv, Ef_triv, mul_one,
      one_mul]
  · exact ⟨a, Finset.mem_inter.2 ⟨haQ, haA⟩⟩
  · exact ⟨b, Finset.mem_sdiff.2 ⟨hbQ, hbA⟩⟩
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
theorem _root_.solution :
    ∀ {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n) (t : ℝ) (y : ι → ℂ) (A B : Finset ι) (hd : Disjoint A B) (hs : Sep2 T A B)
    (Q : Pauli n × Pauli n),
    Kf T t y (A ∪ B) Q = Kf T t y A Q + Kf T t y B Q - Kf T t y ∅ Q :=
  @LindbladStructLearn.Urs.Kf_add
end LindbladStructLearn.Urs
