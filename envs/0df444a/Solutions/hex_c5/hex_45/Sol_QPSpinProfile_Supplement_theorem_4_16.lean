-- Prove2me | solution 1 for QPSpinProfile.Supplement.theorem_4_16
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:18:04.505158+00:00
-- url     : https://prove2.me/submissions/54df2ab7-aa37-4cea-b52b-ba5fd688a938

import Mathlib
import Definitions.hex_44.hex_53.Def_QPSpinProfile_Supplement_IsClifford
import Definitions.hex_48.hex_db.Def_QPSpinProfile_Supplement_revmagClean
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_f7.hex_73.Def_QPSpinProfile_maxEnergy
import Definitions.hex_f9.hex_1f.Def_QPSpinProfile_coverNum
import Theorems.hex_b8.hex_b2.Thm_QPSpinProfile_theorem_1_2

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.T416

open Matrix QPSpinProfile QPSpinProfile.Supplement
open scoped Kronecker

abbrev V (M : ℕ) := Fin M → ZMod 2 × ZMod 2

def letter (a : ZMod 2 × ZMod 2) : Fin 4 :=
  if a = (0,0) then 0 else if a = (1,0) then 1 else if a = (1,1) then 2 else 3

def lab (k : Fin 4) : ZMod 2 × ZMod 2 :=
  if k = 0 then (0,0) else if k = 1 then (1,0) else if k = 2 then (1,1) else (0,1)

lemma letter_lab (k : Fin 4) : letter (lab k) = k := by
  fin_cases k <;> decide

noncomputable def pm (a : ZMod 2 × ZMod 2) : Matrix (Fin 2) (Fin 2) ℂ := pauliMat (letter a)

def sgn (s : ZMod 2) : ℂ := if s = 0 then 1 else -1

lemma zmod2_cases (s : ZMod 2) : s = 0 ∨ s = 1 := by
  revert s; decide

lemma sgn_add (s t : ZMod 2) : sgn (s + t) = sgn s * sgn t := by
  have h2 : (1:ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl <;>
    simp [sgn, h2]

lemma sgn_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, sgn_add, ih]

def sp1 (a b : ZMod 2 × ZMod 2) : ZMod 2 := a.1 * b.2 + a.2 * b.1

lemma cases4 (a : ZMod 2 × ZMod 2) : a = (0,0) ∨ a = (1,0) ∨ a = (1,1) ∨ a = (0,1) := by
  revert a; decide

lemma pm00 : pm (0,0) = 1 := by
  have : letter (0,0) = 0 := by decide
  simp [pm, this, pauliMat]
lemma pm10 : pm (1,0) = !![0, 1; 1, 0] := by
  have : letter (1,0) = 1 := by decide
  simp [pm, this, pauliMat]
lemma pm11 : pm (1,1) = !![0, -Complex.I; Complex.I, 0] := by
  have : letter (1,1) = 2 := by decide
  simp [pm, this, pauliMat]
lemma pm01 : pm (0,1) = !![1, 0; 0, -1] := by
  have : letter (0,1) = 3 := by decide
  simp [pm, this, pauliMat]
lemma pm0 : pm 0 = 1 := pm00

noncomputable def ph1 (a b : ZMod 2 × ZMod 2) : ℂ := (pm a * pm b * pm (a+b)) 0 0

lemma pm_facts (a b : ZMod 2 × ZMod 2) :
    pm a * pm b = ph1 a b • pm (a+b) ∧ (ph1 a b)^4 = 1 ∧
    pm a * pm b = sgn (sp1 a b) • (pm b * pm a) := by
  have h2 : (1:ZMod 2) + 1 = 0 := by decide
  have h10 : (1:ZMod 2) ≠ 0 := by decide
  have hI4 : Complex.I^4 = 1 := Complex.I_pow_four
  rcases cases4 a with rfl | rfl | rfl | rfl <;>
  rcases cases4 b with rfl | rfl | rfl | rfl <;>
  · simp only [ph1, sp1, Prod.mk_add_mk, add_zero, zero_add, mul_zero, zero_mul, mul_one, h2,
      pm00, pm10, pm11, pm01, sgn, h10, if_true, if_false]
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num [pow_succ, Complex.I_mul_I]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma pm_herm (a : ZMod 2 × ZMod 2) : (pm a)ᴴ = pm a := by
  rcases cases4 a with rfl | rfl | rfl | rfl <;>
  · simp only [pm00, pm10, pm11, pm01]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

lemma pm_sq (a : ZMod 2 × ZMod 2) : pm a * pm a = 1 := by
  rcases cases4 a with rfl | rfl | rfl | rfl <;>
  · simp only [pm00, pm10, pm11, pm01]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma pm_trace (a b : ZMod 2 × ZMod 2) :
    (pm a * pm b).trace = if a = b then 2 else 0 := by
  have h10 : (1:ZMod 2) ≠ 0 := by decide
  have h01 : (0:ZMod 2) ≠ 1 := by decide
  rcases cases4 a with rfl | rfl | rfl | rfl <;>
  rcases cases4 b with rfl | rfl | rfl | rfl <;>
  · simp only [pm00, pm10, pm11, pm01, Prod.mk.injEq, h10, h01, and_true, and_false, and_self, if_true, if_false]
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-! ### tensor products -/

def tp {M : ℕ} (f : Fin M → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Qubits M) (Qubits M) ℂ :=
  Matrix.of fun x y => ∏ i, f i (x i) (y i)

lemma tp_mul {M : ℕ} (f g : Fin M → Matrix (Fin 2) (Fin 2) ℂ) :
    tp f * tp g = tp (fun i => f i * g i) := by
  ext x z
  simp only [tp, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun y _ => Finset.prod_mul_distrib.symm

lemma tp_smul {M : ℕ} (c : Fin M → ℂ) (f : Fin M → Matrix (Fin 2) (Fin 2) ℂ) :
    tp (fun i => c i • f i) = (∏ i, c i) • tp f := by
  ext x z
  simp only [tp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.prod_mul_distrib

lemma tp_one {M : ℕ} : tp (fun _ : Fin M => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x z
  simp only [tp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = z
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma tp_conj {M : ℕ} (f : Fin M → Matrix (Fin 2) (Fin 2) ℂ) :
    (tp f)ᴴ = tp (fun i => (f i)ᴴ) := by
  ext x z
  simp only [tp, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

lemma tp_trace {M : ℕ} (f : Fin M → Matrix (Fin 2) (Fin 2) ℂ) :
    (tp f).trace = ∏ i, (f i).trace := by
  simp only [tp, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]

noncomputable def P {M : ℕ} (a : V M) : Matrix (Qubits M) (Qubits M) ℂ := tp (fun i => pm (a i))

lemma pauliOp_eq {M : ℕ} (w : Fin M → Fin 4) : pauliOp w = P (fun i => lab (w i)) := by
  ext x y
  simp only [pauliOp, P, tp, pm, Matrix.of_apply, letter_lab]

noncomputable def ph {M : ℕ} (a b : V M) : ℂ := ∏ i, ph1 (a i) (b i)

def sp {M : ℕ} (a b : V M) : ZMod 2 := ∑ i, sp1 (a i) (b i)

lemma sp_comm {M : ℕ} (a b : V M) : sp a b = sp b a := by
  unfold sp sp1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma P_mul {M : ℕ} (a b : V M) : P a * P b = ph a b • P (a+b) := by
  unfold P ph
  rw [tp_mul, ← tp_smul]
  exact congrArg tp (funext fun i => (pm_facts (a i) (b i)).1)

lemma ph_pow {M : ℕ} (a b : V M) : (ph a b)^4 = 1 := by
  unfold ph
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => (pm_facts (a i) (b i)).2.1

lemma ph_ne {M : ℕ} (a b : V M) : ph a b ≠ 0 := by
  intro h
  have := ph_pow a b
  rw [h] at this
  norm_num at this

lemma P_comm {M : ℕ} (a b : V M) : P a * P b = sgn (sp a b) • (P b * P a) := by
  unfold P sp
  rw [tp_mul, tp_mul, sgn_sum, ← tp_smul]
  exact congrArg tp (funext fun i => (pm_facts (a i) (b i)).2.2)

lemma P_commute {M : ℕ} (a b : V M) (h : sp a b = 0) : P a * P b = P b * P a := by
  rw [P_comm, h]; simp [sgn]

lemma P_zero {M : ℕ} : P (0 : V M) = 1 := by
  unfold P
  simp only [Pi.zero_apply, pm0]
  exact tp_one

lemma P_herm {M : ℕ} (a : V M) : (P a)ᴴ = P a := by
  unfold P; rw [tp_conj]; simp only [pm_herm]

lemma P_sq {M : ℕ} (a : V M) : P a * P a = 1 := by
  unfold P; rw [tp_mul]; simp only [pm_sq]; exact tp_one

lemma P_unitary {M : ℕ} (a : V M) : P a ∈ Matrix.unitaryGroup (Qubits M) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, P_herm, P_sq]

lemma P_trace {M : ℕ} (a b : V M) :
    (P a * P b).trace = if a = b then (2:ℂ)^M else 0 := by
  unfold P
  rw [tp_mul, tp_trace]
  simp only [pm_trace]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma P_inj_smul {M : ℕ} {a b : V M} {c d : ℂ} (hc : c ≠ 0) (h : c • P a = d • P b) : a = b := by
  by_contra hab
  have := congrArg (fun X => (P a * X).trace) h
  simp only [mul_smul_comm, trace_smul, P_trace, if_true, if_neg hab, smul_zero] at this
  exact (smul_ne_zero hc (pow_ne_zero _ two_ne_zero)) this

lemma P_li (M : ℕ) : LinearIndependent ℂ (P : V M → Matrix (Qubits M) (Qubits M) ℂ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have := congrArg (fun X => (P a * X).trace) hg
  simp only [Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul, P_trace, mul_zero,
    trace_zero, smul_eq_mul, mul_ite] at this
  rw [Finset.sum_ite_eq Finset.univ a, if_pos (Finset.mem_univ _)] at this
  exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ two_ne_zero)

lemma P_span (M : ℕ) (A : Matrix (Qubits M) (Qubits M) ℂ) :
    ∃ c : V M → ℂ, A = ∑ a, c a • P a := by
  have hcard : Fintype.card (V M) = Module.finrank ℂ (Matrix (Qubits M) (Qubits M) ℂ) := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one]
    simp only [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    rw [← mul_pow]
  have h := (P_li M).span_eq_top_of_card_eq_finrank' hcard
  have : A ∈ Submodule.span ℂ (Set.range (P : V M → _)) := by rw [h]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
  exact ⟨c, hc.symm⟩

/-! ### embedding of a sub-register -/

section Emb

variable {k M : ℕ} (ι : Fin k ↪ Fin M)

abbrev Co := {i : Fin M // i ∉ Set.range ι}

noncomputable def splitE : Qubits M ≃ Qubits k × (Co ι → Fin 2) := by
  classical
  exact
  { toFun := fun x => (fun j => x (ι j), fun i => x i.1)
    invFun := fun u i => if h : i ∈ Set.range ι then u.1 h.choose else u.2 ⟨i, h⟩
    left_inv := fun x => by
      funext i
      by_cases h : i ∈ Set.range ι
      · simp only [dif_pos h]; rw [h.choose_spec]
      · simp only [dif_neg h]
    right_inv := fun u => by
      refine Prod.ext (funext fun j => ?_) (funext fun i => ?_)
      · have h : ι j ∈ Set.range ι := ⟨j, rfl⟩
        simp only [dif_pos h]
        rw [ι.injective h.choose_spec]
      · simp only [dif_neg i.2] }

lemma splitE_fst (x : Qubits M) : (splitE ι x).1 = fun j => x (ι j) := rfl
lemma splitE_snd (x : Qubits M) : (splitE ι x).2 = fun i => x i.1 := rfl

lemma splitE_zero : splitE ι 0 = (0, 0) := rfl

noncomputable def emb (A : Matrix (Qubits k) (Qubits k) ℂ) : Matrix (Qubits M) (Qubits M) ℂ :=
  (A ⊗ₖ (1 : Matrix (Co ι → Fin 2) (Co ι → Fin 2) ℂ)).submatrix (splitE ι) (splitE ι)

open Classical in
lemma emb_apply (A : Matrix (Qubits k) (Qubits k) ℂ) (x y : Qubits M) :
    emb ι A x y = if (∀ i, i ∉ Set.range ι → x i = y i) then
      A (fun j => x (ι j)) (fun j => y (ι j)) else 0 := by
  have : ((splitE ι x).2 = (splitE ι y).2) ↔ (∀ i, i ∉ Set.range ι → x i = y i) := by
    rw [splitE_snd, splitE_snd, funext_iff]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.1 i.2⟩
  simp only [emb, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    splitE_fst, mul_ite, mul_one, mul_zero]
  exact if_congr this rfl rfl

lemma emb_mul (A B : Matrix (Qubits k) (Qubits k) ℂ) : emb ι (A * B) = emb ι A * emb ι B := by
  unfold emb
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, mul_one]

lemma emb_one : emb ι (1 : Matrix (Qubits k) (Qubits k) ℂ) = 1 := by
  unfold emb
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

lemma emb_conj (A : Matrix (Qubits k) (Qubits k) ℂ) : emb ι Aᴴ = (emb ι A)ᴴ := by
  unfold emb
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

lemma emb_zero_zero (A : Matrix (Qubits k) (Qubits k) ℂ) : emb ι A 0 0 = A 0 0 := by
  simp only [emb, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, splitE_zero,
    Matrix.one_apply_eq, mul_one]

lemma emb_injective : Function.Injective (emb ι) := by
  intro A B h
  ext u v
  have := congrFun₂ h ((splitE ι).symm (u, 0)) ((splitE ι).symm (v, 0))
  simpa [emb] using this

lemma emb_unitary_iff (A : Matrix (Qubits k) (Qubits k) ℂ) :
    emb ι A ∈ Matrix.unitaryGroup (Qubits M) ℂ ↔ A ∈ Matrix.unitaryGroup (Qubits k) ℂ := by
  simp only [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← emb_conj, ← emb_mul]
  constructor
  · intro h
    exact emb_injective ι (h.trans (emb_one ι).symm)
  · intro h; rw [h, emb_one]

lemma emb_list_prod (l : List (Matrix (Qubits k) (Qubits k) ℂ)) :
    emb ι l.prod = (l.map (emb ι)).prod := by
  induction l with
  | nil => simp [emb_one]
  | cons a l ih => rw [List.prod_cons, List.map_cons, List.prod_cons, emb_mul, ih]

lemma P_split (b : V M) : P b = ((P (fun j => b (ι j)) : Matrix (Qubits k) (Qubits k) ℂ) ⊗ₖ
    (Matrix.of fun u v : Co ι → Fin 2 => ∏ i, pm (b i.1) (u i) (v i))).submatrix
      (splitE ι) (splitE ι) := by
  classical
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, P, tp, Matrix.of_apply,
    splitE_fst, splitE_snd]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ Set.range ι)
    (fun i => pm (b i) (x i) (y i))]
  congr 1
  convert (Fintype.prod_equiv (Equiv.ofInjective ι ι.injective)
    (fun j => pm (b (ι j)) (x (ι j)) (y (ι j)))
    (fun i : Set.range ι => pm (b i.1) (x i.1) (y i.1)) (fun j => rfl)).symm

noncomputable def push (b : V k) : V M := Function.extend ι b 0

lemma push_apply (b : V k) (j : Fin k) : push ι b (ι j) = b j := ι.injective.extend_apply _ _ _

lemma push_of_not (b : V k) (i : Fin M) (h : i ∉ Set.range ι) : push ι b i = 0 := by
  unfold push
  rw [Function.extend_apply']
  · rfl
  · exact fun ⟨j, hj⟩ => h ⟨j, hj⟩

lemma push_comp (a : V M) (h : ∀ i, i ∉ Set.range ι → a i = 0) :
    push ι (fun j => a (ι j)) = a := by
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi; rw [push_apply]
  · rw [push_of_not ι _ i hi, h i hi]

lemma P_push (b : V k) : P (push ι b) = emb ι (P b) := by
  rw [P_split ι]
  unfold emb
  have h1 : (fun j => push ι b (ι j)) = b := funext fun j => push_apply ι b j
  have h2 : (Matrix.of fun u v : Co ι → Fin 2 => ∏ i, pm (push ι b i.1) (u i) (v i)) = 1 := by
    ext u v
    simp only [Matrix.of_apply, Matrix.one_apply]
    have h3 : ∀ i : Co ι, push ι b i.1 = 0 := fun i => push_of_not ι b _ i.2
    simp only [h3, pm0, Matrix.one_apply]
    by_cases h : u = v
    · subst h; simp
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [h1, h2]

lemma emb_commute (A : Matrix (Qubits k) (Qubits k) ℂ) (b : V M) (hb : ∀ j, b (ι j) = 0) :
    P b * emb ι A = emb ι A * P b := by
  have h1 : (fun j => b (ι j)) = (0 : V k) := funext hb
  rw [P_split ι b, h1, P_zero]
  unfold emb
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  simp

end Emb

/-! ### supports -/

def Supp {M : ℕ} (Λ : Finset (Fin M)) (A : Matrix (Qubits M) (Qubits M) ℂ) : Prop :=
  ∀ b : V M, (∀ i ∈ Λ, b i = 0) → P b * A = A * P b

lemma Supp.mono {M : ℕ} {Λ Λ' : Finset (Fin M)} {A : Matrix (Qubits M) (Qubits M) ℂ}
    (h : Supp Λ A) (hs : Λ ⊆ Λ') : Supp Λ' A :=
  fun b hb => h b (fun i hi => hb i (hs hi))

lemma Supp.mul {M : ℕ} {Λ : Finset (Fin M)} {A B : Matrix (Qubits M) (Qubits M) ℂ}
    (h : Supp Λ A) (h' : Supp Λ B) : Supp Λ (A * B) := by
  intro b hb
  rw [← mul_assoc, h b hb, mul_assoc, h' b hb, mul_assoc]

lemma Supp.conj {M : ℕ} {Λ : Finset (Fin M)} {A : Matrix (Qubits M) (Qubits M) ℂ}
    (h : Supp Λ A) : Supp Λ Aᴴ := by
  intro b hb
  have := congrArg Matrix.conjTranspose (h b hb)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, P_herm] at this
  exact this.symm

lemma Supp_P {M : ℕ} {Λ : Finset (Fin M)} (a : V M) (ha : ∀ i, i ∉ Λ → a i = 0) :
    Supp Λ (P a) := by
  intro b hb
  apply P_commute
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ Λ
  · rw [hb i hi]; simp [sp1]
  · rw [ha i hi]; simp [sp1]

lemma coef_supp {M : ℕ} {Λ : Finset (Fin M)} {A : Matrix (Qubits M) (Qubits M) ℂ}
    (h : Supp Λ A) (c : V M → ℂ) (hc : A = ∑ a, c a • P a) (a : V M) (ha : c a ≠ 0) :
    ∀ i, i ∉ Λ → a i = 0 := by
  intro i hi
  by_contra hne
  obtain ⟨q, hq⟩ : ∃ q : ZMod 2 × ZMod 2, sp1 q (a i) = 1 := by
    have : ∀ x : ZMod 2 × ZMod 2, x ≠ 0 → ∃ q : ZMod 2 × ZMod 2, sp1 q x = 1 := by
      unfold sp1; decide
    exact this _ hne
  set b : V M := Pi.single i q with hb
  have hbΛ : ∀ j ∈ Λ, b j = 0 := by
    intro j hj
    rw [hb, Pi.single_eq_of_ne (fun e => hi (by rw [← e]; exact hj))]
  have hsp : sp b a = 1 := by
    unfold sp
    rw [Finset.sum_eq_single i]
    · rw [hb, Pi.single_eq_same, hq]
    · intro j _ hj
      rw [hb, Pi.single_eq_of_ne hj]
      simp [sp1]
    · simp
  have htr : ∀ d : V M, (P d * A).trace = c d * 2^M := by
    intro d
    conv_lhs => rw [hc]
    simp only [Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul, P_trace, smul_eq_mul,
      mul_ite, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ d, if_pos (Finset.mem_univ _)]
  have key : (P a * A).trace = - (P a * A).trace := by
    have e1 : P b * A * P b = A := by
      rw [h b hbΛ, mul_assoc, P_sq, mul_one]
    have e2 : P b * P a * P b = -P a := by
      rw [P_comm b a, hsp]
      have : sgn 1 = -1 := by
        have h10 : (1:ZMod 2) ≠ 0 := by decide
        simp [sgn, h10]
      rw [this, smul_mul_assoc, mul_assoc, P_sq, mul_one, neg_one_smul]
    calc (P a * A).trace = (P a * (P b * A * P b)).trace := by rw [e1]
      _ = ((P a * (P b * A)) * P b).trace := by rw [← mul_assoc (P a)]
      _ = (P b * (P a * (P b * A))).trace := trace_mul_comm _ _
      _ = ((P b * P a * P b) * A).trace := by simp only [mul_assoc]
      _ = - (P a * A).trace := by rw [e2, neg_mul, trace_neg]
  rw [htr] at key
  have : c a * (2:ℂ)^M = 0 := by linear_combination (1/2 : ℂ) * key
  exact ha ((mul_eq_zero.1 this).resolve_right (pow_ne_zero _ two_ne_zero))

lemma Supp_commute {M : ℕ} {Λ : Finset (Fin M)} {A B : Matrix (Qubits M) (Qubits M) ℂ}
    (h : Supp Λ A) (hB : ∀ a : V M, (∀ i, i ∉ Λ → a i = 0) → P a * B = B * P a) :
    A * B = B * A := by
  obtain ⟨c, hc⟩ := P_span M A
  have key : ∀ a, (c a • P a) * B = B * (c a • P a) := by
    intro a
    by_cases ha : c a = 0
    · simp [ha]
    · rw [smul_mul_assoc, mul_smul_comm, hB a (coef_supp h c hc a ha)]
  rw [hc, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => key a

end QPSpinProfile.Dev.T416
end

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.T416

open Matrix QPSpinProfile QPSpinProfile.Supplement

abbrev Table := Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ

def gm {M : ℕ} (i1 i2 : Fin M) (T : Table) : Matrix (Qubits M) (Qubits M) ℂ :=
  Matrix.of fun x y =>
    if ∀ i, i ≠ i1 → i ≠ i2 → x i = y i then T (x i1) (x i2) (y i1) (y i2) else 0

structure TG (M : ℕ) where
  i1 : Fin M
  i2 : Fin M
  T : Table
  unit : gm i1 i2 T ∈ Matrix.unitaryGroup (Qubits M) ℂ

def TG.mat {M : ℕ} (g : TG M) : Matrix (Qubits M) (Qubits M) ℂ := gm g.i1 g.i2 g.T
def TG.supp {M : ℕ} (g : TG M) : Finset (Fin M) := {g.i1, g.i2}

lemma emb_gm {k M : ℕ} (ι : Fin k ↪ Fin M) (j1 j2 : Fin k) (T : Table) :
    emb ι (gm j1 j2 T) = gm (ι j1) (ι j2) T := by
  classical
  ext x y
  rw [emb_apply]
  simp only [gm, Matrix.of_apply]
  rw [← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩ i hi1 hi2
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      exact h2 j (fun e => hi1 (by rw [e])) (fun e => hi2 (by rw [e]))
    · exact h1 i hi
  · intro h
    refine ⟨fun i hi => h i (fun e => hi ⟨j1, e.symm⟩) (fun e => hi ⟨j2, e.symm⟩),
      fun j hj1 hj2 => h (ι j) (fun e => hj1 (ι.injective e)) (fun e => hj2 (ι.injective e))⟩

/-- enumeration of a finset of qubits -/
noncomputable def enum {M : ℕ} (F : Finset (Fin M)) : Fin F.card ↪ Fin M :=
  F.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

lemma mem_range_enum {M : ℕ} (F : Finset (Fin M)) (i : Fin M) :
    i ∈ Set.range (enum F) ↔ i ∈ F := by
  constructor
  · rintro ⟨j, rfl⟩
    exact (F.equivFin.symm j).2
  · intro h
    exact ⟨F.equivFin ⟨i, h⟩, by simp [enum]⟩

lemma TG.Supp_mat {M : ℕ} (g : TG M) : Supp g.supp g.mat := by
  intro b hb
  set F := g.supp with hF
  have h1 : g.i1 ∈ Set.range (enum F) := (mem_range_enum _ _).2 (by simp [hF, TG.supp])
  have h2 : g.i2 ∈ Set.range (enum F) := (mem_range_enum _ _).2 (by simp [hF, TG.supp])
  obtain ⟨j1, e1⟩ := h1
  obtain ⟨j2, e2⟩ := h2
  have : g.mat = emb (enum F) (gm j1 j2 g.T) := by rw [emb_gm, e1, e2]; rfl
  rw [this]
  exact emb_commute _ _ _ (fun j => hb _ ((mem_range_enum _ _).1 ⟨j, rfl⟩))

def TG.adj {M : ℕ} (g : TG M) : TG M where
  i1 := g.i1
  i2 := g.i2
  T := fun a b c d => star (g.T c d a b)
  unit := by
    have : gm g.i1 g.i2 (fun a b c d => star (g.T c d a b)) = star (gm g.i1 g.i2 g.T) := by
      ext x y
      simp only [gm, Matrix.star_apply, Matrix.of_apply, apply_ite star, star_zero]
      refine if_congr ?_ rfl rfl
      exact ⟨fun h i a b => (h i a b).symm, fun h i a b => (h i a b).symm⟩
    rw [this]
    exact Unitary.star_mem g.unit

lemma TG.adj_mat {M : ℕ} (g : TG M) : g.adj.mat = g.matᴴ := by
  ext x y
  simp only [TG.mat, TG.adj, gm, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star,
    star_zero]
  refine if_congr ?_ rfl rfl
  exact ⟨fun h i a b => (h i a b).symm, fun h i a b => (h i a b).symm⟩

/-! ### layers and circuits -/

noncomputable instance (M : ℕ) : DecidableEq (TG M) := Classical.decEq _

def Disj {M : ℕ} (g h : TG M) : Prop := Disjoint g.supp h.supp

def IsL {M : ℕ} (L : List (TG M)) : Prop := L.Pairwise Disj

def lm {M : ℕ} (L : List (TG M)) : Matrix (Qubits M) (Qubits M) ℂ := (L.map TG.mat).prod

def cm {M : ℕ} (Ls : List (List (TG M))) : Matrix (Qubits M) (Qubits M) ℂ := (Ls.map lm).prod

lemma lm_unitary {M : ℕ} (L : List (TG M)) : lm L ∈ Matrix.unitaryGroup (Qubits M) ℂ := by
  refine Submonoid.list_prod_mem _ fun x hx => ?_
  obtain ⟨g, _, rfl⟩ := List.mem_map.1 hx
  exact g.unit

lemma cm_unitary {M : ℕ} (Ls : List (List (TG M))) :
    cm Ls ∈ Matrix.unitaryGroup (Qubits M) ℂ := by
  refine Submonoid.list_prod_mem _ fun x hx => ?_
  obtain ⟨g, _, rfl⟩ := List.mem_map.1 hx
  exact lm_unitary g

lemma lm_cons {M : ℕ} (g : TG M) (L : List (TG M)) : lm (g :: L) = g.mat * lm L := by
  simp [lm]
lemma cm_cons {M : ℕ} (L : List (TG M)) (Ls : List (List (TG M))) :
    cm (L :: Ls) = lm L * cm Ls := by
  simp [cm]

lemma gate_commute {M : ℕ} (g : TG M) (E : Finset (Fin M)) (A : Matrix (Qubits M) (Qubits M) ℂ)
    (hA : Supp E A) (hd : Disjoint g.supp E) : g.matᴴ * A * g.mat = A := by
  have h : A * g.mat = g.mat * A := by
    refine Supp_commute hA (fun a ha => ?_)
    refine g.Supp_mat a (fun i hi => ha i ?_)
    exact Finset.disjoint_left.1 hd hi
  have hu : g.matᴴ * g.mat = 1 := Matrix.mem_unitaryGroup_iff'.1 g.unit
  rw [mul_assoc, h, ← mul_assoc, hu, one_mul]

lemma gate_conj_supp {M : ℕ} (g : TG M) (E : Finset (Fin M))
    (A : Matrix (Qubits M) (Qubits M) ℂ) (hA : Supp E A) :
    Supp (E ∪ g.supp) (g.matᴴ * A * g.mat) := by
  have h1 : Supp (E ∪ g.supp) g.mat := g.Supp_mat.mono Finset.subset_union_right
  exact (h1.conj.mul (hA.mono Finset.subset_union_left)).mul h1

lemma layer_cone {M : ℕ} (L : List (TG M)) (hL : IsL L) :
    ∀ (E : Finset (Fin M)),
    ∃ L' : List (TG M), L'.Sublist L ∧ (∀ g ∈ L', ¬ Disjoint g.supp E) ∧
      ∀ (A : Matrix (Qubits M) (Qubits M) ℂ), Supp E A →
      (lm L)ᴴ * A * lm L = (lm L')ᴴ * A * lm L' ∧
      Supp (E ∪ L'.toFinset.biUnion TG.supp) ((lm L')ᴴ * A * lm L') := by
  induction L with
  | nil =>
    intro E
    refine ⟨[], List.Sublist.refl _, by simp, fun A hA => ⟨rfl, ?_⟩⟩
    simpa [lm] using hA
  | cons g L ih =>
    intro E
    rw [IsL, List.pairwise_cons] at hL
    have hstep : ∀ (A : Matrix (Qubits M) (Qubits M) ℂ) (K : List (TG M)),
        (lm (g :: K))ᴴ * A * lm (g :: K) = (lm K)ᴴ * (g.matᴴ * A * g.mat) * lm K := by
      intro A K
      rw [lm_cons, Matrix.conjTranspose_mul]
      simp only [mul_assoc]
    by_cases hd : Disjoint g.supp E
    · obtain ⟨L', hs, ht, hA'⟩ := ih hL.2 E
      refine ⟨L', hs.cons _, ht, fun A hA => ⟨?_, (hA' A hA).2⟩⟩
      rw [hstep, gate_commute g E A hA hd, (hA' A hA).1]
    · obtain ⟨L', hs, ht, hA'⟩ := ih hL.2 (E ∪ g.supp)
      refine ⟨g :: L', hs.cons_cons _, ?_, fun A hA => ⟨?_, ?_⟩⟩
      · intro h hh
        rcases List.mem_cons.1 hh with rfl | hh
        · exact hd
        · intro hc
          refine ht h hh (Finset.disjoint_union_right.2 ⟨hc, ?_⟩)
          exact (hL.1 h (hs.subset hh)).symm
      · rw [hstep, hstep, (hA' _ (gate_conj_supp g E A hA)).1]
      · rw [hstep]
        refine (hA' _ (gate_conj_supp g E A hA)).2.mono (le_of_eq ?_)
        rw [List.toFinset_cons, Finset.biUnion_insert, Finset.union_assoc]

lemma disj_len {M : ℕ} (E : Finset (Fin M)) (L : List (TG M)) (hL : IsL L)
    (ht : ∀ g ∈ L, ¬ Disjoint g.supp E) :
    L.length ≤ (E ∩ L.toFinset.biUnion TG.supp).card := by
  induction L with
  | nil => simp
  | cons g L ih =>
    rw [IsL, List.pairwise_cons] at hL
    have h1 := ih hL.2 (fun h hh => ht h (List.mem_cons_of_mem _ hh))
    have h2 : 1 ≤ (E ∩ g.supp).card := by
      obtain ⟨x, hx, hxE⟩ := Finset.not_disjoint_iff.1 (ht g List.mem_cons_self)
      exact Finset.card_pos.2 ⟨x, Finset.mem_inter.2 ⟨hxE, hx⟩⟩
    have h3 : Disjoint (E ∩ g.supp) (E ∩ L.toFinset.biUnion TG.supp) := by
      refine Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right ?_
      rw [Finset.disjoint_biUnion_right]
      intro h hh
      exact hL.1 h (List.mem_toFinset.1 hh)
    rw [List.toFinset_cons, Finset.biUnion_insert, Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint h3, List.length_cons]
    omega

lemma layer_card {M : ℕ} (E : Finset (Fin M)) (L : List (TG M)) (hL : IsL L)
    (ht : ∀ g ∈ L, ¬ Disjoint g.supp E) :
    (E ∪ L.toFinset.biUnion TG.supp).card ≤ 2 * E.card := by
  have hlen : L.length ≤ E.card :=
    (disj_len E L hL ht).trans (Finset.card_le_card Finset.inter_subset_left)
  have key : ∀ K : List (TG M), (∀ g ∈ K, ¬ Disjoint g.supp E) →
      (E ∪ K.toFinset.biUnion TG.supp).card ≤ E.card + K.length := by
    intro K
    induction K with
    | nil => simp
    | cons g K ih =>
      intro h
      have h1 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have h2 : (g.supp \ E).card ≤ 1 := by
        obtain ⟨x, hx, hxE⟩ := Finset.not_disjoint_iff.1 (h g List.mem_cons_self)
        have h4 : g.supp.card ≤ 2 := Finset.card_le_two
        have h5 := Finset.card_sdiff_add_card_inter g.supp E
        have h6 : 1 ≤ (g.supp ∩ E).card := Finset.card_pos.2 ⟨x, Finset.mem_inter.2 ⟨hx, hxE⟩⟩
        omega
      have h3 : E ∪ (g :: K).toFinset.biUnion TG.supp
          = (E ∪ K.toFinset.biUnion TG.supp) ∪ (g.supp \ E) := by
        rw [List.toFinset_cons, Finset.biUnion_insert]
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        tauto
      rw [h3, List.length_cons]
      refine (Finset.card_union_le _ _).trans ?_
      omega
  have := key L ht
  omega

lemma circ_cone {M : ℕ} (Ls : List (List (TG M))) (hL : ∀ L ∈ Ls, IsL L) :
    ∀ (E : Finset (Fin M)),
    ∃ (Ls' : List (List (TG M))) (F : Finset (Fin M)),
      Ls'.length = Ls.length ∧ (∀ L ∈ Ls', IsL L) ∧ E ⊆ F ∧ F.card ≤ 2 ^ Ls.length * E.card ∧
      (∀ L ∈ Ls', ∀ g ∈ L, g.supp ⊆ F) ∧
      ∀ (A : Matrix (Qubits M) (Qubits M) ℂ), Supp E A →
      (cm Ls)ᴴ * A * cm Ls = (cm Ls')ᴴ * A * cm Ls' ∧
      Supp F ((cm Ls)ᴴ * A * cm Ls) := by
  classical
  induction Ls with
  | nil =>
    intro E
    refine ⟨[], E, rfl, by simp, subset_rfl, by simp, by simp, fun A hA => ⟨rfl, ?_⟩⟩
    simpa [cm] using hA
  | cons L Ls ih =>
    intro E
    have hstep : ∀ (A : Matrix (Qubits M) (Qubits M) ℂ) (K : List (TG M))
        (Ks : List (List (TG M))),
        (cm (K :: Ks))ᴴ * A * cm (K :: Ks) = (cm Ks)ᴴ * ((lm K)ᴴ * A * lm K) * cm Ks := by
      intro A K Ks
      rw [cm_cons, Matrix.conjTranspose_mul]
      simp only [mul_assoc]
    have hLL := hL L List.mem_cons_self
    obtain ⟨L', hs, ht, hA'⟩ := layer_cone L hLL E
    have hL' : IsL L' := List.Pairwise.sublist hs hLL
    obtain ⟨Ls', F, hlen, hIs, hsub, hcard, hg, hA''⟩ :=
      ih (fun K hK => hL K (List.mem_cons_of_mem _ hK)) (E ∪ L'.toFinset.biUnion TG.supp)
    refine ⟨L' :: Ls', F, by simp [hlen], ?_, Finset.subset_union_left.trans hsub, ?_, ?_,
      fun A hA => ⟨?_, ?_⟩⟩
    · intro K hK
      rcases List.mem_cons.1 hK with rfl | hK
      · exact hL'
      · exact hIs K hK
    · have h2 := layer_card E L' hL' ht
      refine hcard.trans ?_
      rw [List.length_cons, pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ h2
    · intro K hK g hgK
      rcases List.mem_cons.1 hK with rfl | hK
      · refine (fun x hx => hsub (Finset.mem_union_right _ ?_))
        exact Finset.mem_biUnion.2 ⟨g, List.mem_toFinset.2 hgK, hx⟩
      · exact hg K hK g hgK
    · rw [hstep, hstep, (hA' A hA).1, (hA'' _ (hA' A hA).2).1]
    · rw [hstep, (hA' A hA).1]; exact (hA'' _ (hA' A hA).2).2

/-! ### the reversed circuit -/

def radj {M : ℕ} (Ls : List (List (TG M))) : List (List (TG M)) :=
  (Ls.map fun L => (L.map TG.adj).reverse).reverse

lemma lm_adj {M : ℕ} (L : List (TG M)) : lm (L.map TG.adj).reverse = (lm L)ᴴ := by
  unfold lm
  rw [Matrix.conjTranspose_list_prod, List.map_reverse, List.map_map, List.map_map]
  congr 2
  exact List.map_congr_left fun g _ => g.adj_mat

lemma cm_adj {M : ℕ} (Ls : List (List (TG M))) : cm (radj Ls) = (cm Ls)ᴴ := by
  unfold cm radj
  rw [Matrix.conjTranspose_list_prod, List.map_reverse, List.map_map, List.map_map]
  congr 2
  exact List.map_congr_left fun L _ => lm_adj L

lemma radj_IsL {M : ℕ} (Ls : List (List (TG M))) (h : ∀ L ∈ Ls, IsL L) :
    ∀ L ∈ radj Ls, IsL L := by
  intro K hK
  simp only [radj, List.mem_reverse, List.mem_map] at hK
  obtain ⟨L, hL, rfl⟩ := hK
  unfold IsL
  rw [List.pairwise_reverse, List.pairwise_map]
  exact (h L hL).imp fun hd => Disjoint.symm hd

/-! ### conversion from the published gates -/

lemma gate_unitary {M : ℕ} (G : Gate M) : G.mat ∈ Matrix.unitaryGroup (Qubits M) ℂ := by
  classical
  set ι := enum G.supp with hι
  let e : Fin G.supp.card ≃ G.supp := G.supp.equivFin.symm
  let r : Qubits G.supp.card ≃ (G.supp → Fin 2) := Equiv.arrowCongr e (Equiv.refl _)
  have h : G.mat = emb ι (G.U.submatrix r r) := by
    ext x y
    rw [emb_apply]
    unfold Gate.mat
    rw [Matrix.of_apply]
    refine if_congr ?_ ?_ rfl
    · exact forall_congr' fun i => by rw [hι, mem_range_enum]
    · rw [Matrix.submatrix_apply]
      have : ∀ z : Qubits M, r (fun j => z (ι j)) = fun i : G.supp => z i.1 := by
        intro z
        funext i
        show z (ι (e.symm i)) = z i.1
        have : ι (e.symm i) = i.1 := by
          show (G.supp.equivFin.symm (G.supp.equivFin i)).1 = i.1
          rw [Equiv.symm_apply_apply]
        rw [this]
      rw [this, this]
  rw [h, emb_unitary_iff, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  have := Matrix.mem_unitaryGroup_iff.1 G.unitary
  rw [Matrix.star_eq_conjTranspose] at this
  rw [this, Matrix.submatrix_one_equiv]

lemma gate_to_TG {M : ℕ} (G : Gate M) : ∃ g : TG M, g.mat = G.mat ∧ g.supp = G.supp := by
  classical
  have : ∃ i1 i2 : Fin M, G.supp = {i1, i2} := by
    rcases G.card_supp with h | h
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
      exact ⟨a, a, by rw [ha]; simp⟩
    · obtain ⟨a, b, _, h⟩ := Finset.card_eq_two.1 h
      exact ⟨a, b, h⟩
  obtain ⟨i1, i2, hs⟩ := this
  let T : Table := fun a b c d =>
    G.U (fun i => if i.1 = i1 then a else b) (fun i => if i.1 = i1 then c else d)
  have hr : ∀ z : Qubits M, (fun i : G.supp => if i.1 = i1 then z i1 else z i2)
      = fun i => z i.1 := by
    intro z
    funext i
    by_cases h : i.1 = i1
    · rw [if_pos h, h]
    · rw [if_neg h]
      have := i.2
      rw [Finset.ext_iff] at hs
      have := (hs i.1).1 this
      rcases Finset.mem_insert.1 this with h' | h'
      · exact absurd h' h
      · rw [Finset.mem_singleton.1 h']
  have hm : gm i1 i2 T = G.mat := by
    ext x y
    unfold Gate.mat
    simp only [gm, Matrix.of_apply, T]
    rw [hr x, hr y]
    refine if_congr ?_ rfl rfl
    refine forall_congr' fun i => ?_
    rw [hs, Finset.mem_insert, Finset.mem_singleton, not_or, and_imp]
  refine ⟨⟨i1, i2, T, hm ▸ gate_unitary G⟩, hm, hs.symm⟩

lemma layer_to_TG {M : ℕ} (L : List (Gate M)) (hL : IsLayer L) :
    ∃ K : List (TG M), IsL K ∧ lm K = layerMat L := by
  choose f hf hs using fun G : Gate M => gate_to_TG G
  refine ⟨L.map f, ?_, ?_⟩
  · unfold IsL
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun {G H} h => by unfold Disj; rwa [hs, hs]) hL
  · unfold lm layerMat
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left fun G _ => hf G)

lemma circ_to_TG {D M : ℕ} (Q : Matrix (Qubits M) (Qubits M) ℂ) (hQ : Q ∈ Circ D M) :
    ∃ Ls : List (List (TG M)), Ls.length ≤ D ∧ (∀ L ∈ Ls, IsL L) ∧ Q = cm Ls := by
  obtain ⟨Ls, hlen, hl, rfl⟩ := hQ
  have : ∀ L : List (Gate M), ∃ K : List (TG M), IsLayer L → IsL K ∧ lm K = layerMat L := by
    intro L
    by_cases h : IsLayer L
    · obtain ⟨K, hK⟩ := layer_to_TG L h
      exact ⟨K, fun _ => hK⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose f hf using this
  refine ⟨Ls.map f, by simpa using hlen, ?_, ?_⟩
  · intro K hK
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hK
    exact (hf L (hl L hL)).1
  · unfold cm
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left fun L hL => (hf L (hl L hL)).2.symm)

end QPSpinProfile.Dev.T416
end

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.T416

open Matrix QPSpinProfile QPSpinProfile.Supplement

/-! ### symplectic form -/

def Bsp (M : ℕ) : LinearMap.BilinForm (ZMod 2) (V M) :=
  LinearMap.mk₂ (ZMod 2) (fun a b => sp a b)
    (fun a b c => by
      simp only [sp, sp1, Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun r a b => by
      simp only [sp, sp1, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun a b c => by
      simp only [sp, sp1, Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun r a b => by
      simp only [sp, sp1, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

lemma Bsp_apply {M : ℕ} (a b : V M) : Bsp M a b = sp a b := rfl

lemma Bsp_refl (M : ℕ) : (Bsp M).IsRefl := by
  intro a b h
  rw [Bsp_apply] at h ⊢
  rwa [sp_comm]

lemma sp_single {M : ℕ} (a : V M) (i : Fin M) (q : ZMod 2 × ZMod 2) :
    sp a (Pi.single i q) = sp1 (a i) q := by
  unfold sp
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    simp [sp1]
  · simp

lemma Bsp_nondeg (M : ℕ) : (Bsp M).Nondegenerate := by
  refine (Bsp_refl M).nondegenerate_iff_separatingLeft.2 fun a ha => ?_
  funext i
  have h1 := ha (Pi.single i (1,0))
  have h2 := ha (Pi.single i (0,1))
  rw [Bsp_apply, sp_single] at h1 h2
  simp only [sp1, mul_zero, mul_one, zero_add, add_zero] at h1 h2
  exact Prod.ext h2 h1

lemma finrank_V (M : ℕ) : Module.finrank (ZMod 2) (V M) = 2 * M := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_prod, mul_comm]

lemma finrank_orth {M : ℕ} (S : Submodule (ZMod 2) (V M)) :
    Module.finrank (ZMod 2) ((Bsp M).orthogonal S) + Module.finrank (ZMod 2) S = 2 * M := by
  have h := LinearMap.BilinForm.finrank_orthogonal (Bsp_nondeg M) S
  have h2 := Submodule.finrank_le S
  rw [finrank_V] at h h2
  omega

/-! ### vectors and unitaries -/

lemma unit_inner {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix m m ℂ}
    (hU : U ∈ Matrix.unitaryGroup m ℂ) (v w : m → ℂ) :
    star (U *ᵥ v) ⬝ᵥ (U *ᵥ w) = star v ⬝ᵥ w := by
  have h : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h, Matrix.vecMul_one]

lemma eq_of_inner {m : Type*} [Fintype m] (x v : m → ℂ) (h1 : star x ⬝ᵥ x = star v ⬝ᵥ v)
    (h2 : star v ⬝ᵥ x = star v ⬝ᵥ v) : x = v := by
  open scoped ComplexOrder in
  have h3 : star x ⬝ᵥ v = star v ⬝ᵥ v := by
    rw [Matrix.star_dotProduct, h2, ← Matrix.star_dotProduct]
  have : star (x - v) ⬝ᵥ (x - v) = 0 := by
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, h2, h3]
    ring
  open scoped ComplexOrder in
  exact sub_eq_zero.1 (dotProduct_star_self_eq_zero.1 this)

lemma P_inner {M : ℕ} (a : V M) (v w : Qubits M → ℂ) :
    star v ⬝ᵥ (P a *ᵥ w) = star (P a *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.star_mulVec, P_herm, Matrix.dotProduct_mulVec]

/-! ### stabilizer space -/

def Stab {M : ℕ} (η : Qubits M → ℂ) : Submodule (ZMod 2) (V M) where
  carrier := {a | ∃ s : ℂ, P a *ᵥ η = s • η}
  zero_mem' := ⟨1, by rw [P_zero, Matrix.one_mulVec, one_smul]⟩
  add_mem' := by
    rintro a b ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨(ph a b)⁻¹ * (t * s), ?_⟩
    have h : P (a+b) = (ph a b)⁻¹ • (P a * P b) := by
      rw [P_mul, smul_smul, inv_mul_cancel₀ (ph_ne a b), one_smul]
    rw [h, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ht, Matrix.mulVec_smul, hs, smul_smul,
      smul_smul, mul_assoc]
  smul_mem' := by
    intro c a ha
    rcases zmod2_cases c with rfl | rfl
    · rw [zero_smul]
      exact ⟨1, by rw [P_zero, Matrix.one_mulVec, one_smul]⟩
    · rwa [one_smul]

lemma Stab_sq {M : ℕ} (η : Qubits M → ℂ) (hη : η ≠ 0) (a : V M) (s : ℂ)
    (h : P a *ᵥ η = s • η) : s * s = 1 := by
  have : (P a * P a) *ᵥ η = (s * s) • η := by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h, smul_smul]
  rw [P_sq, Matrix.one_mulVec] at this
  have h2 : (s * s - 1) • η = 0 := by rw [sub_smul, one_smul, ← this, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hη)

lemma Stab_pm {M : ℕ} (η : Qubits M → ℂ) (hη : η ≠ 0) (a : V M) (s : ℂ)
    (h : P a *ᵥ η = s • η) : s = 1 ∨ s = -1 :=
  mul_self_eq_one_iff.1 (Stab_sq η hη a s h)

lemma Stab_isotropic {M : ℕ} (η : Qubits M → ℂ) (hη : η ≠ 0) :
    Stab η ≤ (Bsp M).orthogonal (Stab η) := by
  intro a ha b hb
  show sp b a = 0
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  rcases zmod2_cases (sp b a) with h | h
  · exact h
  exfalso
  have e1 : (P b * P a) *ᵥ η = (s * t) • η := by
    rw [← Matrix.mulVec_mulVec, hs, Matrix.mulVec_smul, ht, smul_smul]
  have e2 : (P a * P b) *ᵥ η = (s * t) • η := by
    rw [← Matrix.mulVec_mulVec, ht, Matrix.mulVec_smul, hs, smul_smul, mul_comm]
  rw [P_comm b a, h, Matrix.smul_mulVec, e2] at e1
  have h10 : (1:ZMod 2) ≠ 0 := by decide
  simp only [sgn, if_neg h10, neg_one_smul] at e1
  have hs0 : s ≠ 0 := by
    intro h0
    have := Stab_sq η hη a s hs
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have ht0 : t ≠ 0 := by
    intro h0
    have := Stab_sq η hη b t ht
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have : (2:ℂ) • ((s * t) • η) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← e1]
    exact neg_add_cancel _
  exact (smul_ne_zero two_ne_zero (smul_ne_zero (mul_ne_zero hs0 ht0) hη)) this

/-- A Pauli anticommuting with a stabilizer has zero expectation. -/
lemma exp_zero {M : ℕ} (η : Qubits M → ℂ) (hη : η ≠ 0) (a g : V M) (hg : g ∈ Stab η)
    (h : sp g a ≠ 0) : star η ⬝ᵥ (P a *ᵥ η) = 0 := by
  obtain ⟨s, hs⟩ := hg
  have h1 : sp g a = 1 := (zmod2_cases _).resolve_left h
  have key : star (P g *ᵥ η) ⬝ᵥ (P a *ᵥ (P g *ᵥ η)) = -(star η ⬝ᵥ (P a *ᵥ η)) := by
    rw [← P_inner, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have : P g * P a * P g = -P a := by
      rw [P_comm g a, h1]
      have h10 : (1:ZMod 2) ≠ 0 := by decide
      simp only [sgn, if_neg h10, neg_one_smul, neg_mul, mul_assoc, P_sq, mul_one]
    rw [this, Matrix.neg_mulVec, dotProduct_neg]
  rw [hs, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul] at key
  have : star s * s = 1 := by
    rcases Stab_pm η hη g s hs with rfl | rfl <;> simp
  rw [this, one_smul] at key
  linear_combination (1/2 : ℂ) * key

/-! ### the Z operators and |0⟩ -/

def zv {M : ℕ} (i : Fin M) : V M := Pi.single i (0,1)

lemma P_zv_mulVec {M : ℕ} (i : Fin M) (u : Qubits M → ℂ) (x : Qubits M) :
    (P (zv i) *ᵥ u) x = (if x i = 0 then 1 else -1) * u x := by
  have hentry : ∀ y, P (zv i) x y = if x = y then (if x i = 0 then 1 else -1) else 0 := by
    intro y
    unfold P tp zv
    rw [Matrix.of_apply]
    by_cases h : x = y
    · subst h
      rw [if_pos rfl, Finset.prod_eq_single i]
      · show pm ((Pi.single i (0,1) : V M) i) (x i) (x i) = _
        rw [Pi.single_eq_same, pm01]
        rcases (show x i = 0 ∨ x i = 1 from by have := (x i).isLt; omega) with h | h <;>
          rw [h] <;> simp
      · intro j _ hj
        show pm ((Pi.single i (0,1) : V M) j) (x j) (x j) = 1
        rw [Pi.single_eq_of_ne hj]
        have : pm 0 = 1 := pm0
        rw [this, Matrix.one_apply_eq]
      · simp
    · rw [if_neg h]
      obtain ⟨j, hj⟩ := Function.ne_iff.1 h
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      by_cases hji : j = i
      · subst hji
        show pm ((Pi.single j (0,1) : V M) j) (x j) (y j) = 0
        rw [Pi.single_eq_same, pm01]
        revert hj
        generalize x j = p
        generalize y j = q
        intro hj
        fin_cases p <;> fin_cases q <;> simp at hj ⊢
      · show pm ((Pi.single i (0,1) : V M) j) (x j) (y j) = 0
        rw [Pi.single_eq_of_ne hji]
        have : pm 0 = 1 := pm0
        rw [this, Matrix.one_apply_ne hj]
  simp only [Matrix.mulVec, dotProduct, hentry, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ x, if_pos (Finset.mem_univ _)]

lemma ket0_eq (M : ℕ) : ket0 M = Pi.single 0 1 := by
  funext x
  simp [ket0, Pi.single_apply]

lemma P_zv_ket0 {M : ℕ} (i : Fin M) : P (zv i) *ᵥ ket0 M = ket0 M := by
  funext x
  rw [P_zv_mulVec]
  unfold ket0
  by_cases h : x = 0
  · subst h; simp
  · simp [h]

lemma eq_smul_ket0 {M : ℕ} (u : Qubits M → ℂ) (h : ∀ i, P (zv i) *ᵥ u = u) :
    u = u 0 • ket0 M := by
  funext x
  unfold ket0
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Pi.smul_apply, if_neg hx, smul_zero]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have := congrFun (h i) x
    rw [P_zv_mulVec, if_neg (by simpa using hi)] at this
    linear_combination (-1/2 : ℂ) * this

/-! ### the key lemma -/

/-- The terms of `Q Z_i Q†` which commute with the whole stabilizer. -/
def Lset {M : ℕ} (Q : Matrix (Qubits M) (Qubits M) ℂ) (η : Qubits M → ℂ)
    (c : Fin M → V M → ℂ) : Set (V M) :=
  {a | a ∈ (Bsp M).orthogonal (Stab η) ∧ ∃ i, c i a ≠ 0}

lemma key_span {M : ℕ} (Q : Matrix (Qubits M) (Qubits M) ℂ)
    (hQ : Q ∈ Matrix.unitaryGroup (Qubits M) ℂ) (η : Qubits M → ℂ)
    (hη : η = Q *ᵥ ket0 M) (hne : η ≠ 0) (c : Fin M → V M → ℂ)
    (hc : ∀ i, Q * P (zv i) * Qᴴ = ∑ a, c i a • P a) :
    (Bsp M).orthogonal (Stab η) ≤ Submodule.span (ZMod 2) (Lset Q η c) ⊔ Stab η := by
  set S := Stab η with hS
  set U := Submodule.span (ZMod 2) (Lset Q η c) ⊔ S with hU
  have main : (Bsp M).orthogonal U ≤ S := by
    intro p hp
    have hpS : ∀ g ∈ S, sp g p = 0 := fun g hg => hp g (Submodule.mem_sup_right hg)
    have hpL : ∀ a ∈ Lset Q η c, sp a p = 0 := fun a ha =>
      hp a (Submodule.mem_sup_left (Submodule.subset_span ha))
    have hQQ : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.1 hQ
    have hQQ' : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hQ
    set v := P p *ᵥ η with hv
    have hvv : star v ⬝ᵥ v = star η ⬝ᵥ η := unit_inner (P_unitary p) η η
    have hfix : ∀ i, (Q * P (zv i) * Qᴴ) *ᵥ v = v := by
      intro i
      have hA : Q * P (zv i) * Qᴴ ∈ Matrix.unitaryGroup (Qubits M) ℂ :=
        mul_mem (mul_mem hQ (P_unitary _)) (Unitary.star_mem hQ)
      have hAη : (Q * P (zv i) * Qᴴ) *ᵥ η = η := by
        rw [hη, Matrix.mulVec_mulVec, mul_assoc, hQQ, mul_one, ← Matrix.mulVec_mulVec,
          P_zv_ket0]
      apply eq_of_inner
      · exact unit_inner hA v v
      · have e : star η ⬝ᵥ η = star η ⬝ᵥ ((Q * P (zv i) * Qᴴ) *ᵥ η) := by rw [hAη]
        rw [hvv, e, hv, ← P_inner, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc i,
          Finset.mul_sum, Finset.sum_mul, Matrix.sum_mulVec, Matrix.sum_mulVec,
          dotProduct_sum, dotProduct_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : c i a = 0
        · simp [ha]
        have hterm : P p * (c i a • P a) * P p = (c i a * sgn (sp a p)) • P a := by
          rw [mul_assoc, smul_mul_assoc, mul_smul_comm, P_comm a p, mul_smul_comm, ← mul_assoc,
            P_sq, one_mul, smul_smul]
        rw [hterm, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
          mul_smul]
        congr 1
        by_cases hao : a ∈ (Bsp M).orthogonal S
        · rw [hpL a ⟨hao, i, ha⟩]
          simp [sgn]
        · have : ∃ g ∈ S, sp g a ≠ 0 := by
            by_contra hcon
            push Not at hcon
            exact hao fun g hg => hcon g hg
          obtain ⟨g, hg, hga⟩ := this
          rw [exp_zero η hne a g hg hga, smul_zero]
    set u := Qᴴ *ᵥ v with hu
    have hZu : ∀ i, P (zv i) *ᵥ u = u := by
      intro i
      have hm : P (zv i) * Qᴴ = Qᴴ * (Q * P (zv i) * Qᴴ) := by
        simp only [← mul_assoc, hQQ, one_mul]
      show P (zv i) *ᵥ (Qᴴ *ᵥ v) = Qᴴ *ᵥ v
      rw [Matrix.mulVec_mulVec, hm, ← Matrix.mulVec_mulVec, hfix i]
    have h0 := eq_smul_ket0 u hZu
    refine ⟨u 0, ?_⟩
    have : v = Q *ᵥ u := by rw [hu, Matrix.mulVec_mulVec, hQQ', Matrix.one_mulVec]
    rw [← hv, this]
    conv_lhs => rw [h0]
    rw [Matrix.mulVec_smul, ← hη]
  have h := LinearMap.BilinForm.orthogonal_le (B := Bsp M) main
  rwa [LinearMap.BilinForm.orthogonal_orthogonal (Bsp_nondeg M) (Bsp_refl M)] at h

/-- A small subset of `L` already spans the orthogonal complement modulo the stabilizer. -/
lemma small_span {M : ℕ} (S O : Submodule (ZMod 2) (V M)) (L : Set (V M)) (hSO : S ≤ O)
    (hL : L ⊆ O) (hO : O ≤ Submodule.span (ZMod 2) L ⊔ S) (d : ℕ)
    (hd : Module.finrank (ZMod 2) O ≤ Module.finrank (ZMod 2) S + d) :
    ∃ L0 : Finset (V M), ↑L0 ⊆ L ∧ L0.card ≤ d ∧ O ≤ Submodule.span (ZMod 2) ↑L0 ⊔ S := by
  classical
  obtain ⟨b, hb, hsp, hli⟩ := exists_linearIndependent (ZMod 2) (S.mkQ '' L)
  have hbfin : b.Finite := Set.toFinite b
  have : ∀ y ∈ b, ∃ x ∈ L, S.mkQ x = y := fun y hy => hb hy
  choose! f hfL hf using this
  refine ⟨hbfin.toFinset.image f, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hfL y hy
  · refine Finset.card_image_le.trans ?_
    have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) b) = hbfin.toFinset.card := by
      have : Fintype b := hbfin.fintype
      rw [finrank_span_set_eq_card hli]
      congr 1
      ext; simp
    have h2 : Submodule.span (ZMod 2) b ≤ O.map S.mkQ := by
      rw [hsp, ← Submodule.map_span]
      exact Submodule.map_mono (Submodule.span_le.2 hL)
    have h3 := Submodule.finrank_mono h2
    have h4 : Module.finrank (ZMod 2) (O.map S.mkQ) + Module.finrank (ZMod 2) S
        = Module.finrank (ZMod 2) O := by
      have h5 := LinearMap.finrank_range_add_finrank_ker (S.mkQ.domRestrict O)
      rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h5
      have h6 := (Submodule.comapSubtypeEquivOfLe hSO).finrank_eq
      omega
    omega
  · have himg : S.mkQ '' ↑(hbfin.toFinset.image f) = b := by
      rw [Finset.coe_image, Set.Finite.coe_toFinset, Set.image_image]
      exact (Set.image_congr hf).trans (Set.image_id' b)
    intro x hx
    have h1 : S.mkQ x ∈ Submodule.map S.mkQ
        (Submodule.span (ZMod 2) ↑(hbfin.toFinset.image f)) := by
      rw [Submodule.map_span, himg, hsp, ← Submodule.map_span]
      have : x ∈ Submodule.span (ZMod 2) L ⊔ S := hO hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 this
      refine ⟨y, hy, ?_⟩
      rw [map_add]
      have : S.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero S).2 hz
      rw [this, add_zero]
    obtain ⟨y, hy, he⟩ := h1
    rw [Submodule.mem_sup]
    refine ⟨y, hy, x - y, ?_, add_sub_cancel _ _⟩
    have := (Submodule.Quotient.eq S).1 he.symm
    exact this

end QPSpinProfile.Dev.T416
end

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.T416

open Matrix QPSpinProfile QPSpinProfile.Supplement
open scoped Kronecker

/-! ### phases of products of Paulis -/

lemma prod_phase {M : ℕ} (l : List (V M)) :
    ∃ β : ℂ, β^4 = 1 ∧ (l.map P).prod = β • P l.sum := by
  induction l with
  | nil => exact ⟨1, one_pow _, by simp [P_zero]⟩
  | cons a l ih =>
    obtain ⟨β, hβ, h⟩ := ih
    refine ⟨β * ph a l.sum, by rw [mul_pow, hβ, ph_pow, mul_one], ?_⟩
    rw [List.map_cons, List.prod_cons, List.sum_cons, h, mul_smul_comm, P_mul, smul_smul]

noncomputable def beta {n k : ℕ} (v : Fin k → V n) : ℂ := Classical.choose (prod_phase (List.ofFn v))

lemma beta_spec {n k : ℕ} (v : Fin k → V n) :
    (beta v)^4 = 1 ∧ (List.ofFn fun i => P (v i)).prod = beta v • P (∑ i, v i) := by
  have h := Classical.choose_spec (prod_phase (List.ofFn v))
  have h2 : (List.map P (List.ofFn v)).prod = beta v • P (List.ofFn v).sum := h.2
  rw [List.map_ofFn, List.sum_ofFn] at h2
  exact ⟨h.1, h2⟩

lemma norm_of_pow4 (z : ℂ) (h : z^4 = 1) : ‖z‖ = 1 := by
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this

lemma pow4_cases (z : ℂ) (h : z^4 = 1) : ∃ k : Fin 4, z = Complex.I ^ k.val := by
  have h2 : (z - 1) * (z + 1) * ((z - Complex.I) * (z + Complex.I)) = 0 := by
    have : (z - Complex.I) * (z + Complex.I) = z^2 + 1 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [this]
    linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3 <;> rcases mul_eq_zero.1 h3 with h4 | h4
  · exact ⟨0, by simpa using sub_eq_zero.1 h4⟩
  · refine ⟨2, ?_⟩
    rw [show ((2 : Fin 4).val) = 2 from rfl, Complex.I_sq]
    exact eq_neg_of_add_eq_zero_left h4
  · exact ⟨1, by simpa using sub_eq_zero.1 h4⟩
  · refine ⟨3, ?_⟩
    rw [show ((3 : Fin 4).val) = 3 from rfl, Complex.I_pow_three]
    exact eq_neg_of_add_eq_zero_left h4

/-! ### the profile value determined by the data -/

noncomputable def Zop {M k : ℕ} (c : Fin k → ZMod 2) (t : Fin k → V M) :
    Matrix (Qubits M) (Qubits M) ℂ := (List.ofFn fun i => P (c i • t i)).prod

open Classical in
noncomputable def val {n m k : ℕ} (wf : Fin k → V n) (al : Fin k → Fin 4) (tT : Fin k → V m)
    (Q : Matrix (Qubits m) (Qubits m) ℂ) (w : V n) : ℂ :=
  if h : ∃ c : Fin k → ZMod 2, ∑ i, c i • wf i = w then
    (beta fun i => h.choose i • wf i)⁻¹ *
      (List.ofFn fun i => (Complex.I ^ (al i).val) ^ (h.choose i).val).prod *
      (Qᴴ * Zop h.choose tT * Q) 0 0
  else 0

/-! ### clean ancillas -/

lemma anc {n r : ℕ} (ψ : Qubits n → ℂ) (A : Matrix (Qubits n) (Qubits n) ℂ) :
    star (withCleanAncillas ψ r) ⬝ᵥ (emb (Fin.castAddEmb r) A *ᵥ withCleanAncillas ψ r)
      = star ψ ⬝ᵥ (A *ᵥ ψ) := by
  classical
  set ι := Fin.castAddEmb (n := n) r with hι
  set e := splitE ι with he
  let F : Qubits n × (Co ι → Fin 2) → ℂ := fun u => ψ u.1 * (if u.2 = 0 then 1 else 0)
  have hF : withCleanAncillas ψ r = F ∘ e := by
    funext x
    show ψ (fun i => x (Fin.castAdd r i)) * _ = ψ (e x).1 * (if (e x).2 = 0 then 1 else 0)
    congr 1
    refine if_congr ?_ rfl rfl
    rw [he, splitE_snd, funext_iff]
    constructor
    · intro h i
      obtain ⟨i, hi⟩ := i
      show x i = 0
      induction i using Fin.addCases with
      | left j => exact absurd ⟨j, rfl⟩ hi
      | right j => exact h j
    · intro h j
      refine h ⟨Fin.natAdd n j, ?_⟩
      rintro ⟨k, hk⟩
      have := congrArg Fin.val hk
      simp [hι] at this
      omega
  have hmv : emb ι A *ᵥ (F ∘ e) = ((A ⊗ₖ (1 : Matrix (Co ι → Fin 2) (Co ι → Fin 2) ℂ)) *ᵥ F) ∘ e := by
    unfold emb
    rw [Matrix.submatrix_mulVec_equiv]
    congr 2
    funext u
    simp [he]
  have hK : (A ⊗ₖ (1 : Matrix (Co ι → Fin 2) (Co ι → Fin 2) ℂ)) *ᵥ F
      = fun u => (A *ᵥ ψ) u.1 * (if u.2 = 0 then 1 else 0) := by
    funext ⟨u, v⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, F, Fintype.sum_prod_type,
      Matrix.one_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_eq_single v]
    · rw [if_pos rfl, mul_one, mul_assoc]
    · intro v' _ hv'
      rw [if_neg (Ne.symm hv'), mul_zero, zero_mul]
    · simp
  have hstar : star (F ∘ e) = (star F) ∘ e := rfl
  rw [hF, hmv, hK, hstar, comp_equiv_dotProduct_comp_equiv]
  simp only [dotProduct, Fintype.sum_prod_type, F, Pi.star_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single 0]
  · simp
  · intro v _ hv
    simp [hv]
  · simp

lemma conj_list_prod {m : Type*} [Fintype m] [DecidableEq m] {ι : Type*} (C : Matrix m m ℂ)
    (h1 : Cᴴ * C = 1) (h2 : C * Cᴴ = 1) (X : ι → Matrix m m ℂ) (l : List ι) :
    Cᴴ * (l.map X).prod * C = (l.map fun i => Cᴴ * X i * C).prod := by
  induction l with
  | nil => simp [h1]
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← ih]
    simp only [mul_assoc]
    rw [← mul_assoc C Cᴴ, h2, one_mul]

lemma clifford_inv {M : ℕ} (C : Matrix (Qubits M) (Qubits M) ℂ) (hC : IsClifford C) :
    ∀ a : V M, ∃ (b : V M) (s : ℂ), (s = 1 ∨ s = -1) ∧ Cᴴ * P a * C = s • P b := by
  have h2 : C * Cᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hC.1
  have h1 : Cᴴ * C = 1 := Matrix.mem_unitaryGroup_iff'.1 hC.1
  have hf : ∀ a : V M, ∃ (b : V M) (s : ℂ), (s = 1 ∨ s = -1) ∧ C * P a * Cᴴ = s • P b := by
    intro a
    obtain ⟨w', s, hs, h⟩ := hC.2 (fun i => letter (a i))
    refine ⟨fun i => lab (w' i), s, hs, ?_⟩
    rw [← pauliOp_eq]
    exact h
  choose f s hs hf using hf
  have inj : Function.Injective f := by
    intro a a' h
    have hss : ∀ x, s x * s x = 1 := fun x => mul_self_eq_one_iff.2 (hs x)
    have e : C * (s a • P a) * Cᴴ = C * (s a' • P a') * Cᴴ := by
      rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, hf, hf, h, smul_smul,
        smul_smul, hss, hss]
    have e' := congrArg (fun X => Cᴴ * X * C) e
    have key : ∀ X : Matrix (Qubits M) (Qubits M) ℂ, Cᴴ * (C * X * Cᴴ) * C = X := by
      intro X
      simp only [mul_assoc, h1, mul_one]
      rw [← mul_assoc, h1, one_mul]
    simp only [key] at e'
    have : s a ≠ 0 := left_ne_zero_of_mul_eq_one (hss a)
    exact P_inj_smul this e'
  intro a
  obtain ⟨b, hb⟩ := Finite.surjective_of_injective inj a
  refine ⟨b, s b, hs b, ?_⟩
  have h := hf b
  rw [hb] at h
  have hss : s b * s b = 1 := mul_self_eq_one_iff.2 (hs b)
  have : Cᴴ * (C * P b * Cᴴ) * C = P b := by
    simp only [mul_assoc, h1, mul_one]
    rw [← mul_assoc, h1, one_mul]
  rw [h, mul_smul_comm, smul_mul_assoc] at this
  rw [← this, smul_smul, hss, one_smul]

/-! ### relabelling the pruned circuit -/

section Relabel

variable {k M m : ℕ} (ι : Fin k ↪ Fin M) (κ : Fin k ↪ Fin m)

lemma gate_relabel (g : TG M) (h : g.supp ⊆ Finset.univ.map ι) :
    ∃ (g1 : TG m) (X : Matrix (Qubits k) (Qubits k) ℂ), g.mat = emb ι X ∧ g1.mat = emb κ X ∧
      ∀ x ∈ g1.supp, ∃ j, x = κ j ∧ ι j ∈ g.supp := by
  have h1 : g.i1 ∈ Finset.univ.map ι := h (by simp [TG.supp])
  have h2 : g.i2 ∈ Finset.univ.map ι := h (by simp [TG.supp])
  obtain ⟨j1, _, e1⟩ := Finset.mem_map.1 h1
  obtain ⟨j2, _, e2⟩ := Finset.mem_map.1 h2
  have hg : g.mat = emb ι (gm j1 j2 g.T) := by rw [emb_gm, e1, e2]; rfl
  have hu : gm j1 j2 g.T ∈ Matrix.unitaryGroup (Qubits k) ℂ := by
    rw [← emb_unitary_iff ι, ← hg]; exact g.unit
  have hu' : gm (κ j1) (κ j2) g.T ∈ Matrix.unitaryGroup (Qubits m) ℂ := by
    rw [← emb_gm, emb_unitary_iff]; exact hu
  refine ⟨⟨κ j1, κ j2, g.T, hu'⟩, gm j1 j2 g.T, hg, (emb_gm κ j1 j2 g.T).symm, ?_⟩
  intro x hx
  simp only [TG.supp, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨j1, rfl, by simp [TG.supp, e1]⟩
  · exact ⟨j2, rfl, by simp [TG.supp, e2]⟩

lemma layer_relabel (L : List (TG M)) (h : ∀ g ∈ L, g.supp ⊆ Finset.univ.map ι) (hL : IsL L) :
    ∃ (L1 : List (TG m)) (X : Matrix (Qubits k) (Qubits k) ℂ), IsL L1 ∧
      lm L = emb ι X ∧ lm L1 = emb κ X ∧
      ∀ g1 ∈ L1, ∀ x ∈ g1.supp, ∃ g ∈ L, ∃ j, x = κ j ∧ ι j ∈ g.supp := by
  induction L with
  | nil => exact ⟨[], 1, List.Pairwise.nil, by simp [lm, emb_one], by simp [lm, emb_one], by simp⟩
  | cons g L ih =>
    rw [IsL, List.pairwise_cons] at hL
    obtain ⟨L1, X, hI, hX, hX1, hs⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) hL.2
    obtain ⟨g1, Y, hY, hY1, hsY⟩ := gate_relabel ι κ g (h g List.mem_cons_self)
    refine ⟨g1 :: L1, Y * X, ?_, ?_, ?_, ?_⟩
    · rw [IsL, List.pairwise_cons]
      refine ⟨fun h1 hh1 => ?_, hI⟩
      refine Finset.disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨j, e, hj⟩ := hsY x hx
      obtain ⟨g', hg', j', e', hj'⟩ := hs h1 hh1 x hx'
      have : j = j' := κ.injective (e.symm.trans e')
      subst this
      exact Finset.disjoint_left.1 (hL.1 g' hg') hj hj'
    · rw [lm_cons, emb_mul, hY, hX]
    · rw [lm_cons, emb_mul, hY1, hX1]
    · intro h1 hh1 x hx
      rcases List.mem_cons.1 hh1 with rfl | hh1
      · obtain ⟨j, e, hj⟩ := hsY x hx
        exact ⟨g, List.mem_cons_self, j, e, hj⟩
      · obtain ⟨g', hg', j, e, hj⟩ := hs h1 hh1 x hx
        exact ⟨g', List.mem_cons_of_mem _ hg', j, e, hj⟩

lemma circ_relabel (Ls : List (List (TG M)))
    (h : ∀ L ∈ Ls, ∀ g ∈ L, g.supp ⊆ Finset.univ.map ι) (hL : ∀ L ∈ Ls, IsL L) :
    ∃ (Ls1 : List (List (TG m))) (X : Matrix (Qubits k) (Qubits k) ℂ), Ls1.length = Ls.length ∧
      (∀ L ∈ Ls1, IsL L) ∧ cm Ls = emb ι X ∧ cm Ls1 = emb κ X := by
  induction Ls with
  | nil => exact ⟨[], 1, rfl, by simp, by simp [cm, emb_one], by simp [cm, emb_one]⟩
  | cons L Ls ih =>
    obtain ⟨Ls1, X, hlen, hI, hX, hX1⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    obtain ⟨L1, Y, hI1, hY, hY1, _⟩ := layer_relabel ι κ L (h L List.mem_cons_self)
      (hL L List.mem_cons_self)
    refine ⟨L1 :: Ls1, Y * X, by simp [hlen], ?_, ?_, ?_⟩
    · intro K hK
      rcases List.mem_cons.1 hK with rfl | hK
      · exact hI1
      · exact hI K hK
    · rw [cm_cons, emb_mul, hY, hX]
    · rw [cm_cons, emb_mul, hY1, hX1]

end Relabel

/-! ### representation of every state of the class -/

lemma span_family {n : ℕ} (N : Submodule (ZMod 2) (V n)) :
    ∃ wf : Fin (2*n) → V n, Submodule.span (ZMod 2) (Set.range wf) = N := by
  have hk : Module.finrank (ZMod 2) N ≤ 2 * n := finrank_V n ▸ Submodule.finrank_le N
  set b := Module.finBasis (ZMod 2) N with hb
  refine ⟨fun i => if h : i.val < Module.finrank (ZMod 2) N then (b ⟨i.val, h⟩ : V n) else 0, ?_⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    dsimp only
    split_ifs
    · exact Subtype.prop _
    · exact N.zero_mem
  · intro x hx
    have h1 : (⟨x, hx⟩ : N) ∈ Submodule.span (ZMod 2) (Set.range b) := by
      rw [b.span_eq]; trivial
    have h2 := Submodule.mem_map_of_mem (f := N.subtype) h1
    rw [Submodule.map_span] at h2
    refine Submodule.span_mono ?_ h2
    rintro y ⟨z, ⟨j, rfl⟩, rfl⟩
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, ?_⟩
    simp only [j.isLt, dif_pos]
    rfl

noncomputable def pushL {k M : ℕ} (ι : Fin k ↪ Fin M) : V k →ₗ[ZMod 2] V M where
  toFun := push ι
  map_add' a b := by
    funext i
    by_cases h : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := h
      simp [push_apply]
    · simp [push_of_not ι _ i h]
  map_smul' c a := by
    funext i
    by_cases h : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := h
      simp [push_apply]
    · simp [push_of_not ι _ i h]

lemma pushL_apply {k M : ℕ} (ι : Fin k ↪ Fin M) (a : V k) : pushL ι a = push ι a := rfl

lemma repr_state (D n : ℕ) (hn : 1 ≤ n) (ψ : Qubits n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (r : ℕ)
    (C Q : Matrix (Qubits (n + r)) (Qubits (n + r)) ℂ) (hC : IsClifford C)
    (hQ : Q ∈ Circ D (n + r)) (hCQ : (C * Q) *ᵥ ket0 (n + r) = withCleanAncillas ψ r) :
    ∃ (wf : Fin (2*n) → V n) (al : Fin (2*n) → Fin 4)
      (tT : Fin (2*n) → V (2^(2*D+1) * n)) (Ls1 : List (List (TG (2^(2*D+1) * n)))),
      Ls1.length ≤ D ∧ (∀ L ∈ Ls1, IsL L) ∧
      ∀ w : V n, star ψ ⬝ᵥ (P w *ᵥ ψ) = val wf al tT (cm Ls1) w := by
  classical
  set m := 2^(2*D+1) * n with hm
  obtain ⟨Ls, hlen, hIs, hQc⟩ := circ_to_TG Q hQ
  set η := Q *ᵥ ket0 (n + r) with hη
  set Ψ := withCleanAncillas ψ r with hΨ
  have hQu : Q ∈ Matrix.unitaryGroup (Qubits (n + r)) ℂ := hQc ▸ cm_unitary Ls
  have hC1 : Cᴴ * C = 1 := Matrix.mem_unitaryGroup_iff'.1 hC.1
  have hC2 : C * Cᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hC.1
  have hCη : C *ᵥ η = Ψ := by rw [hη, Matrix.mulVec_mulVec]; exact hCQ
  have hCΨ : Cᴴ *ᵥ Ψ = η := by rw [← hCη, Matrix.mulVec_mulVec, hC1, Matrix.one_mulVec]
  have hne : η ≠ 0 := by
    intro h0
    have h1 : star η ⬝ᵥ η = 1 := by
      rw [hη, unit_inner hQu, ket0_eq]
      simp
    rw [h0] at h1
    simp at h1
  -- the Clifford action on labels
  choose κ σ hσ hκ using clifford_inv C hC
  have hσ0 : ∀ a, σ a ≠ 0 := fun a => left_ne_zero_of_mul_eq_one (mul_self_eq_one_iff.2 (hσ a))
  have hκadd : ∀ a b, κ (a+b) = κ a + κ b := by
    intro a b
    have h1 : σ (a+b) • P (κ (a+b))
        = ((ph a b)⁻¹ * σ a * σ b * ph (κ a) (κ b)) • P (κ a + κ b) := by
      have h2 : P (a+b) = (ph a b)⁻¹ • (P a * P b) := by
        rw [P_mul, smul_smul, inv_mul_cancel₀ (ph_ne a b), one_smul]
      have h3 : Cᴴ * (P a * P b) * C = (Cᴴ * P a * C) * (Cᴴ * P b * C) := by
        simp only [mul_assoc]
        rw [← mul_assoc C Cᴴ, hC2, one_mul]
      rw [← hκ (a+b), h2, mul_smul_comm, smul_mul_assoc, h3, hκ a, hκ b, smul_mul_assoc,
        mul_smul_comm, P_mul, smul_smul, smul_smul, smul_smul]
    exact P_inj_smul (hσ0 _) h1
  let κL : V (n + r) →ₗ[ZMod 2] V (n + r) := (AddMonoidHom.mk' κ hκadd).toZModLinearMap 2
  have hκL : ∀ a, κL a = κ a := fun a => rfl
  have hκinj : Function.Injective κL := by
    intro a b h
    rw [hκL, hκL] at h
    have e : σ b • (Cᴴ * P a * C) = σ a • (Cᴴ * P b * C) := by
      rw [hκ a, hκ b, h, smul_smul, smul_smul, mul_comm]
    have e' := congrArg (fun X => C * X * Cᴴ) e
    have key : ∀ X : Matrix (Qubits (n + r)) (Qubits (n + r)) ℂ, C * (Cᴴ * X * C) * Cᴴ = X := by
      intro X
      simp only [mul_assoc, hC2, mul_one]
      rw [← mul_assoc, hC2, one_mul]
    simp only [mul_smul_comm, smul_mul_assoc, key] at e'
    exact P_inj_smul (hσ0 b) e'
  set S := Stab η with hS
  set O := (Bsp (n + r)).orthogonal S with hO
  have hSO : S ≤ O := Stab_isotropic η hne
  -- dimension of the stabilizer
  have hanc : ∀ j : Fin r, κL (zv (Fin.natAdd n j)) ∈ S := by
    intro j
    set z := zv (M := n + r) (Fin.natAdd n j) with hz
    have h1 : P z *ᵥ Ψ = Ψ := by
      funext x
      rw [hz, P_zv_mulVec]
      by_cases h : x (Fin.natAdd n j) = 0
      · rw [if_pos h, one_mul]
      · have : Ψ x = 0 := by
          rw [hΨ]
          unfold withCleanAncillas
          rw [if_neg (fun hc => h (hc j)), mul_zero]
        rw [this, mul_zero]
    have h2 : (Cᴴ * P z * C) *ᵥ η = η := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hCη, h1, hCΨ]
    rw [hκ z, Matrix.smul_mulVec] at h2
    refine ⟨(σ z)⁻¹, ?_⟩
    conv_rhs => rw [← h2]
    rw [smul_smul, inv_mul_cancel₀ (hσ0 z), one_smul, hκL]
  have hdimS : r ≤ Module.finrank (ZMod 2) S := by
    have hli : LinearIndependent (ZMod 2) (fun j : Fin r => zv (M := n + r) (Fin.natAdd n j)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have := congrArg Prod.snd (congrFun hg (Fin.natAdd n j))
      rw [Finset.sum_apply, Finset.sum_eq_single j] at this
      · simpa [zv] using this
      · intro i _ hij
        have : Fin.natAdd n j ≠ Fin.natAdd n i := fun e => hij (Fin.natAdd_injective _ _ e).symm
        rw [Pi.smul_apply, zv, Pi.single_eq_of_ne this, smul_zero]
      · simp
    have h2 := hli.map' κL (LinearMap.ker_eq_bot.2 hκinj)
    have h3 : LinearIndependent (ZMod 2) (fun j : Fin r => (⟨_, hanc j⟩ : S)) :=
      LinearIndependent.of_comp S.subtype h2
    simpa using h3.fintype_card_le_finrank
  have hdimO : Module.finrank (ZMod 2) O ≤ Module.finrank (ZMod 2) S + 2 * n := by
    have h := finrank_orth S
    rw [← hO] at h
    omega
  -- light cones of the terms of Q Z_i Q†
  have hZ : ∀ i : Fin (n + r), ∃ (c : V (n + r) → ℂ) (F : Finset (Fin (n + r))), F.card ≤ 2^D ∧
      Q * P (zv i) * Qᴴ = (∑ a, c a • P a) ∧ ∀ a, c a ≠ 0 → ∀ x, x ∉ F → a x = 0 := by
    intro i
    obtain ⟨c, hc⟩ := P_span (n + r) (Q * P (zv i) * Qᴴ)
    obtain ⟨_, F, _, _, _, hcard, _, hA⟩ := circ_cone (radj Ls) (radj_IsL Ls hIs) {i}
    have hsup : Supp {i} (P (zv i)) := by
      refine Supp_P _ (fun x hx => ?_)
      rw [Finset.mem_singleton] at hx
      rw [zv, Pi.single_eq_of_ne hx]
    have h2 := (hA _ hsup).2
    rw [cm_adj, conjTranspose_conjTranspose, ← hQc] at h2
    refine ⟨c, F, ?_, hc, fun a ha => coef_supp h2 c hc a ha⟩
    rw [Finset.card_singleton, mul_one] at hcard
    refine hcard.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    simpa [radj] using hlen
  choose cf Fc hFc hcf hsupp using hZ
  have hkey := key_span Q hQu η hη hne cf hcf
  obtain ⟨L0, hL0, hL0c, hL0s⟩ := small_span S O (Lset Q η cf) hSO (fun a ha => ha.1) hkey
    (2*n) hdimO
  have hia : ∀ a : L0, ∃ i, cf i a.1 ≠ 0 := fun a => (hL0 a.2).2
  choose ia hia using hia
  set E : Finset (Fin (n + r)) := Finset.univ.biUnion (fun a : L0 => Fc (ia a)) with hE
  have hEc : E.card ≤ 2 * n * 2^D := by
    refine (Finset.card_biUnion_le_card_mul _ _ (2^D) (fun a _ => hFc _)).trans ?_
    refine Nat.mul_le_mul_right _ ?_
    simpa using hL0c
  have hspanE : ∀ t ∈ Submodule.span (ZMod 2) (↑L0 : Set (V (n + r))), ∀ x, x ∉ E → t x = 0 := by
    intro t ht x hx
    induction ht using Submodule.span_induction with
    | mem a ha =>
      refine hsupp _ a (hia ⟨a, ha⟩) x (fun h => hx ?_)
      exact Finset.mem_biUnion.2 ⟨⟨a, ha⟩, Finset.mem_univ _, h⟩
    | zero => rfl
    | add a b _ _ iha ihb => rw [Pi.add_apply, iha, ihb, add_zero]
    | smul c a _ iha => rw [Pi.smul_apply, iha, smul_zero]
  -- the system labels commuting with the stabilizer
  set ca : Fin n ↪ Fin (n + r) := Fin.castAddEmb r with hca
  set N : Submodule (ZMod 2) (V n) := O.comap (κL ∘ₗ pushL ca) with hN
  obtain ⟨wf, hwf⟩ := span_family N
  have hwfO : ∀ i, κ (push ca (wf i)) ∈ O := by
    intro i
    have : wf i ∈ N := hwf ▸ Submodule.subset_span ⟨i, rfl⟩
    exact this
  have hsplit : ∀ i, ∃ t ∈ Submodule.span (ZMod 2) (↑L0 : Set (V (n + r))), ∃ g ∈ S,
      t + g = κ (push ca (wf i)) := fun i => Submodule.mem_sup.1 (hL0s (hwfO i))
  choose t ht g hg htg using hsplit
  have htO : ∀ i, t i ∈ O := fun i =>
    Submodule.span_le.2 (fun a ha => (hL0 ha).1) (ht i)
  have hτ : ∀ i, ∃ τ : ℂ, P (g i) *ᵥ η = τ • η := fun i => hg i
  choose τ hτ using hτ
  have hτ4 : ∀ i, (τ i)^4 = 1 := by
    intro i
    rcases Stab_pm η hne _ _ (hτ i) with h | h <;> rw [h] <;> norm_num
  set α : Fin (2*n) → ℂ := fun i =>
    σ (push ca (wf i)) * (ph (t i) (g i))⁻¹ * τ i with hα
  have hα4 : ∀ i, (α i)^4 = 1 := by
    intro i
    have h1 : (σ (push ca (wf i)))^4 = 1 := by
      rcases hσ (push ca (wf i)) with h | h <;> rw [h] <;> norm_num
    simp only [hα, mul_pow, inv_pow, h1, ph_pow, hτ4, inv_one, mul_one]
  have hal : ∀ i, ∃ k : Fin 4, α i = Complex.I ^ k.val := fun i => pow4_cases _ (hα4 i)
  choose al hal using hal
  -- pruning
  obtain ⟨Ls', F, hlen', hIs', hEF, hFcard, hgF, hcone⟩ := circ_cone Ls hIs E
  have hFm : F.card ≤ m := by
    refine hFcard.trans ?_
    refine (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hlen) hEc).trans (le_of_eq ?_)
    rw [hm, show 2*D+1 = D + D + 1 by ring, pow_succ, pow_add]
    ring
  set ι := enum F with hι
  set μ : Fin F.card ↪ Fin m := Fin.castLEEmb hFm with hμ
  have hrange : Finset.univ.map ι = F := by
    ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j, _, rfl⟩
      exact (mem_range_enum F _).1 ⟨j, rfl⟩
    · intro h
      obtain ⟨j, hj⟩ := (mem_range_enum F x).2 h
      exact ⟨j, Finset.mem_univ _, hj⟩
  obtain ⟨Ls1, Q0, hlen1, hIs1, hQ0, hQ1⟩ := circ_relabel ι μ Ls'
    (fun L hL g hg => hrange.symm ▸ hgF L hL g hg) hIs'
  set tT : Fin (2*n) → V m := fun i => push μ (fun j => t i (ι j)) with htT
  refine ⟨wf, al, tT, Ls1, by omega, hIs1, fun w => ?_⟩
  -- the expectation on the system register
  have hexp : star ψ ⬝ᵥ (P w *ᵥ ψ) = star η ⬝ᵥ ((Cᴴ * P (push ca w) * C) *ᵥ η) := by
    rw [← anc (r := r) ψ (P w), ← hca, ← P_push, ← hΨ]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hCη]
    conv_rhs => rw [← hCΨ]
    rw [unit_inner]
    exact Unitary.star_mem hC.1
  rw [hexp]
  unfold val
  by_cases h : ∃ c : Fin (2*n) → ZMod 2, ∑ i, c i • wf i = w
  swap
  · rw [dif_neg h]
    have hwN : w ∉ N := by
      intro hw
      rw [← hwf] at hw
      exact h ((Submodule.mem_span_range_iff_exists_fun _).1 hw)
    have : κ (push ca w) ∉ O := hwN
    obtain ⟨g0, hg0, hne0⟩ : ∃ g0 ∈ S, sp g0 (κ (push ca w)) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact this fun x hx => hcon x hx
    rw [hκ, Matrix.smul_mulVec, dotProduct_smul, exp_zero η hne _ g0 hg0 hne0, smul_zero]
  rw [dif_pos h]
  set c := h.choose with hc
  have hcw : ∑ i, c i • wf i = w := h.choose_spec
  -- product decomposition
  set X : Fin (2*n) → Matrix (Qubits (n + r)) (Qubits (n + r)) ℂ := fun i =>
    P (c i • push ca (wf i)) with hX
  set β := beta (fun i => c i • wf i) with hβ
  have hβ4 : β^4 = 1 := (beta_spec _).1
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0] at hβ4
    norm_num at hβ4
  have hprod : (List.ofFn X).prod = β • P (push ca w) := by
    have h1 := congrArg (emb ca) (beta_spec (fun i => c i • wf i)).2
    rw [emb_list_prod, List.map_ofFn, hcw] at h1
    have h2 : (emb ca ∘ fun i => P (c i • wf i)) = X := by
      funext i
      show emb ca (P (c i • wf i)) = P (c i • push ca (wf i))
      rw [← P_push, ← pushL_apply, map_smul, pushL_apply]
    rw [h2] at h1
    rw [h1, P_push, ← hβ]
    ext x y
    simp [emb_apply]
  set R : Fin (2*n) → Matrix (Qubits (n + r)) (Qubits (n + r)) ℂ := fun i => Cᴴ * X i * C with hR
  have hconj : Cᴴ * P (push ca w) * C = β⁻¹ • ((List.finRange (2*n)).map R).prod := by
    have h1 := conj_list_prod C hC1 hC2 X (List.finRange (2*n))
    rw [← List.ofFn_eq_map, hprod, mul_smul_comm, smul_mul_assoc] at h1
    rw [← h1, smul_smul, inv_mul_cancel₀ hβ0, one_smul]
  set T : Fin (2*n) → Matrix (Qubits (n + r)) (Qubits (n + r)) ℂ := fun i => P (c i • t i) with hT
  have hRT : ∀ l : List (Fin (2*n)), (l.map R).prod *ᵥ η
      = (l.map fun i => (α i)^(c i).val).prod • ((l.map T).prod *ᵥ η) := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
      have hone : R i *ᵥ ((l.map T).prod *ᵥ η)
          = (α i)^(c i).val • (T i *ᵥ ((l.map T).prod *ᵥ η)) := by
        rcases zmod2_cases (c i) with h0 | h1
        · have e1 : R i = 1 := by
            simp only [hR, hX, h0, zero_smul, P_zero, mul_one, hC1]
          have e2 : T i = 1 := by simp only [hT, h0, zero_smul, P_zero]
          rw [e1, e2, h0, ZMod.val_zero, pow_zero, one_smul]
        · have e1 : R i = (σ (push ca (wf i)) * (ph (t i) (g i))⁻¹) • (P (t i) * P (g i)) := by
            simp only [hR, hX, h1, one_smul]
            rw [hκ, ← htg i, ← smul_smul, P_mul, smul_smul (ph _ _)⁻¹,
              inv_mul_cancel₀ (ph_ne _ _), one_smul]
          have e2 : T i = P (t i) := by simp only [hT, h1, one_smul]
          have hcomm : Commute (P (g i)) (l.map T).prod := by
            refine Commute.list_prod_right _ _ (fun Y hY => ?_)
            obtain ⟨j, _, rfl⟩ := List.mem_map.1 hY
            refine P_commute _ _ ?_
            have : c j • t j ∈ O := O.smul_mem _ (htO j)
            have h3 := this (g i) (hg i)
            exact h3
          have h5 : P (g i) *ᵥ ((l.map T).prod *ᵥ η) = τ i • ((l.map T).prod *ᵥ η) := by
            rw [Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec, hτ, Matrix.mulVec_smul]
          have h6 : (c i).val = 1 := by rw [h1]; rfl
          rw [e1, e2, h6, pow_one, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h5,
            Matrix.mulVec_smul, smul_smul]
      rw [hone, smul_smul, ← Matrix.mulVec_mulVec, mul_comm]
  have hZop : ((List.finRange (2*n)).map T).prod = Zop c t := by
    unfold Zop
    rw [List.ofFn_eq_map]
  have hαal : ((List.finRange (2*n)).map fun i => (α i)^(c i).val).prod
      = (List.ofFn fun i => (Complex.I ^ (al i).val) ^ (c i).val).prod := by
    rw [List.ofFn_eq_map]
    simp only [← hal]
  rw [hconj, Matrix.smul_mulVec, dotProduct_smul, hRT, dotProduct_smul, hZop, hαal]
  simp only [smul_eq_mul]
  rw [mul_assoc]
  congr 2
  -- light cone and relabelling
  have htE : ∀ i, ∀ x, x ∉ E → t i x = 0 := fun i => hspanE _ (ht i)
  have hsupZ : Supp E (Zop c t) := by
    unfold Zop
    refine List.prod_induction (Supp E) (fun _ _ => Supp.mul) ?_ (fun Y hY => ?_)
    · intro b _; rw [mul_one, one_mul]
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hY
      refine Supp_P _ (fun x hx => ?_)
      rw [Pi.smul_apply, htE i x hx, smul_zero]
  have htr : ∀ i, push ι (fun j => t i (ι j)) = t i := by
    intro i
    refine push_comp ι _ (fun x hx => htE i x (fun h => hx ?_))
    exact (mem_range_enum F x).2 (hEF h)
  set Z0 := Zop c (fun i j => t i (ι j)) with hZ0
  have hZι : Zop c t = emb ι Z0 := by
    rw [hZ0]
    unfold Zop
    rw [emb_list_prod, List.map_ofFn]
    congr 2
    funext i
    show P (c i • t i) = emb ι (P (c i • fun j => t i (ι j)))
    rw [← P_push, ← pushL_apply, map_smul, pushL_apply, htr]
  have hZμ : Zop c tT = emb μ Z0 := by
    rw [hZ0]
    unfold Zop
    rw [emb_list_prod, List.map_ofFn]
    congr 2
    funext i
    show P (c i • tT i) = emb μ (P (c i • fun j => t i (ι j)))
    rw [← P_push, ← pushL_apply μ, map_smul, pushL_apply]
  have h1 : star η ⬝ᵥ (Zop c t *ᵥ η) = (Qᴴ * Zop c t * Q) 0 0 := by
    rw [hη, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ket0_eq]
    simp
  have h2 : Qᴴ * Zop c t * Q = (cm Ls')ᴴ * Zop c t * cm Ls' := by
    rw [hQc]; exact (hcone _ hsupZ).1
  rw [h1, h2, hQ0, hZι, hQ1, hZμ, ← emb_conj, ← emb_conj, ← emb_mul, ← emb_mul, ← emb_mul,
    ← emb_mul, emb_zero_zero, emb_zero_zero]

end QPSpinProfile.Dev.T416
end

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.T416

open Matrix QPSpinProfile QPSpinProfile.Supplement MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

/-! ### norm bounds -/

lemma entry_le_norm {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) (x y : m) :
    ‖A x y‖ ≤ ‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec A (EuclideanSpace.single y (1:ℂ))
  have h1 : ‖EuclideanSpace.single y (1:ℂ)‖ = 1 := by simp
  rw [h1, mul_one] at h
  refine le_trans ?_ h
  refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ x)
  simp

lemma norm_single_le {m : Type*} [Fintype m] [DecidableEq m] (x y : m) (z : ℂ) :
    ‖Matrix.single x y z‖ ≤ ‖z‖ := by
  have h : (Matrix.single x y z)ᴴ * Matrix.single x y z
      = Matrix.diagonal (Pi.single y (star z * z)) := by
    rw [Matrix.conjTranspose_single, Matrix.single_mul_single_same, Matrix.diagonal_single]
  have h2 := Matrix.l2_opNorm_conjTranspose_mul_self (Matrix.single x y z)
  rw [h, Matrix.l2_opNorm_diagonal] at h2
  have h3 : ‖(Pi.single y (star z * z) : m → ℂ)‖ ≤ ‖z‖ * ‖z‖ := by
    rw [Pi.norm_single, norm_mul, norm_star]
  rw [h2] at h3
  exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 h3

lemma norm_le_sum {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    ‖A‖ ≤ ∑ x, ∑ y, ‖A x y‖ := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => norm_single_le _ _ _)

lemma prod_close {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] {ι : Type*} (l : List ι)
    (f g : ι → Matrix m m ℂ) (hf : ∀ i ∈ l, f i ∈ Matrix.unitaryGroup m ℂ)
    (hg : ∀ i ∈ l, g i ∈ Matrix.unitaryGroup m ℂ) (δ : ℝ) (h : ∀ i ∈ l, ‖f i - g i‖ ≤ δ) :
    ‖(l.map f).prod - (l.map g).prod‖ ≤ l.length * δ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := ih (fun i hi => hf i (List.mem_cons_of_mem _ hi))
      (fun i hi => hg i (List.mem_cons_of_mem _ hi)) (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have e : f a * (l.map f).prod - g a * (l.map g).prod
        = f a * ((l.map f).prod - (l.map g).prod) + (f a - g a) * (l.map g).prod := by
      rw [mul_sub, sub_mul]; abel
    have hG : (l.map g).prod ∈ Matrix.unitaryGroup m ℂ := by
      refine Submonoid.list_prod_mem _ fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact hg i (List.mem_cons_of_mem _ hi)
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, e, List.length_cons]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ (hf a List.mem_cons_self),
      CStarRing.norm_mul_mem_unitary _ hG]
    have := h a List.mem_cons_self
    push_cast
    linarith

lemma conj_close {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] (Q1 Q2 Z : Matrix m m ℂ)
    (h1 : Q1 ∈ Matrix.unitaryGroup m ℂ) (h2 : Q2 ∈ Matrix.unitaryGroup m ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup m ℂ) (x y : m) :
    ‖(Q1ᴴ * Z * Q1) x y - (Q2ᴴ * Z * Q2) x y‖ ≤ 2 * ‖Q1 - Q2‖ := by
  rw [← Matrix.sub_apply]
  refine (entry_le_norm _ _ _).trans ?_
  have e : Q1ᴴ * Z * Q1 - Q2ᴴ * Z * Q2
      = (Q1ᴴ * Z) * (Q1 - Q2) + (Q1 - Q2)ᴴ * (Z * Q2) := by
    rw [Matrix.conjTranspose_sub]
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  have u1 : Q1ᴴ * Z ∈ Matrix.unitaryGroup m ℂ := mul_mem (Unitary.star_mem h1) hZ
  have u2 : Z * Q2 ∈ Matrix.unitaryGroup m ℂ := mul_mem hZ h2
  rw [e, two_mul]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · exact CStarRing.norm_mem_unitary_mul _ u1
  · rw [CStarRing.norm_mul_mem_unitary _ u2, Matrix.l2_opNorm_conjTranspose]

/-! ### rounding -/

noncomputable def rnd (L : ℕ) (x : ℝ) : Fin (2*L+1) :=
  ⟨min ⌊(x+1) * L⌋₊ (2*L), by omega⟩

lemma rnd_close (L : ℕ) (hL : 0 < L) (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (h : rnd L x = rnd L y) : |x - y| ≤ 1 / L := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have key : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ (z+1) * L ∧ ⌊(z+1) * L⌋₊ ≤ 2*L := by
    intro z hz
    rw [abs_le] at hz
    have h0 : 0 ≤ (z+1) * L := mul_nonneg (by linarith) hL'.le
    refine ⟨h0, Nat.floor_le_of_le ?_⟩
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) hL'.le
  have e : ⌊(x+1) * L⌋₊ = ⌊(y+1) * L⌋₊ := by
    have := congrArg Fin.val h
    simp only [rnd] at this
    rwa [min_eq_left (key x hx).2, min_eq_left (key y hy).2] at this
  have a1 := Nat.floor_le (key x hx).1
  have a2 := Nat.lt_floor_add_one ((x+1) * L)
  have b1 := Nat.floor_le (key y hy).1
  have b2 := Nat.lt_floor_add_one ((y+1) * L)
  rw [e] at a1 a2
  have c : |(x - y) * L| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [abs_mul, abs_of_pos hL'] at c
  rw [le_div_iff₀ hL']
  exact c

noncomputable def cell (L : ℕ) (z : ℂ) : Fin (2*L+1) × Fin (2*L+1) := (rnd L z.re, rnd L z.im)

lemma cell_close (L : ℕ) (hL : 0 < L) (z w : ℂ) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (h : cell L z = cell L w) : ‖z - w‖ ≤ 2 / L := by
  have h1 := rnd_close L hL z.re w.re ((Complex.abs_re_le_norm _).trans hz)
    ((Complex.abs_re_le_norm _).trans hw) (congrArg Prod.fst h)
  have h2 := rnd_close L hL z.im w.im ((Complex.abs_im_le_norm _).trans hz)
    ((Complex.abs_im_le_norm _).trans hw) (congrArg Prod.snd h)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  have : (2:ℝ) / L = 1 / L + 1 / L := by ring
  rw [this]
  exact add_le_add h1 h2

/-! ### codes of circuits -/

abbrev GCode (m L : ℕ) := Fin m × Fin m ×
  (Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin (2*L+1) × Fin (2*L+1))

abbrev CCode (D m L : ℕ) := Fin D → Fin m → Option (GCode m L)

noncomputable def gcode {m : ℕ} (L : ℕ) (g : TG m) : GCode m L :=
  (g.i1, g.i2, fun a b c d => cell L (g.T a b c d))

noncomputable def ccode (D L : ℕ) {m : ℕ} (Ls : List (List (TG m))) : CCode D m L :=
  fun l j => ((Ls.getD l.val [])[j.val]?).map (gcode L)

lemma gate_close {m L : ℕ} (hL : 0 < L) (g h : TG m) (e : gcode L g = gcode L h) :
    ‖g.mat - h.mat‖ ≤ (4:ℝ)^m * (2 / L) := by
  have e1 : g.i1 = h.i1 := congrArg Prod.fst e
  have e2 : g.i2 = h.i2 := congrArg (fun q => q.2.1) e
  have e3 : (fun a b c d => cell L (g.T a b c d)) = fun a b c d => cell L (h.T a b c d) :=
    congrArg (fun q => q.2.2) e
  have hentry : ∀ x y, ‖(g.mat - h.mat) x y‖ ≤ 2 / L := by
    intro x y
    have b1 := entry_norm_bound_of_unitary g.unit x y
    have b2 := entry_norm_bound_of_unitary h.unit x y
    simp only [Matrix.sub_apply, TG.mat, gm, Matrix.of_apply, ← e1, ← e2] at b1 b2 ⊢
    split_ifs with hc
    · rw [if_pos hc] at b1 b2
      exact cell_close L hL _ _ b1 b2 (congrFun (congrFun (congrFun (congrFun e3 _) _) _) _)
    · rw [sub_zero, norm_zero]
      positivity
  refine (norm_le_sum _).trans ?_
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hentry x y).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, ← mul_pow]
  norm_num

lemma prod_range_pad {α β : Type*} [Monoid β] (f : α → β) (k : ℕ) (l : List α) (h : l.length ≤ k) :
    (l.map f).prod = ((List.range k).map fun j => (l[j]?).elim 1 f).prod := by
  induction k generalizing l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simp
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
    cases l with
    | nil =>
      have := ih [] (by simp)
      simp only [List.map_nil, List.prod_nil] at this ⊢
      simp [Function.comp_def]
    | cons a l =>
      rw [List.map_cons, List.prod_cons, ih l (by simpa using h)]
      simp [Function.comp_def]

lemma layer_len {m : ℕ} (K : List (TG m)) (h : IsL K) : K.length ≤ m := by
  have := disj_len Finset.univ K h (fun g _ => by
    rw [Finset.not_disjoint_iff]
    exact ⟨g.i1, by simp [TG.supp], Finset.mem_univ _⟩)
  exact this.trans ((Finset.card_le_univ _).trans (by simp))

lemma circ_close {D m L : ℕ} (hL : 0 < L) (Ls Ks : List (List (TG m))) (h1 : Ls.length ≤ D)
    (h2 : Ks.length ≤ D) (h3 : ∀ K ∈ Ls, IsL K) (h4 : ∀ K ∈ Ks, IsL K)
    (e : ccode D L Ls = ccode D L Ks) :
    ‖cm Ls - cm Ks‖ ≤ D * (m * ((4:ℝ)^m * (2 / L))) := by
  have hgetD : ∀ (Ms : List (List (TG m))), (∀ K ∈ Ms, IsL K) → ∀ l, IsL (Ms.getD l []) := by
    intro Ms hMs l
    rw [List.getD_eq_getElem?_getD]
    by_cases h : l < Ms.length
    · rw [List.getElem?_eq_getElem h]
      exact hMs _ (List.getElem_mem h)
    · rw [List.getElem?_eq_none (by omega)]
      exact List.Pairwise.nil
  have hpad : ∀ (Ms : List (List (TG m))), Ms.length ≤ D →
      cm Ms = ((List.range D).map fun l => lm (Ms.getD l [])).prod := by
    intro Ms h
    unfold cm
    rw [prod_range_pad lm D Ms h]
    congr 1
    refine List.map_congr_left fun l _ => ?_
    rw [List.getD_eq_getElem?_getD]
    cases Ms[l]? with
    | none => simp [lm]
    | some a => rfl
  rw [hpad Ls h1, hpad Ks h2]
  have := prod_close (List.range D) (fun l => lm (Ls.getD l [])) (fun l => lm (Ks.getD l []))
    (fun l _ => lm_unitary _) (fun l _ => lm_unitary _) (m * ((4:ℝ)^m * (2 / L))) ?_
  · simpa using this
  intro l hl
  rw [List.mem_range] at hl
  set A := Ls.getD l [] with hA
  set B := Ks.getD l [] with hB
  have lA : A.length ≤ m := layer_len A (hgetD Ls h3 l)
  have lB : B.length ≤ m := layer_len B (hgetD Ks h4 l)
  have pA : lm A = ((List.range m).map fun j => (A[j]?).elim 1 TG.mat).prod :=
    prod_range_pad TG.mat m A lA
  have pB : lm B = ((List.range m).map fun j => (B[j]?).elim 1 TG.mat).prod :=
    prod_range_pad TG.mat m B lB
  have un : ∀ o : Option (TG m), o.elim 1 TG.mat ∈ Matrix.unitaryGroup (Qubits m) ℂ := by
    intro o
    cases o with
    | none => exact one_mem _
    | some g => exact g.unit
  rw [pA, pB]
  have := prod_close (List.range m) (fun j => (A[j]?).elim 1 TG.mat)
    (fun j => (B[j]?).elim 1 TG.mat) (fun j _ => un _) (fun j _ => un _)
    ((4:ℝ)^m * (2 / L)) ?_
  · simpa using this
  intro j hj
  rw [List.mem_range] at hj
  have h5 : (A[j]?).map (gcode L) = (B[j]?).map (gcode L) :=
    congrFun (congrFun e ⟨l, hl⟩) ⟨j, hj⟩
  revert h5
  cases A[j]? with
  | none =>
    cases B[j]? with
    | none => intro _; simp; positivity
    | some b => simp
  | some a =>
    cases B[j]? with
    | none => simp
    | some b =>
      intro h5
      exact gate_close hL a b (by simpa using h5)

/-! ### the class -/

lemma state_norm {n : ℕ} (ψ : Qubits n → ℂ) (h : ∑ x, ‖ψ x‖ ^ 2 = 1) : star ψ ⬝ᵥ ψ = 1 := by
  have : star ψ ⬝ᵥ ψ = ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    unfold dotProduct
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, ← Complex.conj_mul']
    rfl
  rw [this, h, Complex.ofReal_one]

lemma class_density (D n : ℕ) (ρ : Matrix (Qubits n) (Qubits n) ℂ) (h : ρ ∈ revmagClean D n) :
    WildeQIT.IsDensityOperator ρ := by
  obtain ⟨ψ, h1, rfl, _⟩ := h
  refine ⟨Matrix.posSemidef_vecMulVec_self_star ψ, ?_⟩
  rw [Matrix.trace_vecMulVec, dotProduct_comm]
  exact state_norm ψ h1

lemma class_nonempty (D n : ℕ) : (revmagClean D n).Nonempty := by
  refine ⟨_, ket0 n, ?_, rfl, 0, 1, 1, ?_, ?_, ?_⟩
  · rw [Finset.sum_eq_single 0]
    · simp [ket0]
    · intro x _ hx
      simp [ket0, hx]
    · simp
  · refine ⟨one_mem _, fun w => ⟨w, 1, Or.inl rfl, ?_⟩⟩
    rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, one_smul]
  · exact ⟨[], by simp, by simp, by simp⟩
  · rw [Matrix.one_mul, Matrix.one_mulVec]
    funext x
    unfold withCleanAncillas ket0
    rw [if_pos (fun j => Fin.elim0 j), mul_one]
    rfl

lemma profile_vec {n p : ℕ} (ψ : Qubits n → ℂ) (Ps : PauliString n p) :
    profile p (vecMulVec ψ (star ψ)) Ps
      = (star ψ ⬝ᵥ (P (fun i => lab (Ps.1 i)) *ᵥ ψ)).re := by
  unfold profile
  have : Ps.mat = P (fun i => lab (Ps.1 i)) := pauliOp_eq Ps.1
  rw [this, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

lemma card_strings (n p : ℕ) : Fintype.card (PauliString n p) ≤ n.choose p * 4 ^ p := by
  classical
  let T : Finset (Fin n → Fin 4) := ((Finset.univ : Finset (Fin n)).powersetCard p).biUnion
    fun s => Fintype.piFinset fun i => if i ∈ s then Finset.univ else {0}
  have h1 : Fintype.card (PauliString n p) ≤ T.card := by
    rw [Fintype.card_subtype]
    refine Finset.card_le_card fun w hw => ?_
    rw [Finset.mem_filter] at hw
    refine Finset.mem_biUnion.2 ⟨Finset.univ.filter (fun i => w i ≠ 0),
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hw.2⟩, Fintype.mem_piFinset.2 fun i => ?_⟩
    split_ifs with h
    · exact Finset.mem_univ _
    · rw [Finset.mem_filter] at h
      rw [Finset.mem_singleton]
      by_contra hc
      exact h ⟨Finset.mem_univ _, hc⟩
  have h2 : T.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard p).card * 4 ^ p := by
    refine Finset.card_biUnion_le_card_mul _ _ _ fun s hs => ?_
    rw [Finset.mem_powersetCard] at hs
    rw [Fintype.card_piFinset]
    have : ∀ i : Fin n, (if i ∈ s then (Finset.univ : Finset (Fin 4)) else {0}).card
        = if i ∈ s then 4 else 1 := by
      intro i; split_ifs <;> simp
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const, hs.2]
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h2
  exact h1.trans h2

/-! ### covering number -/

lemma cover_of_code {n p : ℕ} {α κ : Type*} [Fintype κ] (S : Set α)
    (f : α → PauliString n p → ℝ) (code : α → κ) (ε : ℝ)
    (h : ∀ a ∈ S, ∀ b ∈ S, code a = code b → profileNorm (f a - f b) ≤ ε) :
    coverNum ε (f '' S) ≤ (Fintype.card κ : ℕ∞) := by
  classical
  rcases S.eq_empty_or_nonempty with hS | ⟨a0, ha0⟩
  · refine iInf_le_of_le ∅ (iInf_le_of_le (by simp [hS]) (by simp))
  have : ∀ c : κ, ∃ a : α, a ∈ S ∧ ((∃ b ∈ S, code b = c) → code a = c) := by
    intro c
    by_cases hc : ∃ b ∈ S, code b = c
    · obtain ⟨b, hb, e⟩ := hc
      exact ⟨b, hb, fun _ => e⟩
    · exact ⟨a0, ha0, fun h => absurd h hc⟩
  choose rep hrep hrep' using this
  refine iInf_le_of_le (Finset.univ.image fun c => f (rep c)) (iInf_le_of_le ?_ ?_)
  · rintro _ ⟨a, ha, rfl⟩
    rw [Set.mem_iUnion₂]
    refine ⟨f (rep (code a)), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    exact h a ha _ (hrep _) (hrep' _ ⟨a, ha, rfl⟩).symm
  · exact_mod_cast Finset.card_image_le.trans_eq Finset.card_univ

/-! ### the entropy bound -/

set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 100000

abbrev Code (D n L : ℕ) := (Fin (2*n) → V n) × (Fin (2*n) → Fin 4) ×
  (Fin (2*n) → V (2^(2*D+1) * n)) × CCode D (2^(2*D+1) * n) L

lemma class_cover (D n p L : ℕ) (hD : 1 ≤ D) (hn : 1 ≤ n) (hL : 0 < L) (ε : ℝ)
    (hε : (4:ℝ)^p * (2 * (D * ((2^(2*D+1) * n : ℕ) * ((4:ℝ)^(2^(2*D+1) * n) * (2 / L))))) ≤ ε) :
    coverNum ε (profileClass n p (revmagClean D n)) ≤ (Fintype.card (Code D n L) : ℕ∞) := by
  classical
  set m := 2^(2*D+1) * n with hm
  have hrep : ∀ ρ : Matrix (Qubits n) (Qubits n) ℂ, ∃ (c : Code D n L)
      (ψ : Qubits n → ℂ) (Ls1 : List (List (TG m))), ρ ∈ revmagClean D n →
      ρ = vecMulVec ψ (star ψ) ∧ Ls1.length ≤ D ∧ (∀ K ∈ Ls1, IsL K) ∧
      ccode D L Ls1 = c.2.2.2 ∧
      ∀ w : V n, star ψ ⬝ᵥ (P w *ᵥ ψ) = val c.1 c.2.1 c.2.2.1 (cm Ls1) w := by
    intro ρ
    by_cases h : ρ ∈ revmagClean D n
    · obtain ⟨ψ, h1, h2, r, C, Q, hC, hQ, hCQ⟩ := h
      obtain ⟨wf, al, tT, Ls1, a, b, c⟩ :=
        repr_state D n hn ψ (state_norm ψ h1) r C Q hC hQ hCQ
      exact ⟨(wf, al, tT, ccode D L Ls1), ψ, Ls1, fun _ => ⟨h2, a, b, rfl, c⟩⟩
    · exact ⟨(0, 0, 0, fun _ _ => none), 0, [], fun h' => absurd h' h⟩
  choose code ψf Lf hf using hrep
  refine cover_of_code _ _ code ε fun ρ hρ ρ' hρ' e => ?_
  obtain ⟨a1, a2, a3, a4, a5⟩ := hf ρ hρ
  obtain ⟨b1, b2, b3, b4, b5⟩ := hf ρ' hρ'
  set η : ℝ := 2 * (D * (m * ((4:ℝ)^m * (2 / L)))) with hη
  have hη0 : 0 ≤ η := by positivity
  have hclose : ‖cm (Lf ρ) - cm (Lf ρ')‖ ≤ D * (m * ((4:ℝ)^m * (2 / L))) :=
    circ_close hL _ _ a2 b2 a3 b3 (by rw [a4, b4, e])
  have hw : ∀ w : V n, ‖star (ψf ρ) ⬝ᵥ (P w *ᵥ ψf ρ) - star (ψf ρ') ⬝ᵥ (P w *ᵥ ψf ρ')‖ ≤ η := by
    intro w
    rw [a5, b5, ← e]
    unfold val
    split_ifs with h
    swap
    · rw [sub_zero, norm_zero]; exact hη0
    rw [← mul_sub, norm_mul, norm_mul]
    have n1 : ‖(beta fun i => h.choose i • (code ρ).1 i)⁻¹‖ = 1 := by
      rw [norm_inv, norm_of_pow4 _ (beta_spec _).1, inv_one]
    have n2 : ‖(List.ofFn fun i => (Complex.I ^ ((code ρ).2.1 i).val) ^ (h.choose i).val).prod‖
        = 1 := by
      rw [List.prod_ofFn, norm_prod]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [norm_pow, norm_pow, Complex.norm_I, one_pow, one_pow]
    rw [n1, n2, one_mul, one_mul]
    have hZu : Zop h.choose (code ρ).2.2.1 ∈ Matrix.unitaryGroup (Qubits m) ℂ := by
      refine Submonoid.list_prod_mem _ fun x hx => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact P_unitary _
    refine (conj_close _ _ _ (cm_unitary _) (cm_unitary _) hZu 0 0).trans ?_
    exact mul_le_mul_of_nonneg_left hclose (by norm_num)
  have hP : ∀ Ps : PauliString n p, ((profile p ρ - profile p ρ') Ps)^2 ≤ η^2 := by
    intro Ps
    have h1 : |(profile p ρ - profile p ρ') Ps| ≤ η := by
      have e1 : profile p ρ Ps = (star (ψf ρ) ⬝ᵥ (P (fun i => lab (Ps.1 i)) *ᵥ ψf ρ)).re := by
        conv_lhs => rw [a1]
        exact profile_vec _ _
      have e2 : profile p ρ' Ps
          = (star (ψf ρ') ⬝ᵥ (P (fun i => lab (Ps.1 i)) *ᵥ ψf ρ')).re := by
        conv_lhs => rw [b1]
        exact profile_vec _ _
      rw [Pi.sub_apply, e1, e2, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (hw _)
    exact sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  show profileNorm (profile p ρ - profile p ρ') ≤ ε
  unfold profileNorm
  refine le_trans ?_ hε
  have h4 : (0:ℝ) ≤ (4:ℝ)^p * η := by positivity
  refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq h4).le
  have hs : ∑ Ps : PauliString n p, ((profile p ρ - profile p ρ') Ps)^2
      ≤ (n.choose p : ℝ) * 4^p * η^2 := by
    refine (Finset.sum_le_sum fun Ps _ => hP Ps).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast card_strings n p
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  have h5 : ((n.choose p : ℝ))⁻¹ * (n.choose p : ℝ) ≤ 1 := by
    by_cases h : (n.choose p : ℝ) = 0
    · rw [h]; simp
    · rw [inv_mul_cancel₀ h]
  have h6 : (1:ℝ) ≤ 4^p := one_le_pow₀ (by norm_num)
  calc ((n.choose p : ℝ))⁻¹ * ((n.choose p : ℝ) * 4^p * η^2)
      = (((n.choose p : ℝ))⁻¹ * (n.choose p : ℝ)) * (4^p * η^2) := by ring
    _ ≤ 1 * (4^p * η^2) := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ ≤ (4^p * η)^2 := by
        rw [one_mul, mul_pow ((4:ℝ)^p) η]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg η)
        have : (4:ℝ)^p ≤ (4^p)^2 := le_self_pow₀ h6 two_ne_zero
        exact this

lemma card_code (D n L : ℕ) :
    Fintype.card (Code D n L) = (4^n)^(2*n) * (4^(2*n) * ((4^(2^(2*D+1) * n))^(2*n) *
      ((((2^(2*D+1) * n) * ((2^(2*D+1) * n) * ((2*L+1)*(2*L+1))^16) + 1)^(2^(2*D+1) * n))^D))) := by
  have h1 : ∀ k : ℕ, Fintype.card (V k) = 4^k := by
    intro k
    simp only [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  unfold Code CCode GCode
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, h1,
    ZMod.card]
  simp only [← pow_mul]

noncomputable def Aconst (D : ℕ) : ℝ :=
  Real.log 4 * (4 + 2 * (2^(2*D+1) : ℝ))
    + D * (2^(2*D+1) : ℝ) * (Real.log 2 + 2 * (2^(2*D+1) : ℝ)
      + 32 * (Real.log 28 + Real.log D + Real.log (2^(2*D+1) : ℝ) + (2^(2*D+1) : ℝ) * Real.log 4))

noncomputable def Bconst (D : ℕ) : ℝ := 32 * D * (2^(2*D+1) : ℝ)

lemma log_count (D n p K : ℕ) (hD : 1 ≤ D) (hn : 1 ≤ n) (m : ℕ) (hm : m = 2^(2*D+1) * n)
    (ε : ℝ) (hε : 0 < ε) (hK1 : 1 ≤ K)
    (hK : (K:ℝ) ≤ 28 * D * m * (4:ℝ)^m * (4:ℝ)^p / ε) :
    Real.log (((4^n)^(2*n) * (4^(2*n) * ((4^m)^(2*n) *
      (((m * (m * (K*K)^16) + 1)^m)^D))) : ℕ) : ℝ)
      ≤ Aconst D * n^2 + Bconst D * n * Real.log ((4:ℝ)^p * n / ε) := by
  set μ : ℝ := (2^(2*D+1) : ℝ) with hμ
  have hμ1 : 1 ≤ μ := one_le_pow₀ (by norm_num)
  have hmμ : (m:ℝ) = μ * n := by rw [hm, hμ]; push_cast; ring
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hD1 : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hm1 : 1 ≤ m := by
    rw [hm]; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by omega))
  have hm1' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hK1' : (1:ℝ) ≤ K := by exact_mod_cast hK1
  set X : ℝ := Real.log ((4:ℝ)^p * n / ε) with hX
  set l4 := Real.log 4 with hl4
  have hl40 : 0 ≤ l4 := Real.log_nonneg (by norm_num)
  have hlK : Real.log K ≤ Real.log 28 + Real.log D + Real.log μ + (m:ℝ) * l4 + X := by
    refine (Real.log_le_log (by positivity) hK).trans (le_of_eq ?_)
    have e : 28 * (D:ℝ) * m * (4:ℝ)^m * (4:ℝ)^p / ε
        = 28 * D * μ * (4:ℝ)^m * ((4:ℝ)^p * n / ε) := by
      rw [hmμ]; ring
    have hμ0 : μ ≠ 0 := by positivity
    have hD0 : (D:ℝ) ≠ 0 := by positivity
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    have hY : ((4:ℝ)^p * n / ε) ≠ 0 := by positivity
    rw [e, Real.log_mul (by positivity) hY, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hμ0, Real.log_mul (by norm_num) hD0, Real.log_pow (4:ℝ) m]
  have hlm : Real.log m ≤ m := Real.log_le_self (by positivity)
  have hlast : Real.log (((m * (m * (K*K)^16) + 1 : ℕ)) : ℝ)
      ≤ Real.log 2 + 2 * m + 32 * Real.log K := by
    have h1 : (((m * (m * (K*K)^16) + 1 : ℕ)) : ℝ) ≤ 2 * (m:ℝ)^2 * (K:ℝ)^32 := by
      have h2 : (1:ℝ) ≤ (m:ℝ)^2 * (K:ℝ)^32 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1') (one_le_pow₀ hK1')
      have e : (((m * (m * (K*K)^16) + 1 : ℕ)) : ℝ) = (m:ℝ)^2 * (K:ℝ)^32 + 1 := by
        push_cast; ring
      rw [e]; linarith
    refine (Real.log_le_log (by positivity) h1).trans ?_
    have hm0 : (m:ℝ) ≠ 0 := by positivity
    have hK0 : (K:ℝ) ≠ 0 := by positivity
    rw [Real.log_mul (mul_ne_zero two_ne_zero (pow_ne_zero _ hm0)) (pow_ne_zero _ hK0),
      Real.log_mul two_ne_zero (pow_ne_zero _ hm0), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have e : Real.log (((4^n)^(2*n) * (4^(2*n) * ((4^m)^(2*n) *
      (((m * (m * (K*K)^16) + 1)^m)^D))) : ℕ) : ℝ)
      = l4 * (2 * n^2 + 2 * n + 2 * m * n)
        + D * m * Real.log (((m * (m * (K*K)^16) + 1 : ℕ)) : ℝ) := by
    have hb : (((m * (m * (K*K)^16) + 1 : ℕ)) : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_mul (by positivity) (mul_ne_zero (by positivity) (mul_ne_zero (by positivity)
        (pow_ne_zero _ (pow_ne_zero _ hb)))),
      Real.log_mul (by positivity) (mul_ne_zero (by positivity)
        (pow_ne_zero _ (pow_ne_zero _ hb))),
      Real.log_mul (by positivity) (pow_ne_zero _ (pow_ne_zero _ hb))]
    simp only [Real.log_pow, ← hl4]
    push_cast
    ring
  rw [e]
  have hX0 : Real.log 28 + Real.log D + Real.log μ + (m:ℝ) * l4 + X
      ≤ n * (Real.log 28 + Real.log D + Real.log μ + μ * l4) + X := by
    rw [hmμ]
    have : 0 ≤ Real.log 28 + Real.log D + Real.log μ := by
      have h1 : 0 ≤ Real.log 28 := Real.log_nonneg (by norm_num)
      have h2 := Real.log_nonneg hD1
      have h3 := Real.log_nonneg hμ1
      linarith
    nlinarith
  have hbr : Real.log (((m * (m * (K*K)^16) + 1 : ℕ)) : ℝ)
      ≤ n * (Real.log 2 + 2 * μ + 32 * (Real.log 28 + Real.log D + Real.log μ + μ * l4))
        + 32 * X := by
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h3 : Real.log 2 ≤ n * Real.log 2 := le_mul_of_one_le_left h2 hn1
    have h4 := hlK.trans hX0
    have h5 : 2 * (m:ℝ) = n * (2 * μ) := by rw [hmμ]; ring
    nlinarith [hlast]
  have hDm : (D:ℝ) * m * Real.log (((m * (m * (K*K)^16) + 1 : ℕ)) : ℝ)
      ≤ D * m * (n * (Real.log 2 + 2 * μ + 32 * (Real.log 28 + Real.log D + Real.log μ + μ * l4))
        + 32 * X) := mul_le_mul_of_nonneg_left hbr (by positivity)
  have hfirst : l4 * (2 * n^2 + 2 * n + 2 * m * n) ≤ l4 * (4 + 2 * μ) * n^2 := by
    rw [hmμ, mul_assoc l4]
    refine mul_le_mul_of_nonneg_left ?_ hl40
    nlinarith
  refine (add_le_add hfirst hDm).trans (le_of_eq ?_)
  unfold Aconst Bconst
  rw [← hμ, ← hl4, hmμ]
  ring

lemma entropy (D n p : ℕ) (hD : 1 ≤ D) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    coverNum ε (profileClass n p (revmagClean D n)) ≠ ⊤ ∧
    Real.log ((coverNum ε (profileClass n p (revmagClean D n))).toNat : ℝ)
      ≤ Aconst D * n^2 + Bconst D * n * Real.log ((4:ℝ)^p * n / ε) := by
  set m := 2^(2*D+1) * n with hm
  have hm1 : 1 ≤ m := by
    rw [hm]; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by omega))
  set Y : ℝ := (4:ℝ)^p * (2 * (D * (m * ((4:ℝ)^m * 2)))) with hY
  have hD1 : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hm1' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have h4p : (1:ℝ) ≤ 4^p := one_le_pow₀ (by norm_num)
  have h4m : (1:ℝ) ≤ 4^m := one_le_pow₀ (by norm_num)
  have hY1 : 1 ≤ Y := by
    rw [hY]
    refine one_le_mul_of_one_le_of_one_le h4p ?_
    refine one_le_mul_of_one_le_of_one_le (by norm_num) ?_
    refine one_le_mul_of_one_le_of_one_le hD1 ?_
    refine one_le_mul_of_one_le_of_one_le hm1' ?_
    exact one_le_mul_of_one_le_of_one_le h4m (by norm_num)
  set L : ℕ := ⌈Y / ε⌉₊ with hLdef
  have hYε : 1 ≤ Y / ε := by
    rw [le_div_iff₀ hε]; linarith
  have hLge : Y / ε ≤ L := Nat.le_ceil _
  have hL0 : 0 < L := Nat.ceil_pos.2 (by linarith)
  have hL' : (0:ℝ) < L := by exact_mod_cast hL0
  have hLlt : (L:ℝ) < Y / ε + 1 := Nat.ceil_lt_add_one (by linarith)
  have hcov := class_cover D n p L hD hn hL0 ε (by
    rw [← hm]
    have e : (4:ℝ)^p * (2 * (D * (m * ((4:ℝ)^m * (2 / L))))) = Y / L := by rw [hY]; ring
    rw [e, div_le_iff₀ hL']
    rw [div_le_iff₀ hε] at hLge
    linarith)
  rw [card_code, ← hm] at hcov
  have hKb : ((2*L+1 : ℕ) : ℝ) ≤ 28 * D * m * (4:ℝ)^m * (4:ℝ)^p / ε := by
    have e : 28 * (D:ℝ) * m * (4:ℝ)^m * (4:ℝ)^p / ε = 7 * (Y / ε) := by rw [hY]; ring
    rw [e]
    push_cast
    linarith
  have hlog := log_count D n p (2*L+1) hD hn m hm ε hε (by omega) hKb
  set N : ℕ := (4^n)^(2*n) * (4^(2*n) * ((4^m)^(2*n) *
      (((m * (m * ((2*L+1)*(2*L+1))^16) + 1)^m)^D))) with hN
  have hN1 : 1 ≤ N := by
    rw [hN]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hne : coverNum ε (profileClass n p (revmagClean D n)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.coe_ne_top N) hcov
  refine ⟨hne, le_trans ?_ hlog⟩
  have h1 : (coverNum ε (profileClass n p (revmagClean D n))).toNat ≤ N := by
    have := ENat.toNat_le_toNat hcov (ENat.coe_ne_top N)
    simpa using this
  rcases Nat.eq_zero_or_pos (coverNum ε (profileClass n p (revmagClean D n))).toNat with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by exact_mod_cast hN1)
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast h1)

lemma Aconst_nonneg (D : ℕ) (hD : 1 ≤ D) : 0 ≤ Aconst D := by
  unfold Aconst
  have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h3 : 0 ≤ Real.log 28 := Real.log_nonneg (by norm_num)
  have h4 : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast hD)
  have h5 : 0 ≤ Real.log (2^(2*D+1) : ℝ) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  positivity

lemma gamma_limit (A B : ℝ) (p : ℕ) :
    Tendsto (fun n : ℕ => (A * n^2 + B * n * Real.log (Real.exp 1 * ((4:ℝ)^p * n) * n))
      / (n:ℝ)^2) atTop (𝓝 A) := by
  have h1 : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    exact this.comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => A + B * ((1 + Real.log ((4:ℝ)^p)) * (1 / n)
      + 2 * (Real.log n / n))) atTop (𝓝 (A + B * ((1 + Real.log ((4:ℝ)^p)) * 0 + 2 * 0))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2)))
  rw [mul_zero, mul_zero, add_zero, mul_zero, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n:ℝ) ≠ 0 := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    exact this.ne'
  have h4 : ((4:ℝ)^p) ≠ 0 := by positivity
  rw [Real.log_mul (mul_ne_zero (Real.exp_pos 1).ne' (mul_ne_zero h4 hn0)) hn0,
    Real.log_mul (Real.exp_pos 1).ne' (mul_ne_zero h4 hn0), Real.log_mul h4 hn0, Real.log_exp]
  field_simp
  ring

end QPSpinProfile.Dev.T416

namespace QPSpinProfile

open MeasureTheory Filter Topology QPSpinProfile.Supplement QPSpinProfile.Dev.T416

theorem Supplement.chk_theorem_4_16 :
    ∀ D : ℕ, 1 ≤ D → ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => gaussMeasure n p
        {g | c * Real.sqrt n ≤ deltaOpt n p (revmagClean D n) g}) atTop (𝓝 1) := by
  intro D hD
  obtain ⟨p₀, h⟩ := theorem_1_2.1 (Aconst D) (Aconst_nonneg D hD)
  refine ⟨max p₀ 1, fun p hp => ?_⟩
  obtain ⟨c, hc, h'⟩ := h p (le_trans (le_max_left _ _) hp)
  have hp1 : 1 ≤ p := le_trans (le_max_right _ _) hp
  refine ⟨c, hc, h' (fun n => revmagClean D n) (fun n => Aconst D * (n:ℝ)^2)
    (fun n => Bconst D * n) (fun n => (4:ℝ)^p * n) (fun n => class_nonempty D n)
    (fun n ρ hρ => class_density D n ρ hρ) (fun n hn => ?_) (fun n hn ε hε hε1 => ?_)
    (fun δ hδ => ?_)⟩
  · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast le_trans hp1 hn
    refine ⟨mul_nonneg (Aconst_nonneg D hD) (sq_nonneg _), ?_, ?_⟩
    · unfold Bconst; positivity
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hn1
  · exact entropy D n p hD (le_trans hp1 hn) ε hε hε1
  · have := gamma_limit (Aconst D) (Bconst D) p
    exact this.eventually (eventually_le_nhds (by linarith))

end QPSpinProfile
end

theorem solution : type_of% @QPSpinProfile.Supplement.chk_theorem_4_16 := @QPSpinProfile.Supplement.chk_theorem_4_16
