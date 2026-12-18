-- Prove2me | solution 1 for CoherentQLDPC.theorem_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:00:57.930926+00:00
-- url     : https://prove2.me/submissions/add46c3f-b16c-47c7-b54b-7c1fa4b75040

import Mathlib
import Definitions.hex_b1.hex_5c.Def_CoherentQLDPC_Noise
import Theorems.hex_c1.hex_ba.Thm_CoherentQLDPC_lemma_6
import Theorems.hex_5b.hex_51.Thm_CoherentQLDPC_lemma_9
import Theorems.hex_f9.hex_b2.Thm_CoherentQLDPC_theorem_3
import Theorems.hex_47.hex_17.Thm_CoherentQLDPC_lemma_10
import Theorems.hex_9f.hex_6d.Thm_CoherentQLDPC_lemma_13
import Theorems.hex_4e.hex_69.Thm_CoherentQLDPC_lemma_7

set_option autoImplicit false

open Matrix
open scoped ENNReal

open CoherentQLDPC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace T14Q

/-- The phase in `σ_a σ_b = ph a b • σ_{a ⊕ b}`. -/
def ph (a b : Fin 4) : ℂ :=
  (![![1, 1, 1, 1], ![1, 1, Complex.I, -Complex.I], ![1, -Complex.I, 1, Complex.I],
    ![1, Complex.I, -Complex.I, 1]] : Fin 4 → Fin 4 → ℂ) a b

/-- The Klein-group product of Pauli labels (bitwise xor of the 2-bit codes). -/
def pxor (a b : Fin 4) : Fin 4 :=
  (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] : Fin 4 → Fin 4 → Fin 4) a b

/-- The commutation sign of two Pauli labels. -/
def eps (a b : Fin 4) : ℂ := if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

lemma sigma_mul (a b : Fin 4) : sigma a * sigma b = ph a b • sigma (pxor a b) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sigma, ph, pxor, Matrix.mul_apply, Fin.sum_univ_two]

lemma sigma_comm (a b : Fin 4) : sigma a * sigma b = eps a b • (sigma b * sigma a) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sigma, eps, Matrix.mul_apply, Fin.sum_univ_two]

lemma eps_sq (a b : Fin 4) : eps a b * eps a b = 1 := by
  unfold eps; split_ifs <;> norm_num

lemma eps_zero_left (b : Fin 4) : eps 0 b = 1 := by simp [eps]
lemma eps_zero_right (a : Fin 4) : eps a 0 = 1 := by simp [eps]
lemma ph_zero_right (a : Fin 4) : ph a 0 = 1 := by fin_cases a <;> rfl
lemma ph_zero_left (b : Fin 4) : ph 0 b = 1 := by fin_cases b <;> rfl
lemma pxor_zero_right (a : Fin 4) : pxor a 0 = a := by fin_cases a <;> rfl
lemma pxor_zero_left (b : Fin 4) : pxor 0 b = b := by fin_cases b <;> rfl

lemma sigma_conjTranspose (a : Fin 4) : (sigma a)ᴴ = sigma a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [sigma]

lemma sigma_zero : sigma 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigma]

/-- Product of operators given qubit-wise. -/
def tens {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : QOp n :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

lemma pauliOp_eq_tens {n : ℕ} (p : PauliWord n) : pauliOp p = tens (fun i => sigma (p i)) := rfl

lemma tens_mul {n : ℕ} (M N : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tens M * tens N = tens (fun i => M i * N i) := by
  ext x y
  simp only [tens, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tens_smul {n : ℕ} (c : Fin n → ℂ) (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tens (fun i => c i • M i) = (∏ i, c i) • tens M := by
  ext x y
  simp only [tens, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma tens_one {n : ℕ} : tens (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [tens, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma pauliOp_mul {n : ℕ} (p q : PauliWord n) :
    pauliOp p * pauliOp q = (∏ i, ph (p i) (q i)) • pauliOp (fun i => pxor (p i) (q i)) := by
  rw [pauliOp_eq_tens, pauliOp_eq_tens, tens_mul, pauliOp_eq_tens, ← tens_smul]
  congr 1
  funext i
  exact sigma_mul _ _

/-- The commutation sign of two Pauli words. -/
def sgn {n : ℕ} (p q : PauliWord n) : ℂ := ∏ i, eps (p i) (q i)

lemma pauliOp_comm {n : ℕ} (p q : PauliWord n) :
    pauliOp p * pauliOp q = sgn p q • (pauliOp q * pauliOp p) := by
  rw [pauliOp_eq_tens, pauliOp_eq_tens, tens_mul, tens_mul, sgn, ← tens_smul]
  congr 1
  funext i
  exact sigma_comm _ _

lemma sgn_sq {n : ℕ} (p q : PauliWord n) : sgn p q * sgn p q = 1 := by
  unfold sgn
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => eps_sq _ _

lemma pauliOp_conjTranspose {n : ℕ} (p : PauliWord n) : (pauliOp p)ᴴ = pauliOp p := by
  ext x y
  simp only [pauliOp, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Matrix.conjTranspose_apply, sigma_conjTranspose]

lemma sigma_sq (a : Fin 4) : sigma a * sigma a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sigma, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliOp_sq {n : ℕ} (p : PauliWord n) : pauliOp p * pauliOp p = 1 := by
  rw [pauliOp_eq_tens, tens_mul, ← tens_one]
  congr 1
  funext i
  exact sigma_sq _

section syndrome

variable {n : ℕ} (C : StabilizerCode n)

/-- The sign `±1` of a generator. -/
def gsign (j : Fin C.m) : ℂ := if C.sign j then -1 else 1

lemma gen_eq (j : Fin C.m) : C.gen j = gsign C j • pauliOp (C.word j) := rfl

lemma gsign_sq (j : Fin C.m) : gsign C j * gsign C j = 1 := by
  unfold gsign; split_ifs <;> norm_num

lemma gen_sq (j : Fin C.m) : C.gen j * C.gen j = 1 := by
  rw [gen_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliOp_sq, gsign_sq, one_smul]

lemma pauli_gen_comm (p : PauliWord n) (j : Fin C.m) :
    pauliOp p * C.gen j = sgn p (C.word j) • (C.gen j * pauliOp p) := by
  rw [gen_eq, Matrix.mul_smul, Matrix.smul_mul, pauliOp_comm, smul_comm]

lemma sgn_eq_one_or (p q : PauliWord n) : sgn p q = 1 ∨ sgn p q = -1 := by
  have h := sgn_sq p q
  have : (sgn p q - 1) * (sgn p q + 1) = 0 := by ring_nf; rw [sq, h]; ring
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

lemma qop_one_ne_zero : (1 : QOp n) ≠ 0 := by
  intro h
  have := congrFun (congrFun h (fun _ => 0)) (fun _ => 0)
  simp at this

lemma syndromeOf_eq (p : PauliWord n) (j : Fin C.m) :
    C.syndromeOf p j = decide (sgn p (C.word j) = -1) := by
  unfold StabilizerCode.syndromeOf
  rcases sgn_eq_one_or p (C.word j) with h | h
  · have hc := pauli_gen_comm C p j
    rw [h, one_smul] at hc
    rw [decide_eq_decide]
    constructor
    · intro hanti
      exfalso
      rw [hc] at hanti
      -- `g P = -(g P)` forces `g P = 0`, impossible since `(g P)(P g) = 1`
      have h2 : C.gen j * pauliOp p = 0 := by
        have : (2 : ℂ) • (C.gen j * pauliOp p) = 0 := by
          rw [two_smul]; nth_rewrite 1 [hanti]; abel
        exact (smul_eq_zero.mp this).resolve_left (by norm_num)
      have h3 : C.gen j * pauliOp p * (pauliOp p * C.gen j) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pauliOp p), pauliOp_sq, Matrix.one_mul, gen_sq]
      rw [h2, Matrix.zero_mul] at h3
      exact qop_one_ne_zero (h3.symm)
    · intro h'
      rw [h] at h'
      norm_num at h'
  · have hc := pauli_gen_comm C p j
    rw [h, neg_one_smul] at hc
    simp [hc, h]

/-- `±1` according to a bit. -/
def bsign (b : Bool) : ℂ := if b then -1 else 1

lemma sgn_eq_bsign (p : PauliWord n) (j : Fin C.m) :
    sgn p (C.word j) = bsign (C.syndromeOf p j) := by
  rw [syndromeOf_eq, bsign]
  rcases sgn_eq_one_or p (C.word j) with h | h <;> simp [h]

/-- Pushing a matrix through a product of factors. -/
lemma push_list {X : QOp n} : ∀ (k : ℕ) (f g : Fin k → QOp n), (∀ i, X * f i = g i * X) →
    X * (List.ofFn f).prod = (List.ofFn g).prod * X
  | 0, f, g, _ => by simp
  | k + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← Matrix.mul_assoc, h 0,
      Matrix.mul_assoc, push_list k _ _ (fun i => h i.succ), Matrix.mul_assoc]

lemma pauli_synProj (p : PauliWord n) (s : Fin C.m → Bool) :
    pauliOp p * C.synProj s =
      C.synProj (fun j => xor (s j) (C.syndromeOf p j)) * pauliOp p := by
  unfold StabilizerCode.synProj
  apply push_list
  intro j
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, pauli_gen_comm, smul_smul, sgn_eq_bsign]
  have key : ∀ b1 b2 : Bool, (if b1 = true then (-1 : ℂ) else 1) * bsign b2 =
      (if (xor b1 b2) = true then (-1 : ℂ) else 1) := by
    intro b1 b2; cases b1 <;> cases b2 <;> simp [bsign]
  rw [key]

/-- The `j`-th factor `½(1 + (−1)^{t_j} g_j)` of `Π_t`. -/
noncomputable def fac (t : Fin C.m → Bool) (j : Fin C.m) : QOp n :=
  (1 / 2 : ℂ) • (1 + (if t j then (-1 : ℂ) else 1) • C.gen j)

lemma synProj_eq (t : Fin C.m → Bool) : C.synProj t = (List.ofFn (fac C t)).prod := rfl

section comm

variable (hcomm : ∀ i j, C.gen i * C.gen j = C.gen j * C.gen i)
include hcomm

lemma gen_comm_fac (t : Fin C.m → Bool) (i j : Fin C.m) : Commute (C.gen i) (fac C t j) := by
  unfold fac
  refine Commute.smul_right ?_ _
  refine Commute.add_right (Commute.one_right _) ?_
  exact Commute.smul_right (hcomm i j) _

lemma fac_comm (t t' : Fin C.m → Bool) (i j : Fin C.m) : Commute (fac C t i) (fac C t' j) := by
  unfold fac
  refine Commute.smul_left ?_ _
  refine Commute.add_left (Commute.one_left _) ?_
  refine Commute.smul_left ?_ _
  exact gen_comm_fac C hcomm t' i j

lemma gen_comm_synProj (t : Fin C.m → Bool) (j : Fin C.m) : Commute (C.gen j) (C.synProj t) := by
  rw [synProj_eq]
  apply Commute.list_prod_right
  intro b hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
  exact gen_comm_fac C hcomm t j i

lemma gen_mul_synProj (t : Fin C.m → Bool) (j : Fin C.m) :
    C.gen j * C.synProj t = bsign (t j) • C.synProj t := by
  rw [synProj_eq]
  have hmem : fac C t j ∈ List.ofFn (fac C t) := List.mem_ofFn.mpr ⟨j, rfl⟩
  have hperm := List.perm_cons_erase hmem
  have hpw : (List.ofFn (fac C t)).Pairwise Commute := by
    rw [List.pairwise_ofFn]
    intro i k _
    exact fac_comm C hcomm t t i k
  rw [hperm.prod_eq' hpw, List.prod_cons, ← Matrix.mul_assoc, ← Matrix.smul_mul]
  congr 1
  unfold fac bsign
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, gen_sq]
  split_ifs <;> module

lemma synProj_mul_codeProj (t : Fin C.m → Bool) (ht : t ≠ fun _ => false) :
    C.synProj t * C.codeProj = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, t j = true := by
    by_contra h
    push Not at h
    exact ht (funext fun j => by simpa using h j)
  have h1 : C.gen j * (C.synProj t * C.codeProj) = -(C.synProj t * C.codeProj) := by
    rw [← Matrix.mul_assoc, gen_mul_synProj C hcomm, hj, Matrix.smul_mul, bsign, if_pos rfl,
      neg_one_smul]
  have h2 : C.gen j * (C.synProj t * C.codeProj) = C.synProj t * C.codeProj := by
    rw [← Matrix.mul_assoc, (gen_comm_synProj C hcomm t j).eq, Matrix.mul_assoc]
    unfold StabilizerCode.codeProj
    rw [gen_mul_synProj C hcomm, bsign, if_neg (by simp), one_smul]
  rw [h2] at h1
  have : (2 : ℂ) • (C.synProj t * C.codeProj) = 0 := by
    rw [two_smul]; nth_rewrite 2 [h1]; abel
  exact (smul_eq_zero.mp this).resolve_left (by norm_num)

lemma codeProj_mul_gen (j : Fin C.m) : C.codeProj * C.gen j = C.codeProj := by
  unfold StabilizerCode.codeProj
  rw [← (gen_comm_synProj C hcomm _ j).eq]
  rw [gen_mul_synProj C hcomm, bsign, if_neg (by simp), one_smul]

lemma codeProj_idem : C.codeProj * C.codeProj = C.codeProj := by
  have hfac : ∀ j, C.codeProj * fac C (fun _ => false) j = C.codeProj := by
    intro j
    unfold fac
    rw [if_neg (by simp), one_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
      codeProj_mul_gen C hcomm]
    module
  have key : ∀ (k : ℕ) (f : Fin k → QOp n), (∀ i, C.codeProj * f i = C.codeProj) →
      C.codeProj * (List.ofFn f).prod = C.codeProj := by
    intro k
    induction k with
    | zero => intro f _; simp
    | succ k ih =>
      intro f hf
      rw [List.ofFn_succ, List.prod_cons, ← Matrix.mul_assoc, hf 0]
      exact ih _ (fun i => hf i.succ)
  conv_lhs => rw [StabilizerCode.codeProj, synProj_eq]
  exact key _ _ hfac

lemma synProj_mul_codeProj' (t : Fin C.m → Bool) :
    C.synProj t * C.codeProj = if t = (fun _ => false) then C.codeProj else 0 := by
  split_ifs with ht
  · rw [ht]; exact codeProj_idem C hcomm
  · exact synProj_mul_codeProj C hcomm t ht

end comm

end syndrome
end T14Q

namespace T14QT

open scoped MatrixOrder ComplexOrder

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma spec_nonneg (M : Matrix κ κ ℂ) : ∀ x ∈ spectrum ℝ (Mᴴ * M), 0 ≤ x := by
  intro x hx
  have hA := posSemidef_conjTranspose_mul_self M
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hA.eigenvalues_nonneg i

lemma sa (M : Matrix κ κ ℂ) : IsSelfAdjoint (Mᴴ * M) :=
  (posSemidef_conjTranspose_mul_self M).isHermitian

lemma fin_cont (M : Matrix κ κ ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ (Mᴴ * M)) :=
  Matrix.finite_real_spectrum.continuousOn _

/-- `|M| = (M†M)^{1/2}`. -/
noncomputable def absM (M : Matrix κ κ ℂ) : Matrix κ κ ℂ := cfc Real.sqrt (Mᴴ * M)
/-- The pseudo-inverse of `|M|`. -/
noncomputable def pinvM (M : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M)
/-- The support projection of `M†M`. -/
noncomputable def projM (M : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) (Mᴴ * M)
/-- The partial isometry of the polar decomposition `M = W |M|`. -/
noncomputable def polW (M : Matrix κ κ ℂ) : Matrix κ κ ℂ := M * pinvM M

lemma pinvM_herm (M : Matrix κ κ ℂ) : (pinvM M)ᴴ = pinvM M := by
  have : IsSelfAdjoint (pinvM M) := cfc_predicate _ _
  exact this

lemma projM_herm (M : Matrix κ κ ℂ) : (projM M)ᴴ = projM M := by
  have : IsSelfAdjoint (projM M) := cfc_predicate _ _
  exact this

lemma pinv_abs (M : Matrix κ κ ℂ) : pinvM M * absM M = projM M := by
  unfold pinvM absM projM
  rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
  refine cfc_congr fun x hx => ?_
  have hx0 := spec_nonneg M x hx
  split_ifs with h
  · subst h; simp
  · have : Real.sqrt x ≠ 0 := by
      rw [Real.sqrt_ne_zero']; exact lt_of_le_of_ne hx0 (Ne.symm h)
    exact inv_mul_cancel₀ this

lemma mul_projM (M : Matrix κ κ ℂ) : M * projM M = M := by
  have h0 : (M * (1 - projM M))ᴴ * (M * (1 - projM M)) = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, projM_herm]
    have e : (1 - projM M) * Mᴴ * (M * (1 - projM M)) = (1 - projM M) * (Mᴴ * M) * (1 - projM M) := by
      simp only [Matrix.mul_assoc]
    rw [e]
    have h1 : (1 - projM M) = cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) := by
      unfold projM
      rw [cfc_sub _ _ _ (fin_cont M _) (fin_cont M _), cfc_const_one ℝ (Mᴴ * M) (sa M)]
    rw [h1]
    calc cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) * (Mᴴ * M) *
          cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M)
        = cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) *
            cfc (fun x : ℝ => x) (Mᴴ * M) *
          cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) := by
          rw [cfc_id' ℝ (Mᴴ * M) (sa M)]
      _ = cfc (fun x : ℝ => (1 - if x = 0 then (0 : ℝ) else 1) * x *
            (1 - if x = 0 then (0 : ℝ) else 1)) (Mᴴ * M) := by
          rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _),
            ← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
      _ = cfc (fun _ : ℝ => (0 : ℝ)) (Mᴴ * M) := by
          refine cfc_congr fun x _ => ?_
          split_ifs with h
          · subst h; simp
          · simp
      _ = 0 := cfc_zero ℝ _
  have h1 := (Matrix.conjTranspose_mul_self_eq_zero).mp h0
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1
  exact h1.symm

lemma polW_abs (M : Matrix κ κ ℂ) : polW M * absM M = M := by
  unfold polW
  rw [Matrix.mul_assoc, pinv_abs, mul_projM]

lemma polW_star_polW (M : Matrix κ κ ℂ) : (polW M)ᴴ * polW M = projM M := by
  unfold polW
  rw [Matrix.conjTranspose_mul, pinvM_herm]
  have e : pinvM M * Mᴴ * (M * pinvM M) = pinvM M * (Mᴴ * M) * pinvM M := by
    simp only [Matrix.mul_assoc]
  rw [e]
  unfold pinvM projM
  calc cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * (Mᴴ * M) *
        cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M)
      = cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * cfc (fun x : ℝ => x) (Mᴴ * M) *
        cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) := by rw [cfc_id' ℝ (Mᴴ * M) (sa M)]
    _ = cfc (fun x : ℝ => (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹) (Mᴴ * M) := by
        rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _),
          ← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
    _ = cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) := by
        refine cfc_congr fun x hx => ?_
        have hx0 := spec_nonneg M x hx
        split_ifs with h
        · subst h; simp
        · have hs : Real.sqrt x ≠ 0 := by
            rw [Real.sqrt_ne_zero']; exact lt_of_le_of_ne hx0 (Ne.symm h)
          have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
          calc (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹
              = (Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ := by rw [h2]
            _ = 1 := by field_simp

lemma polW_star_M (M : Matrix κ κ ℂ) : (polW M)ᴴ * M = absM M := by
  unfold polW
  rw [Matrix.conjTranspose_mul, pinvM_herm, Matrix.mul_assoc]
  unfold pinvM absM
  calc cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * (Mᴴ * M)
      = cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * cfc (fun x : ℝ => x) (Mᴴ * M) := by
        rw [cfc_id' ℝ (Mᴴ * M) (sa M)]
    _ = cfc (fun x : ℝ => (Real.sqrt x)⁻¹ * x) (Mᴴ * M) := by
        rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
    _ = cfc Real.sqrt (Mᴴ * M) := by
        refine cfc_congr fun x hx => ?_
        have hx0 := spec_nonneg M x hx
        by_cases h : x = 0
        · subst h; simp
        · have hs : Real.sqrt x ≠ 0 := by
            rw [Real.sqrt_ne_zero']; exact lt_of_le_of_ne hx0 (Ne.symm h)
          have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
          calc (Real.sqrt x)⁻¹ * x = (Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x) := by rw [h2]
            _ = Real.sqrt x := by field_simp

lemma traceNorm_eq_polW (M : Matrix κ κ ℂ) :
    QAlgorithms.traceNorm M = ((polW M)ᴴ * M).trace.re := by
  rw [polW_star_M]; rfl

lemma projM_idem (M : Matrix κ κ ℂ) : projM M * projM M = projM M := by
  unfold projM
  rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
  refine cfc_congr fun x _ => ?_
  split_ifs <;> simp

lemma one_sub_proj_psd {Q : Matrix κ κ ℂ} (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) :
    (1 - Q).PosSemidef := by
  have : 1 - Q = (1 - Q)ᴴ * (1 - Q) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hQQ]
    abel
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

lemma pinv_proj (M : Matrix κ κ ℂ) : pinvM M * projM M = pinvM M := by
  unfold pinvM projM
  rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
  refine cfc_congr fun x _ => ?_
  split_ifs with h
  · subst h; simp
  · simp

lemma polW_polW_star_idem (M : Matrix κ κ ℂ) :
    polW M * (polW M)ᴴ * (polW M * (polW M)ᴴ) = polW M * (polW M)ᴴ := by
  have e : polW M * (polW M)ᴴ * (polW M * (polW M)ᴴ) =
      polW M * ((polW M)ᴴ * polW M) * (polW M)ᴴ := by simp only [Matrix.mul_assoc]
  rw [e, polW_star_polW]
  have h : polW M * projM M = polW M := by
    unfold polW; rw [Matrix.mul_assoc, pinv_proj]
  rw [h]

lemma one_sub_WWs_psd (M : Matrix κ κ ℂ) : (1 - polW M * (polW M)ᴴ).PosSemidef := by
  apply one_sub_proj_psd
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · exact polW_polW_star_idem M

lemma one_sub_WsW_psd (M : Matrix κ κ ℂ) : (1 - (polW M)ᴴ * polW M).PosSemidef := by
  rw [polW_star_polW]
  exact one_sub_proj_psd (projM_herm M) (projM_idem M)

lemma absM_psd (M : Matrix κ κ ℂ) : (absM M).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  unfold absM
  exact cfc_nonneg fun x _ => Real.sqrt_nonneg x


/-- Hölder-type bound: `|Tr(XP)| ≤ s Tr P` for `P ≥ 0` and `X†X ≤ s²`. -/
lemma abs_trace_mul_psd_le (X P : Matrix κ κ ℂ) (hP : P.PosSemidef) (s : ℝ) (hs : 0 ≤ s)
    (hX : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Xᴴ * X).PosSemidef) :
    ‖(X * P).trace‖ ≤ s * P.trace.re := by
  obtain ⟨V, d, hspec, hVV, hVV', hdnn, htrP⟩ : ∃ (V : Matrix κ κ ℂ) (d : κ → ℝ),
      P = V * Matrix.diagonal (fun k => (d k : ℂ)) * Vᴴ ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
        (∀ k, 0 ≤ d k) ∧ P.trace.re = ∑ k, d k := by
    refine ⟨(hP.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ), hP.isHermitian.eigenvalues,
      ?_, ?_, ?_, hP.eigenvalues_nonneg, ?_⟩
    · have := hP.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      exact this
    · have := (hP.isHermitian.eigenvectorUnitary).2
      rw [Matrix.mem_unitaryGroup_iff'] at this
      exact this
    · have := (hP.isHermitian.eigenvectorUnitary).2
      rw [Matrix.mem_unitaryGroup_iff] at this
      exact this
    · rw [hP.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
      simp
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix κ κ ℂ, Y = Vᴴ * X * V := ⟨_, rfl⟩
  have htr : (X * P).trace = ∑ k, Y k k * (d k : ℂ) := by
    rw [hspec]
    have e : X * (V * Matrix.diagonal (fun k => (d k : ℂ)) * Vᴴ) =
        (X * V * Matrix.diagonal (fun k => (d k : ℂ))) * Vᴴ := by simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hY, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal]
  have hpsd : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Yᴴ * Y).PosSemidef := by
    have h := hX.conjTranspose_mul_mul_same V
    have e : Vᴴ * (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Xᴴ * X) * V =
        ((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Yᴴ * Y := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV,
        sub_right_inj, hY, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      have e2 : Vᴴ * (Xᴴ * V) * (Vᴴ * X * V) = Vᴴ * Xᴴ * (V * Vᴴ) * X * V := by
        simp only [Matrix.mul_assoc]
      rw [e2, hVV', Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [e] at h
    exact h
  -- the diagonal entries of `Y` are bounded by `s`
  have hYkk : ∀ k, ‖Y k k‖ ≤ s := by
    intro k
    have h0 : 0 ≤ (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Yᴴ * Y) k k := hpsd.diag_nonneg
    have hre := (Complex.nonneg_iff.mp h0).1
    have hent : ((((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Yᴴ * Y) k k).re =
        s ^ 2 - ∑ j, ‖Y j k‖ ^ 2 := by
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.mul_apply, Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hent] at hre
    have hle : ‖Y k k‖ ^ 2 ≤ ∑ j, ‖Y j k‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖Y j k‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ k)
    have : ‖Y k k‖ ^ 2 ≤ s ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hs (by norm_num)).mp this
  rw [htr, htrP]
  calc ‖∑ k, Y k k * (d k : ℂ)‖ ≤ ∑ k, ‖Y k k * (d k : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ k, s * d k := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hdnn k)]
        exact mul_le_mul_of_nonneg_right (hYkk k) (hdnn k)
    _ = s * ∑ k, d k := by rw [Finset.mul_sum]


lemma psd_smul_nonneg {A : Matrix κ κ ℂ} (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    (((r : ℝ) : ℂ) • A).PosSemidef :=
  hA.smul (Complex.zero_le_real.mpr hr)

/-- **Key estimate.** If `U` is unitary and `‖U − c‖ ≤ s` (in the form `(U−c)†(U−c) ≤ s²`), then
`‖U Z U† − Z‖₁ ≤ 2 s ‖Z‖₁`. -/
lemma conj_sub_bound (U Z : Matrix κ κ ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (c : ℂ) (s : ℝ)
    (hs : 0 ≤ s)
    (hUc : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (U - c • 1)ᴴ * (U - c • 1)).PosSemidef) :
    QAlgorithms.traceNorm (U * Z * Uᴴ - Z) ≤ 2 * s * QAlgorithms.traceNorm Z := by
  obtain ⟨M, hM⟩ : ∃ M, M = U * Z * Uᴴ - Z := ⟨_, rfl⟩
  rw [← hM]
  obtain ⟨W, hW⟩ : ∃ W, W = polW M := ⟨_, rfl⟩
  have hWW : (1 - W * Wᴴ).PosSemidef := by rw [hW]; exact one_sub_WWs_psd M
  obtain ⟨E, hE⟩ : ∃ E, E = U - c • (1 : Matrix κ κ ℂ) := ⟨_, rfl⟩
  rw [← hE] at hUc
  set S : Matrix κ κ ℂ := ((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) with hS
  -- the operator `B` with `Tr(W† M) = Tr(B Z)`
  set B : Matrix κ κ ℂ := Uᴴ * Wᴴ * U - Wᴴ with hB
  have htrace : (Wᴴ * M).trace = (B * Z).trace := by
    rw [hM, hB, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub]
    congr 1
    rw [show Wᴴ * (U * Z * Uᴴ) = (Wᴴ * U * Z) * Uᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  -- `B = U† (A − A')`
  set A : Matrix κ κ ℂ := Wᴴ * E with hA
  set A' : Matrix κ κ ℂ := E * Wᴴ with hA'
  have hBA : B = Uᴴ * (A - A') := by
    rw [hB, hA, hA', hE]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, ← Matrix.mul_assoc, hU1]
    abel
  have hBB : Bᴴ * B = (A - A')ᴴ * (A - A') := by
    rw [hBA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [show (A - A')ᴴ * U * (Uᴴ * (A - A')) = (A - A')ᴴ * (U * Uᴴ) * (A - A') by
      simp only [Matrix.mul_assoc], hU2, Matrix.mul_one]
  -- `S − A†A ≥ 0` and `S − A'†A' ≥ 0`
  have hAA : (S - Aᴴ * A).PosSemidef := by
    have e : S - Aᴴ * A = (S - Eᴴ * E) + Eᴴ * (1 - W * Wᴴ) * E := by
      rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    rw [e]
    exact hUc.add (hWW.conjTranspose_mul_mul_same E)
  have hAA' : (S - A'ᴴ * A').PosSemidef := by
    have e : S - A'ᴴ * A' = ((s ^ 2 : ℝ) : ℂ) • (1 - W * Wᴴ) + W * (S - Eᴴ * E) * Wᴴ := by
      rw [hA', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, smul_sub,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul]
      abel
    rw [e]
    have h2 := hUc.mul_mul_conjTranspose_same W
    exact (psd_smul_nonneg hWW (sq_nonneg s)).add h2
  -- `4 s² − B†B ≥ 0`
  have hB4 : ((((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Bᴴ * B).PosSemidef := by
    rw [hBB]
    have e : (((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (A - A')ᴴ * (A - A') =
        ((2 : ℝ) : ℂ) • (S - Aᴴ * A) + ((2 : ℝ) : ℂ) • (S - A'ᴴ * A') + (A + A')ᴴ * (A + A') := by
      rw [hS, Matrix.conjTranspose_sub, Matrix.conjTranspose_add]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, smul_sub,
        smul_add, smul_smul]
      have : ((2 * s) ^ 2 : ℝ) = 2 * s ^ 2 + 2 * s ^ 2 := by ring
      rw [this, Complex.ofReal_add, add_smul]
      simp only [Complex.ofReal_mul]
      module
    rw [e]
    exact ((psd_smul_nonneg hAA (by norm_num)).add (psd_smul_nonneg hAA' (by norm_num))).add
      (posSemidef_conjTranspose_mul_self _)
  -- Hölder with the polar decomposition of `Z`
  obtain ⟨WZ, hWZ⟩ : ∃ WZ, WZ = polW Z := ⟨_, rfl⟩
  have hZ : Z = WZ * absM Z := by rw [hWZ, polW_abs]
  have hWZ1 : (1 - WZᴴ * WZ).PosSemidef := by rw [hWZ]; exact one_sub_WsW_psd Z
  have hX : ((((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (B * WZ)ᴴ * (B * WZ)).PosSemidef := by
    have e : (((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (B * WZ)ᴴ * (B * WZ) =
        WZᴴ * ((((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Bᴴ * B) * WZ +
          (((2 * s) ^ 2 : ℝ) : ℂ) • (1 - WZᴴ * WZ) := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, smul_sub, Matrix.mul_assoc]
      abel
    rw [e]
    exact (hB4.conjTranspose_mul_mul_same WZ).add (psd_smul_nonneg hWZ1 (sq_nonneg _))
  have hmain := abs_trace_mul_psd_le (B * WZ) (absM Z) (absM_psd Z) (2 * s) (by linarith) hX
  have htrZ : (B * Z).trace = (B * WZ * absM Z).trace := by
    conv_lhs => rw [hZ]
    rw [Matrix.mul_assoc]
  rw [traceNorm_eq_polW, ← hW, htrace, htrZ]
  calc ((B * WZ * absM Z).trace).re ≤ ‖(B * WZ * absM Z).trace‖ := Complex.re_le_norm _
    _ ≤ 2 * s * (absM Z).trace.re := hmain
    _ = 2 * s * QAlgorithms.traceNorm Z := rfl


/-! ### The gate `u = e^{−iηh}` in an eigenbasis of `h` -/
end T14QT

namespace T14QU

open T14QT
open scoped MatrixOrder ComplexOrder

section tn

variable {κ : Type} [Fintype κ] [DecidableEq κ]

local notation "N" => QAlgorithms.traceNorm

lemma hold_contr (W Z : Matrix κ κ ℂ) (hW : (1 - W * Wᴴ).PosSemidef) :
    ‖(Wᴴ * Z).trace‖ ≤ N Z := by
  obtain ⟨WZ, hWZ⟩ : ∃ WZ, WZ = polW Z := ⟨_, rfl⟩
  have hZ : Z = WZ * absM Z := by rw [hWZ, polW_abs]
  have hWZ1 : (1 - WZᴴ * WZ).PosSemidef := by rw [hWZ]; exact one_sub_WsW_psd Z
  have hX : ((((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (Wᴴ * WZ)ᴴ * (Wᴴ * WZ)).PosSemidef := by
    have e : ((((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (Wᴴ * WZ)ᴴ * (Wᴴ * WZ)) =
        WZᴴ * (1 - W * Wᴴ) * WZ + (1 - WZᴴ * WZ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [one_pow, Complex.ofReal_one, one_smul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.mul_assoc]
      abel
    rw [e]
    exact (hW.conjTranspose_mul_mul_same WZ).add hWZ1
  have h := abs_trace_mul_psd_le (Wᴴ * WZ) (absM Z) (absM_psd Z) 1 zero_le_one hX
  rw [one_mul] at h
  have e2 : (Wᴴ * Z).trace = (Wᴴ * WZ * absM Z).trace := by
    conv_lhs => rw [hZ]
    rw [Matrix.mul_assoc]
  rw [e2]
  exact h

lemma tn_nonneg (A : Matrix κ κ ℂ) : 0 ≤ N A := by
  have h := (absM_psd A).trace_nonneg
  exact (Complex.nonneg_iff.mp h).1

lemma tn_add (A B : Matrix κ κ ℂ) : N (A + B) ≤ N A + N B := by
  rw [traceNorm_eq_polW]
  have hW := one_sub_WWs_psd (A + B)
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have h1 := hold_contr (polW (A + B)) A hW
  have h2 := hold_contr (polW (A + B)) B hW
  have h3 := Complex.re_le_norm ((polW (A + B))ᴴ * A).trace
  have h4 := Complex.re_le_norm ((polW (A + B))ᴴ * B).trace
  linarith

lemma tn_conj_unitary (U Y : Matrix κ κ ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    N (U * Y * Uᴴ) ≤ N Y := by
  rw [traceNorm_eq_polW]
  set W := polW (U * Y * Uᴴ) with hWdef
  have hW := one_sub_WWs_psd (U * Y * Uᴴ)
  rw [← hWdef] at hW
  set V := Uᴴ * W * U with hV
  have hVc : (1 - V * Vᴴ).PosSemidef := by
    have hU2' : ∀ X : Matrix κ κ ℂ, U * (Uᴴ * X) = X := by
      intro X; rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
    have e : 1 - V * Vᴴ = Uᴴ * (1 - W * Wᴴ) * U := by
      rw [hV, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU1]
      simp only [Matrix.mul_assoc, hU2']
    rw [e]
    have := hW.conjTranspose_mul_mul_same U
    exact this
  have htr : (Wᴴ * (U * Y * Uᴴ)).trace = (Vᴴ * Y).trace := by
    rw [hV, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [show Wᴴ * (U * Y * Uᴴ) = (Wᴴ * U * Y) * Uᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr]
  exact (Complex.re_le_norm _).trans (hold_contr V Y hVc)

lemma absM_smul (c : ℂ) (A : Matrix κ κ ℂ) : absM (c • A) = (‖c‖ : ℂ) • absM A := by
  unfold absM
  have e : (c • A)ᴴ * (c • A) = ((‖c‖ ^ 2 : ℝ) : ℂ) • (Aᴴ * A) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [e, Complex.coe_smul, ← cfc_comp_smul (‖c‖ ^ 2) Real.sqrt (Aᴴ * A)
    Real.continuous_sqrt.continuousOn (sa A)]
  rw [cfc_congr (g := fun x => ‖c‖ * Real.sqrt x) (fun x hx => by
    simp only [smul_eq_mul]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)])]
  rw [cfc_const_mul _ _ _ (fin_cont A _), Complex.coe_smul]

lemma tn_smul (c : ℂ) (A : Matrix κ κ ℂ) : N (c • A) = ‖c‖ * N A := by
  show (absM (c • A)).trace.re = ‖c‖ * (absM A).trace.re
  rw [absM_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma tn_neg (A : Matrix κ κ ℂ) : N (-A) = N A := by
  rw [show -A = (-1 : ℂ) • A by simp, tn_smul]
  simp

lemma tn_sub_comm (A B : Matrix κ κ ℂ) : N (A - B) = N (B - A) := by
  rw [← tn_neg, neg_sub]

lemma tn_sum {ι' : Type} (s : Finset ι') (f : ι' → Matrix κ κ ℂ) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show (0 : Matrix κ κ ℂ) = (0 : ℂ) • (0 : Matrix κ κ ℂ) by simp, tn_smul]
    simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (tn_add _ _).trans (by linarith)

end tn
end T14QU

namespace T14QV

open T14QT T14QU
open scoped MatrixOrder ComplexOrder

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize



section synd

variable {n : ℕ} (C : StabilizerCode n)

lemma gen_herm (j : Fin C.m) : (C.gen j)ᴴ = C.gen j := by
  rw [T14Q.gen_eq, Matrix.conjTranspose_smul, T14Q.pauliOp_conjTranspose]
  congr 1
  unfold T14Q.gsign
  split_ifs <;> simp

lemma fac_herm (t : Fin C.m → Bool) (j : Fin C.m) : (T14Q.fac C t j)ᴴ = T14Q.fac C t j := by
  unfold T14Q.fac
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, gen_herm]
  congr 1
  · simp
  · congr 2
    split_ifs <;> simp

variable (hcomm : ∀ i j, C.gen i * C.gen j = C.gen j * C.gen i)
include hcomm

lemma synProj_herm (t : Fin C.m → Bool) : (C.synProj t)ᴴ = C.synProj t := by
  rw [T14Q.synProj_eq, Matrix.conjTranspose_list_prod, List.map_ofFn]
  have hf : (Matrix.conjTranspose ∘ T14Q.fac C t) = T14Q.fac C t := by
    funext j; exact fac_herm C t j
  rw [hf]
  have hpw : (List.ofFn (T14Q.fac C t)).reverse.Pairwise Commute := by
    rw [List.pairwise_reverse, List.pairwise_ofFn]
    intro i k _
    exact T14Q.fac_comm C hcomm t t k i
  exact (List.reverse_perm _).prod_eq' hpw

lemma synProj_mul_gen (t : Fin C.m → Bool) (j : Fin C.m) :
    C.synProj t * C.gen j = T14Q.bsign (t j) • C.synProj t := by
  rw [← (T14Q.gen_comm_synProj C hcomm t j).eq, T14Q.gen_mul_synProj C hcomm]

lemma synProj_idem (t : Fin C.m → Bool) : C.synProj t * C.synProj t = C.synProj t := by
  have hfac : ∀ j, C.synProj t * T14Q.fac C t j = C.synProj t := by
    intro j
    unfold T14Q.fac
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, synProj_mul_gen C hcomm,
      smul_smul]
    have : (if t j = true then (-1 : ℂ) else 1) * T14Q.bsign (t j) = 1 := by
      unfold T14Q.bsign; split_ifs <;> norm_num
    rw [this, one_smul, ← two_smul ℂ, smul_smul]
    norm_num
  have key : ∀ (k : ℕ) (f : Fin k → QOp n), (∀ i, C.synProj t * f i = C.synProj t) →
      C.synProj t * (List.ofFn f).prod = C.synProj t := by
    intro k
    induction k with
    | zero => intro f _; simp
    | succ k ih =>
      intro f hf
      rw [List.ofFn_succ, List.prod_cons, ← Matrix.mul_assoc, hf 0]
      exact ih _ (fun i => hf i.succ)
  conv_lhs => rw [T14Q.synProj_eq C t]
  exact key _ _ hfac

lemma synProj_orth (s t : Fin C.m → Bool) (hst : s ≠ t) : C.synProj s * C.synProj t = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, s j ≠ t j := Function.ne_iff.mp hst
  have h1 : C.gen j * (C.synProj s * C.synProj t) =
      T14Q.bsign (s j) • (C.synProj s * C.synProj t) := by
    rw [← Matrix.mul_assoc, T14Q.gen_mul_synProj C hcomm, Matrix.smul_mul]
  have h2 : C.gen j * (C.synProj s * C.synProj t) =
      T14Q.bsign (t j) • (C.synProj s * C.synProj t) := by
    rw [← Matrix.mul_assoc, (T14Q.gen_comm_synProj C hcomm s j).eq, Matrix.mul_assoc,
      T14Q.gen_mul_synProj C hcomm, Matrix.mul_smul]
  rw [h1] at h2
  have h3 : (T14Q.bsign (s j) - T14Q.bsign (t j)) • (C.synProj s * C.synProj t) = 0 := by
    rw [sub_smul, h2, sub_self]
  have h4 : T14Q.bsign (s j) - T14Q.bsign (t j) ≠ 0 := by
    unfold T14Q.bsign
    cases hs : s j <;> cases ht : t j <;> simp_all <;> norm_num
  exact (smul_eq_zero.mp h3).resolve_left h4

lemma proj_mul (s t : C.Syn) : C.proj s * C.proj t = if s = t then C.proj s else 0 := by
  unfold StabilizerCode.proj
  split_ifs with h
  · subst h; exact synProj_idem C hcomm s.1
  · exact synProj_orth C hcomm s.1 t.1 (fun h' => h (Subtype.ext h'))

end synd


section resol

variable {n : ℕ}

lemma sum_ofFn_prod : ∀ (m : ℕ) (f : Fin m → Bool → QOp n),
    ∑ t : Fin m → Bool, (List.ofFn fun j => f j (t j)).prod =
      (List.ofFn fun j => f j false + f j true).prod := by
  intro m
  induction m with
  | zero => intro f; simp
  | succ m ih =>
    intro f
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, List.prod_cons, Fin.cons_zero,
      Fin.cons_succ]
    simp only [← Finset.mul_sum, ih (fun j => f j.succ), Fintype.sum_bool, ← add_mul]
    rw [add_comm (f 0 true)]

variable (C : StabilizerCode n)

lemma sum_synProj : ∑ t : Fin C.m → Bool, C.synProj t = 1 := by
  unfold StabilizerCode.synProj
  rw [sum_ofFn_prod C.m (fun j b => ((1 / 2 : ℂ)) • (1 + (if b then (-1 : ℂ) else 1) • C.gen j))]
  have : ∀ j : Fin C.m, ((1 / 2 : ℂ)) • (1 + (if false = true then (-1 : ℂ) else 1) • C.gen j) +
      ((1 / 2 : ℂ)) • (1 + (if true = true then (-1 : ℂ) else 1) • C.gen j) = 1 := by
    intro j
    simp only [Bool.false_eq_true, if_false, if_true, one_smul, neg_smul, ← smul_add]
    rw [show (1 : QOp n) + C.gen j + (1 + -C.gen j) = (2 : ℂ) • 1 by rw [two_smul]; abel,
      smul_smul]
    norm_num
  apply List.prod_eq_one
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  exact this j

lemma sum_proj : ∑ s : C.Syn, C.proj s = 1 := by
  unfold StabilizerCode.proj
  calc ∑ s : C.Syn, C.synProj s.1
      = ∑ t ∈ Finset.univ.filter (fun t => C.synProj t ≠ 0), C.synProj t :=
        (Finset.sum_subtype (p := fun t => C.synProj t ≠ 0)
          (Finset.univ.filter fun t => C.synProj t ≠ 0) (by simp) (fun t => C.synProj t)).symm
    _ = ∑ t, C.synProj t := Finset.sum_filter_ne_zero _
    _ = 1 := sum_synProj C

end resol

section tp

variable {a b ι0 : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype ι0]
  [DecidableEq ι0]


lemma tn_psd' {κ : Type} [Fintype κ] [DecidableEq κ] {Y : Matrix κ κ ℂ} (hY : Y.PosSemidef) :
    N Y = Y.trace.re := by
  apply le_antisymm
  · rw [traceNorm_eq_polW]
    have hW := one_sub_WWs_psd Y
    have hX : ((((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) -
        ((polW Y)ᴴ)ᴴ * (polW Y)ᴴ).PosSemidef := by
      rw [Matrix.conjTranspose_conjTranspose]
      simpa using hW
    have h := abs_trace_mul_psd_le (polW Y)ᴴ Y hY 1 zero_le_one hX
    rw [one_mul] at h
    exact (Complex.re_le_norm _).trans h
  · have h1 : (1 - (1 : Matrix κ κ ℂ) * (1 : Matrix κ κ ℂ)ᴴ).PosSemidef := by
      simp only [Matrix.conjTranspose_one, Matrix.mul_one, sub_self]
      exact Matrix.PosSemidef.zero
    have h := hold_contr 1 Y h1
    rw [Matrix.conjTranspose_one, Matrix.one_mul] at h
    exact (Complex.re_le_norm _).trans h

lemma abs_trace_le_tn {κ : Type} [Fintype κ] [DecidableEq κ] (Z : Matrix κ κ ℂ) :
    ‖Z.trace‖ ≤ N Z := by
  have h1 : (1 - (1 : Matrix κ κ ℂ) * (1 : Matrix κ κ ℂ)ᴴ).PosSemidef := by
    simp only [Matrix.conjTranspose_one, Matrix.mul_one, sub_self]
    exact Matrix.PosSemidef.zero
  have h := hold_contr 1 Z h1
  rwa [Matrix.conjTranspose_one, Matrix.one_mul] at h

end tp
end T14QV

namespace T14G

open T14QT T14QU T14QV
open scoped MatrixOrder ComplexOrder Kronecker

local notation "N" => QAlgorithms.traceNorm

section gen

variable {p m κ : Type} [Fintype p] [DecidableEq p] [Fintype m] [DecidableEq m]
  [Fintype κ] [DecidableEq κ]

lemma tn_congr_inst {κ : Type} [Fintype κ] (i1 i2 : DecidableEq κ) (A : Matrix κ κ ℂ) :
    @QAlgorithms.traceNorm κ _ i1 A = @QAlgorithms.traceNorm κ _ i2 A := by
  obtain rfl : i1 = i2 := Subsingleton.elim _ _
  rfl

lemma psd_eq_zero_of_neg {X : Matrix κ κ ℂ} (h1 : X.PosSemidef) (h2 : (-X).PosSemidef) : X = 0 := by
  have a1 : (0 : Matrix κ κ ℂ) ≤ X := Matrix.nonneg_iff_posSemidef.mpr h1
  have a2 : X ≤ 0 := by rw [Matrix.le_iff, zero_sub]; exact h2
  exact le_antisymm a2 a1

lemma aat_of_ata (A : Matrix p m ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : (((c : ℝ) : ℂ) • (1 : Matrix m m ℂ) - Aᴴ * A).PosSemidef) :
    (((c : ℝ) : ℂ) • (1 : Matrix p p ℂ) - A * Aᴴ).PosSemidef := by
  rcases hc.lt_or_eq with hc | hc
  · have key : ((c : ℂ)) • ((c : ℂ) • (1 : Matrix p p ℂ) - A * Aᴴ) =
        ((c : ℂ) • (1 : Matrix p p ℂ) - A * Aᴴ)ᴴ * ((c : ℂ) • 1 - A * Aᴴ) +
          A * ((c : ℂ) • (1 : Matrix m m ℂ) - Aᴴ * A) * Aᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Complex.star_def,
        Complex.conj_ofReal]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_sub, smul_smul, Matrix.mul_assoc]
      abel
    have hpsd : (((c : ℂ)) • ((c : ℂ) • (1 : Matrix p p ℂ) - A * Aᴴ)).PosSemidef := by
      rw [key]; exact (posSemidef_conjTranspose_mul_self _).add (h.mul_mul_conjTranspose_same A)
    have := psd_smul_nonneg hpsd (r := c⁻¹) (inv_nonneg.mpr hc.le)
    rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one,
      one_smul] at this
  · subst hc
    simp only [Complex.ofReal_zero, zero_smul, zero_sub] at h ⊢
    have h0 : Aᴴ * A = 0 := psd_eq_zero_of_neg (posSemidef_conjTranspose_mul_self A) h
    have hA : A = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp h0
    subst hA
    simpa using Matrix.PosSemidef.zero

lemma hold_scaled (W Z : Matrix κ κ ℂ) (s : ℝ) (hs : 0 ≤ s)
    (hW : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - W * Wᴴ).PosSemidef) :
    ‖(Wᴴ * Z).trace‖ ≤ s * N Z := by
  rcases hs.lt_or_eq with hs | hs
  · set W' : Matrix κ κ ℂ := ((s⁻¹ : ℝ) : ℂ) • W with hW'
    have h1 : (1 - W' * W'ᴴ).PosSemidef := by
      have e : 1 - W' * W'ᴴ = (((s⁻¹ ^ 2 : ℝ) : ℂ)) •
          ((((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - W * Wᴴ)) := by
        rw [hW', Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub,
          smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul]
        congr 1
        · rw [show s⁻¹ ^ 2 * s ^ 2 = 1 by field_simp, Complex.ofReal_one, one_smul]
        · congr 2; ring
      rw [e]; exact psd_smul_nonneg hW (sq_nonneg _)
    have h2 := hold_contr W' Z h1
    rw [hW', Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, norm_smul,
      Complex.star_def, Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs)] at h2
    have := mul_le_mul_of_nonneg_left h2 hs.le
    rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at this
  · subst hs
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero,
      zero_smul, zero_sub] at hW
    have h0 : W * Wᴴ = 0 := by
      have := psd_eq_zero_of_neg (by simpa using posSemidef_conjTranspose_mul_self Wᴴ) hW
      exact this
    have : Wᴴ = 0 := by
      have := (Matrix.conjTranspose_mul_self_eq_zero (A := Wᴴ)).mp (by simpa using h0)
      exact this
    simp [this]

/-- Hölder-type bound `‖A Y B‖₁ ≤ ‖A‖ ‖B‖ ‖Y‖₁`, with operator norms as Loewner bounds. -/
lemma tn_mul_mul_le (A : Matrix p m ℂ) (B : Matrix m p ℂ) (Y : Matrix m m ℂ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : (((a : ℝ) : ℂ) • (1 : Matrix m m ℂ) - Aᴴ * A).PosSemidef)
    (hB : (((b : ℝ) : ℂ) • (1 : Matrix m m ℂ) - B * Bᴴ).PosSemidef) :
    N (A * Y * B) ≤ Real.sqrt a * Real.sqrt b * N Y := by
  set W := polW (A * Y * B) with hWdef
  have hW := one_sub_WWs_psd (A * Y * B)
  rw [← hWdef] at hW
  have hB' : (((b : ℝ) : ℂ) • (1 : Matrix p p ℂ) - Bᴴ * B).PosSemidef := by
    have := aat_of_ata Bᴴ b hb (by rwa [Matrix.conjTranspose_conjTranspose])
    rwa [Matrix.conjTranspose_conjTranspose] at this
  set X : Matrix m m ℂ := Aᴴ * W * Bᴴ with hX
  have htr : (Wᴴ * (A * Y * B)).trace = (Xᴴ * Y).trace := by
    rw [hX, show Wᴴ * (A * Y * B) = (Wᴴ * A * Y) * B by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hs : 0 ≤ Real.sqrt a * Real.sqrt b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (Real.sqrt a * Real.sqrt b) ^ 2 = a * b := by
    rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hXX : ((((Real.sqrt a * Real.sqrt b) ^ 2 : ℝ) : ℂ) • (1 : Matrix m m ℂ) - X * Xᴴ).PosSemidef := by
    have e : (((Real.sqrt a * Real.sqrt b) ^ 2 : ℝ) : ℂ) • (1 : Matrix m m ℂ) - X * Xᴴ =
        ((b : ℝ) : ℂ) • ((((a : ℝ) : ℂ) • (1 : Matrix m m ℂ) - Aᴴ * A)) +
        ((b : ℝ) : ℂ) • (Aᴴ * (1 - W * Wᴴ) * A) +
        (Wᴴ * A)ᴴ * ((((b : ℝ) : ℂ) • (1 : Matrix p p ℂ) - Bᴴ * B)) * (Wᴴ * A) := by
      rw [hsq, hX]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_sub,
        smul_smul, Matrix.mul_assoc, Complex.ofReal_mul]
      rw [mul_comm ((b : ℂ)) (a : ℂ)]
      abel
    rw [e]
    exact ((psd_smul_nonneg hA hb).add (psd_smul_nonneg (hW.conjTranspose_mul_mul_same A) hb)).add
      (hB'.conjTranspose_mul_mul_same (Wᴴ * A))
  rw [traceNorm_eq_polW, ← hWdef, htr]
  exact (Complex.re_le_norm _).trans (hold_scaled X Y _ hs hXX)

/-- Partial trace over the first factor. -/
def ptr {ι : Type} [Fintype ι] (Z : Matrix (ι × κ) (ι × κ) ℂ) : Matrix κ κ ℂ :=
  fun x y => ∑ i, Z (i, x) (i, y)

lemma tn_ptr_le {ι : Type} [Fintype ι] [DecidableEq ι] (Z : Matrix (ι × κ) (ι × κ) ℂ) :
    N (ptr Z) ≤ N Z := by
  set W := polW (ptr Z) with hWdef
  have hW := one_sub_WWs_psd (ptr Z)
  rw [← hWdef] at hW
  set X : Matrix (ι × κ) (ι × κ) ℂ := (1 : Matrix ι ι ℂ) ⊗ₖ W with hX
  have hXc : ∀ i a j b, Xᴴ (i, a) (j, b) = if i = j then star (W b a) else 0 := by
    intro i a j b
    simp only [hX, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  have htr : (Wᴴ * ptr Z).trace = (Xᴴ * Z).trace := by
    have e1 : (Xᴴ * Z).trace = ∑ i, ∑ a, ∑ b, star (W b a) * Z (i, b) (i, a) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, hXc, ite_mul,
        zero_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have e2 : (Wᴴ * ptr Z).trace = ∑ a, ∑ b, ∑ i, star (W b a) * Z (i, b) (i, a) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, ptr,
        Finset.mul_sum]
    rw [e1, e2]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  have hXX : (1 - X * Xᴴ).PosSemidef := by
    have e : 1 - X * Xᴴ = (1 : Matrix ι ι ℂ) ⊗ₖ (1 - W * Wᴴ) := by
      rw [hX, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul]
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h1 : i = j <;> by_cases h2 : a = b <;> simp [h1, h2]
    rw [e]; exact Matrix.PosSemidef.one.kronecker hW
  rw [traceNorm_eq_polW, ← hWdef, htr]
  exact (Complex.re_le_norm _).trans (hold_contr X Z hXX)

/-- Column stacking of a family of matrices. -/
def colM {ι : Type} (F : ι → Matrix p m ℂ) : Matrix (ι × p) m ℂ := fun ix y => F ix.1 ix.2 y

lemma colM_ct_mul {ι : Type} [Fintype ι] (F G : ι → Matrix p m ℂ) :
    (colM F)ᴴ * colM G = ∑ i, (F i)ᴴ * G i := by
  ext x y
  simp only [colM, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]

lemma ptr_colM {ι : Type} [Fintype ι] (F G : ι → Matrix p m ℂ) (Y : Matrix m m ℂ) :
    ptr (colM F * Y * (colM G)ᴴ) = ∑ i, F i * Y * (G i)ᴴ := by
  ext x y
  simp only [ptr, colM, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply]

lemma tn_sum_pair {ι : Type} [Fintype ι] [DecidableEq ι] (F G : ι → Matrix p m ℂ)
    (Y : Matrix m m ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : (((a : ℝ) : ℂ) • (1 : Matrix m m ℂ) - ∑ i, (F i)ᴴ * F i).PosSemidef)
    (hG : (((b : ℝ) : ℂ) • (1 : Matrix m m ℂ) - ∑ i, (G i)ᴴ * G i).PosSemidef) :
    N (∑ i, F i * Y * (G i)ᴴ) ≤ Real.sqrt a * Real.sqrt b * N Y := by
  rw [← ptr_colM]
  refine (tn_ptr_le _).trans ?_
  apply tn_mul_mul_le _ _ _ a b ha hb
  · rwa [colM_ct_mul]
  · rwa [Matrix.conjTranspose_conjTranspose, colM_ct_mul]

end gen

end T14G

namespace T14G

open T14QT T14QU T14QV
open scoped MatrixOrder ComplexOrder Kronecker

local notation "N" => QAlgorithms.traceNorm

section rect

variable {k κ : Type} [Fintype k] [DecidableEq k] [Fintype κ] [DecidableEq κ]

lemma spec_nonnegR (M : Matrix k κ ℂ) : ∀ x ∈ spectrum ℝ (Mᴴ * M), 0 ≤ x := by
  intro x hx
  have hA := posSemidef_conjTranspose_mul_self M
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hA.eigenvalues_nonneg i

lemma saR (M : Matrix k κ ℂ) : IsSelfAdjoint (Mᴴ * M) :=
  (posSemidef_conjTranspose_mul_self M).isHermitian

lemma fin_contR (M : Matrix k κ ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ (Mᴴ * M)) :=
  Matrix.finite_real_spectrum.continuousOn _

noncomputable def absR (M : Matrix k κ ℂ) : Matrix κ κ ℂ := cfc Real.sqrt (Mᴴ * M)
noncomputable def pinvR (M : Matrix k κ ℂ) : Matrix κ κ ℂ :=
  cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M)
noncomputable def projR (M : Matrix k κ ℂ) : Matrix κ κ ℂ :=
  cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) (Mᴴ * M)
noncomputable def polR (M : Matrix k κ ℂ) : Matrix k κ ℂ := M * pinvR M

lemma pinvR_herm (M : Matrix k κ ℂ) : (pinvR M)ᴴ = pinvR M := by
  have : IsSelfAdjoint (pinvR M) := cfc_predicate _ _
  exact this

lemma projR_herm (M : Matrix k κ ℂ) : (projR M)ᴴ = projR M := by
  have : IsSelfAdjoint (projR M) := cfc_predicate _ _
  exact this

lemma absR_herm (M : Matrix k κ ℂ) : (absR M)ᴴ = absR M := by
  have : IsSelfAdjoint (absR M) := cfc_predicate _ _
  exact this

lemma pinvR_abs (M : Matrix k κ ℂ) : pinvR M * absR M = projR M := by
  unfold pinvR absR projR
  rw [← cfc_mul _ _ _ (fin_contR M _) (fin_contR M _)]
  refine cfc_congr fun x hx => ?_
  have hx0 := spec_nonnegR M x hx
  split_ifs with h
  · subst h; simp
  · have : Real.sqrt x ≠ 0 := by
      rw [Real.sqrt_ne_zero']; exact lt_of_le_of_ne hx0 (Ne.symm h)
    exact inv_mul_cancel₀ this

lemma absR_mul_self (M : Matrix k κ ℂ) : absR M * absR M = Mᴴ * M := by
  unfold absR
  rw [← cfc_mul _ _ _ (fin_contR M _) (fin_contR M _)]
  conv_rhs => rw [← cfc_id' ℝ (Mᴴ * M) (saR M)]
  refine cfc_congr fun x hx => ?_
  exact Real.mul_self_sqrt (spec_nonnegR M x hx)

lemma mul_projR (M : Matrix k κ ℂ) : M * projR M = M := by
  have h0 : (M * (1 - projR M))ᴴ * (M * (1 - projR M)) = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, projR_herm]
    have e : (1 - projR M) * Mᴴ * (M * (1 - projR M)) = (1 - projR M) * (Mᴴ * M) * (1 - projR M) := by
      simp only [Matrix.mul_assoc]
    rw [e]
    have h1 : (1 - projR M) = cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) := by
      unfold projR
      rw [cfc_sub _ _ _ (fin_contR M _) (fin_contR M _), cfc_const_one ℝ (Mᴴ * M) (saR M)]
    rw [h1]
    calc cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) * (Mᴴ * M) *
          cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M)
        = cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) *
            cfc (fun x : ℝ => x) (Mᴴ * M) *
          cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) := by
          rw [cfc_id' ℝ (Mᴴ * M) (saR M)]
      _ = cfc (fun x : ℝ => (1 - if x = 0 then (0 : ℝ) else 1) * x *
            (1 - if x = 0 then (0 : ℝ) else 1)) (Mᴴ * M) := by
          rw [← cfc_mul _ _ _ (fin_contR M _) (fin_contR M _),
            ← cfc_mul _ _ _ (fin_contR M _) (fin_contR M _)]
      _ = cfc (fun _ : ℝ => (0 : ℝ)) (Mᴴ * M) := by
          refine cfc_congr fun x _ => ?_
          split_ifs with h
          · subst h; simp
          · simp
      _ = 0 := cfc_zero ℝ _
  have h1 := (Matrix.conjTranspose_mul_self_eq_zero).mp h0
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1
  exact h1.symm

lemma polR_abs (M : Matrix k κ ℂ) : polR M * absR M = M := by
  unfold polR
  rw [Matrix.mul_assoc, pinvR_abs, mul_projR]

lemma polR_star_M (M : Matrix k κ ℂ) : (polR M)ᴴ * M = absR M := by
  unfold polR
  rw [Matrix.conjTranspose_mul, pinvR_herm, Matrix.mul_assoc]
  unfold pinvR absR
  calc cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * (Mᴴ * M)
      = cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * cfc (fun x : ℝ => x) (Mᴴ * M) := by
        rw [cfc_id' ℝ (Mᴴ * M) (saR M)]
    _ = cfc (fun x : ℝ => (Real.sqrt x)⁻¹ * x) (Mᴴ * M) := by
        rw [← cfc_mul _ _ _ (fin_contR M _) (fin_contR M _)]
    _ = cfc Real.sqrt (Mᴴ * M) := by
        refine cfc_congr fun x hx => ?_
        have hx0 := spec_nonnegR M x hx
        by_cases h : x = 0
        · subst h; simp
        · have hs : Real.sqrt x ≠ 0 := by
            rw [Real.sqrt_ne_zero']; exact lt_of_le_of_ne hx0 (Ne.symm h)
          have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
          calc (Real.sqrt x)⁻¹ * x = (Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x) := by rw [h2]
            _ = Real.sqrt x := by field_simp

lemma absR_psd (M : Matrix k κ ℂ) : (absR M).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  unfold absR
  exact cfc_nonneg fun x _ => Real.sqrt_nonneg x

/-- `(1 - T T†) M = 0` for the polar partial isometry `T` of `M`. -/
lemma polR_compl (M : Matrix k κ ℂ) : (1 - polR M * (polR M)ᴴ) * M = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, polR_star_M, polR_abs, sub_self]

lemma polR_polR_star_idem (M : Matrix k κ ℂ) :
    polR M * (polR M)ᴴ * (polR M * (polR M)ᴴ) = polR M * (polR M)ᴴ := by
  have e : polR M * (polR M)ᴴ * (polR M * (polR M)ᴴ) =
      polR M * ((polR M)ᴴ * polR M) * (polR M)ᴴ := by simp only [Matrix.mul_assoc]
  rw [e]
  have h1 : (polR M)ᴴ * polR M = projR M := by
    unfold polR
    rw [Matrix.conjTranspose_mul, pinvR_herm]
    have e : pinvR M * Mᴴ * (M * pinvR M) = pinvR M * (Mᴴ * M) * pinvR M := by
      simp only [Matrix.mul_assoc]
    rw [e]
    unfold pinvR projR
    calc cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * (Mᴴ * M) *
          cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M)
        = cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * cfc (fun x : ℝ => x) (Mᴴ * M) *
          cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) := by rw [cfc_id' ℝ (Mᴴ * M) (saR M)]
      _ = cfc (fun x : ℝ => (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹) (Mᴴ * M) := by
          rw [← cfc_mul _ _ _ (fin_contR M _) (fin_contR M _),
            ← cfc_mul _ _ _ (fin_contR M _) (fin_contR M _)]
      _ = cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) := by
          refine cfc_congr fun x hx => ?_
          have hx0 := spec_nonnegR M x hx
          split_ifs with h
          · subst h; simp
          · have hs : Real.sqrt x ≠ 0 := by
              rw [Real.sqrt_ne_zero']; exact lt_of_le_of_ne hx0 (Ne.symm h)
            have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
            calc (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹
                = (Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ := by rw [h2]
              _ = 1 := by field_simp
  rw [h1]
  have h : polR M * projR M = polR M := by
    unfold polR
    rw [Matrix.mul_assoc]
    congr 1
    unfold pinvR projR
    rw [← cfc_mul _ _ _ (fin_contR M _) (fin_contR M _)]
    refine cfc_congr fun x _ => ?_
    split_ifs with h
    · subst h; simp
    · simp
  rw [h]

/-- The PSD square root. -/
noncomputable def psqrt (X : Matrix κ κ ℂ) : Matrix κ κ ℂ := cfc Real.sqrt X

lemma psqrt_psd (X : Matrix κ κ ℂ) : (psqrt X).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  exact cfc_nonneg fun x _ => Real.sqrt_nonneg x

lemma psqrt_mul_self {X : Matrix κ κ ℂ} (hX : X.PosSemidef) : psqrt X * psqrt X = X := by
  have hsa : IsSelfAdjoint X := hX.isHermitian
  unfold psqrt
  rw [← cfc_mul _ _ _ (Matrix.finite_real_spectrum.continuousOn _)
    (Matrix.finite_real_spectrum.continuousOn _)]
  conv_rhs => rw [← cfc_id' ℝ X hsa]
  refine cfc_congr fun x hx => ?_
  have hx0 : 0 ≤ x := by
    rw [hX.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hX.eigenvalues_nonneg i
  exact Real.mul_self_sqrt hx0

end rect

end T14G

namespace T14S

open T14QT T14QU T14QV T14G
open scoped MatrixOrder ComplexOrder Kronecker

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

section spec

variable {n : ℕ} (C : StabilizerCode n) (U : QOp n)

noncomputable def Kop (s : C.Syn) : Matrix (Qb n) (Lq C.k) ℂ := C.proj s * U * C.V
noncomputable def Mop (s : C.Syn) : Matrix (Lq C.k) (Lq C.k) ℂ := (Kop C U s)ᴴ * Kop C U s
noncomputable def Gop (s : C.Syn) : Matrix (Lq C.k) (Lq C.k) ℂ := absR (Kop C U s)
noncomputable def dA : ℝ := (Fintype.card (Lq C.k) : ℝ)
noncomputable def cs (s : C.Syn) : ℝ := (Mop C U s).trace.re / dA C

lemma proj_herm (hC : C.IsValid) (s : C.Syn) : (C.proj s)ᴴ = C.proj s :=
  synProj_herm C hC.1 s.1

lemma proj_idem (hC : C.IsValid) (s : C.Syn) : C.proj s * C.proj s = C.proj s := by
  rw [proj_mul C hC.1, if_pos rfl]

lemma Mop_psd (s : C.Syn) : (Mop C U s).PosSemidef := posSemidef_conjTranspose_mul_self _

lemma Gop_psd (s : C.Syn) : (Gop C U s).PosSemidef := absR_psd _

lemma Gop_herm (s : C.Syn) : (Gop C U s)ᴴ = Gop C U s := absR_herm _

lemma Gop_mul_self (s : C.Syn) : Gop C U s * Gop C U s = Mop C U s := absR_mul_self _

lemma sum_Mop (hC : C.IsValid) (hU : U ∈ Matrix.unitaryGroup (Qb n) ℂ) :
    ∑ s, Mop C U s = 1 := by
  have hU' : Uᴴ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff' (A := U)).mp hU
    simpa [Matrix.star_eq_conjTranspose] using this
  have e : ∀ s, Mop C U s = C.Vᴴ * Uᴴ * C.proj s * U * C.V := by
    intro s
    simp only [Mop, Kop, Matrix.conjTranspose_mul, proj_herm C hC]
    have := proj_idem C hC s
    calc C.Vᴴ * (Uᴴ * C.proj s) * (C.proj s * U * C.V)
        = C.Vᴴ * Uᴴ * (C.proj s * C.proj s) * U * C.V := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [this]
  simp only [e]
  rw [show ∑ s, C.Vᴴ * Uᴴ * C.proj s * U * C.V = C.Vᴴ * Uᴴ * (∑ s, C.proj s) * U * C.V by
    simp only [Matrix.mul_sum, Matrix.sum_mul], sum_proj C, Matrix.mul_one,
    show C.Vᴴ * Uᴴ * U * C.V = C.Vᴴ * (Uᴴ * U) * C.V by simp only [Matrix.mul_assoc], hU',
    Matrix.mul_one, hC.2.1]

lemma dA_pos : 0 < dA C := by
  unfold dA; exact_mod_cast Fintype.card_pos

lemma trace_Mop_real (s : C.Syn) : (((Mop C U s).trace.re : ℝ) : ℂ) = (Mop C U s).trace := by
  have h := (Mop_psd C U s).trace_nonneg
  rw [Complex.nonneg_iff] at h
  apply Complex.ext
  · simp
  · simp [← h.2]

lemma cs_nonneg (s : C.Syn) : 0 ≤ cs C U s := by
  unfold cs
  have h := (Mop_psd C U s).trace_nonneg
  rw [Complex.nonneg_iff] at h
  exact div_nonneg h.1 (dA_pos C).le

lemma trace_Mop_eq (s : C.Syn) : (Mop C U s).trace = ((cs C U s * dA C : ℝ) : ℂ) := by
  rw [cs, div_mul_cancel₀ _ (dA_pos C).ne', trace_Mop_real]

lemma sum_cs (hC : C.IsValid) (hU : U ∈ Matrix.unitaryGroup (Qb n) ℂ) : ∑ s, cs C U s = 1 := by
  unfold cs
  rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, sum_Mop C U hC hU, Matrix.trace_one]
  unfold dA
  simp only [Complex.natCast_re]
  exact div_self (dA_pos C).ne'

lemma channelU_eq (hC : C.IsValid) (X : Matrix (Lq C.k) (Lq C.k) ℂ) :
    C.channelU U X = ∑ s, C.blockOp s (Kop C U s * X * (Kop C U s)ᴴ) := by
  simp only [StabilizerCode.channelU, StabilizerCode.measure, StabilizerCode.encode, Ad,
    Function.comp_apply, Kop]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp only [Matrix.conjTranspose_mul, proj_herm C hC, Matrix.mul_assoc]

lemma complementary_eq (X : Matrix (Lq C.k) (Lq C.k) ℂ) :
    C.complementary U X = Matrix.diagonal fun s => (Mop C U s * X).trace := rfl

/-- `∑_x ∑_y M x y R y i conj(R x j) = (R M R) j i` for Hermitian `R`. -/
lemma aux_sum {κ : Type} [Fintype κ] [DecidableEq κ] (R M : Matrix κ κ ℂ) (hR : R.IsHermitian)
    (i j : κ) : ∑ x, ∑ y, M x y * (R y i * star (R x j)) = (R * M * R) j i := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [hR.apply j x]
  ring

lemma aux_sum2 {κ : Type} [Fintype κ] [DecidableEq κ] (R : Matrix κ κ ℂ) (hR : R.IsHermitian)
    (i j : κ) : ∑ x, R x i * star (R x j) = (R * R) j i := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hR.apply j x]
  ring

/-- The entries of the stabilized leakage map on the purification of `ρ = R²`. -/
lemma stab_leak_apply (R : Matrix (Lq C.k) (Lq C.k) ℂ) (hR : R.IsHermitian)
    (i j : Lq C.k) (s t : C.Syn) :
    stab (C.complementary U ∘ (id - depol (Lq C.k)))
      (fun a b : Lq C.k × Lq C.k => R a.2 a.1 * star (R b.2 b.1)) (i, s) (j, t) =
      if s = t then (R * Mop C U s * R - ((cs C U s : ℝ) : ℂ) • (R * R)) j i else 0 := by
  show (Matrix.diagonal fun s' => (Mop C U s' * ((Matrix.of fun x y => R x i * star (R y j)) -
      (Matrix.of fun x y => R x i * star (R y j)).trace •
        ((Fintype.card (Lq C.k) : ℂ)⁻¹ • (1 : Matrix (Lq C.k) (Lq C.k) ℂ)))).trace) s t = _
  rw [Matrix.diagonal_apply]
  split_ifs with hst
  · subst hst
    have h1 : (Mop C U s * Matrix.of (fun x y => R x i * star (R y j))).trace =
        (R * Mop C U s * R) j i := by
      rw [← aux_sum R (Mop C U s) hR i j]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    have h2 : (Matrix.of (fun x y => R x i * star (R y j))).trace = (R * R) j i := by
      rw [← aux_sum2 R hR i j]
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
    have hd : ((dA C : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (dA_pos C).ne'
    have hcard : ((Fintype.card (Lq C.k) : ℂ))⁻¹ = ((dA C : ℝ) : ℂ)⁻¹ := by
      unfold dA; push_cast; rfl
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.mul_one, trace_Mop_eq, h1, h2, hcard]
    simp only [smul_eq_mul, Complex.ofReal_mul, Matrix.sub_apply, Matrix.smul_apply]
    field_simp
  · rfl

end spec

end T14S

namespace T14S

open T14QT T14QU T14QV T14G
open scoped MatrixOrder ComplexOrder Kronecker

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

section stabaux

variable {R : Type} [Fintype R] [DecidableEq R]
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma stabH_add (f g : Map a b) (Y : Matrix (R × a) (R × a) ℂ) :
    stab (f + g) Y = stab f Y + stab g Y := by
  ext i j; rfl

lemma stabH_smul (z : ℂ) (f : Map a b) (Y : Matrix (R × a) (R × a) ℂ) :
    stab (z • f) Y = z • stab f Y := by
  ext i j; rfl

lemma stabH_sum {β : Type} (s : Finset β) (f : β → Map a b) (Y : Matrix (R × a) (R × a) ℂ) :
    stab (∑ x ∈ s, f x) Y = ∑ x ∈ s, stab (f x) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; rfl
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, stabH_add, ih]


lemma stabH_Ad_rect (K : Matrix b a ℂ) (Y : Matrix (R × a) (R × a) ℂ) :
    stab (Ad K : Map a b) Y =
      Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix R R ℂ) K * Y *
        (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix R R ℂ) K)ᴴ := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  unfold RandomDimReduction.Channel.stabilize
  show (K * (Matrix.of fun x y => Y (i1, x) (j1, y)) * Kᴴ) i2 j2 = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Matrix.of_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.mem_univ, if_true, star_mul', Finset.sum_mul]
  have hR : ∀ (x : R) (x1 : a), (∑ x2 : R, ∑ x3 : a, if i1 = x2 then K i2 x3 * Y (x2, x3) (x, x1) *
      star (if j1 = x then K j2 x1 else 0) else 0) =
      ∑ x3 : a, K i2 x3 * Y (i1, x3) (x, x1) * star (if j1 = x then K j2 x1 else 0) := by
    intro x x1
    rw [Finset.sum_eq_single i1]
    · simp
    · intro b' _ hb
      simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hR]
  have hR2 : (∑ x : R, ∑ x1 : a, ∑ x3 : a, K i2 x3 * Y (i1, x3) (x, x1) *
      star (if j1 = x then K j2 x1 else 0)) =
      ∑ x1 : a, ∑ x3 : a, K i2 x3 * Y (i1, x3) (j1, x1) * star (K j2 x1) := by
    rw [Finset.sum_eq_single j1]
    · simp only [if_true]
    · intro b' _ hb
      have : (j1 = b') = False := by simp [Ne.symm hb]
      simp only [this, if_false, star_zero, mul_zero, Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hR2]


lemma stabH_id' (Y : Matrix (R × a) (R × a) ℂ) : stab (id : Map a a) Y = Y := by
  ext i j; rfl

lemma stabH_sub (f g : Map a b) (Y : Matrix (R × a) (R × a) ℂ) :
    stab (f - g) Y = stab f Y - stab g Y := by
  ext i j; rfl

end stabaux

end T14S

namespace T14S

open T14QT T14QU T14QV T14G
open scoped MatrixOrder ComplexOrder Kronecker

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

section part4c

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

lemma kron_ct_mul (A B : Matrix κ κ ℂ) :
    ((1 : Matrix κ κ ℂ) ⊗ₖ A)ᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ B) = (1 : Matrix κ κ ℂ) ⊗ₖ (Aᴴ * B) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

lemma kron_sum (F : ι → Matrix κ κ ℂ) :
    ∑ k, (1 : Matrix κ κ ℂ) ⊗ₖ F k = (1 : Matrix κ κ ℂ) ⊗ₖ (∑ k, F k) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

lemma kron_sub (A B : Matrix κ κ ℂ) :
    (1 : Matrix κ κ ℂ) ⊗ₖ A - (1 : Matrix κ κ ℂ) ⊗ₖ B = (1 : Matrix κ κ ℂ) ⊗ₖ (A - B) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp [Matrix.kroneckerMap_apply, mul_sub]

lemma kron_psd (c : ℝ) (X : Matrix κ κ ℂ) (hX : ((c : ℂ) • (1 : Matrix κ κ ℂ) - X).PosSemidef) :
    ((c : ℂ) • (1 : Matrix (κ × κ) (κ × κ) ℂ) - (1 : Matrix κ κ ℂ) ⊗ₖ X).PosSemidef := by
  have e : (c : ℂ) • (1 : Matrix (κ × κ) (κ × κ) ℂ) - (1 : Matrix κ κ ℂ) ⊗ₖ X =
      (1 : Matrix κ κ ℂ) ⊗ₖ ((c : ℂ) • 1 - X) := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Prod.mk.injEq, smul_eq_mul]
    by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> simp [h1, h2]
  rw [e]; exact Matrix.PosSemidef.one.kronecker hX

end part4c

end T14S

namespace T14S

open T14QT T14QU T14QV T14G
open scoped MatrixOrder ComplexOrder Kronecker

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

section krausbnd

variable {R : Type} [Fintype R] [DecidableEq R]
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Stabilized trace-norm bound with reference `R`. -/
def BndR (f : Map a b) (K : ℝ) : Prop :=
  ∀ Y : Matrix (R × a) (R × a) ℂ, N (stab f Y) ≤ K * N Y

lemma kronR_ct_mul (A B : Matrix b a ℂ) :
    ((1 : Matrix R R ℂ) ⊗ₖ A)ᴴ * ((1 : Matrix R R ℂ) ⊗ₖ B) = (1 : Matrix R R ℂ) ⊗ₖ (Aᴴ * B) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

lemma kronR_sum {ι : Type} [Fintype ι] (F : ι → Matrix a a ℂ) :
    ∑ k, (1 : Matrix R R ℂ) ⊗ₖ F k = (1 : Matrix R R ℂ) ⊗ₖ (∑ k, F k) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

lemma bndR_kraus {ι : Type} [Fintype ι] [DecidableEq ι] (K : ι → Matrix b a ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) :
    BndR (R := R) (fun X : Matrix a a ℂ => ∑ i, K i * X * (K i)ᴴ) 1 := by
  intro Y
  have h1 : (fun X : Matrix a a ℂ => ∑ i, K i * X * (K i)ᴴ) = ∑ i, (Ad (K i) : Map a b) := by
    funext X; simp [Finset.sum_apply, Ad]
  rw [h1, stabH_sum]
  simp only [stabH_Ad_rect]
  have hpsd : (((1 : ℝ) : ℂ) • (1 : Matrix (R × a) (R × a) ℂ) -
      ∑ i, ((1 : Matrix R R ℂ) ⊗ₖ K i)ᴴ * ((1 : Matrix R R ℂ) ⊗ₖ K i)).PosSemidef := by
    simp only [kronR_ct_mul]
    rw [kronR_sum, hK, Matrix.one_kronecker_one, Complex.ofReal_one, one_smul, sub_self]
    exact Matrix.PosSemidef.zero
  have := tn_sum_pair (fun i => (1 : Matrix R R ℂ) ⊗ₖ K i) (fun i => (1 : Matrix R R ℂ) ⊗ₖ K i)
    Y 1 1 zero_le_one zero_le_one hpsd hpsd
  simpa [Real.sqrt_one] using this

lemma bndR_comp {e : Type} [Fintype e] [DecidableEq e] {f : Map b e} {g : Map a b} {K L : ℝ}
    (hf : BndR (R := R) f K) (hg : BndR (R := R) g L) (hK : 0 ≤ K) :
    BndR (R := R) (f ∘ g) (K * L) := by
  intro Y
  show N (stab f (stab g Y)) ≤ _
  calc N (stab f (stab g Y)) ≤ K * N (stab g Y) := hf _
    _ ≤ K * (L * N Y) := mul_le_mul_of_nonneg_left (hg Y) hK
    _ = K * L * N Y := by ring

lemma bndR_sub {f g : Map a b} {K L : ℝ} (hf : BndR (R := R) f K) (hg : BndR (R := R) g L) :
    BndR (R := R) (f - g) (K + L) := by
  intro Y
  rw [stabH_sub]
  calc N (stab f Y - stab g Y) = N (stab f Y + (-1 : ℂ) • stab g Y) := by
        rw [neg_one_smul, sub_eq_add_neg]
    _ ≤ N (stab f Y) + N ((-1 : ℂ) • stab g Y) := tn_add _ _
    _ = N (stab f Y) + N (stab g Y) := by rw [tn_smul]; simp
    _ ≤ K * N Y + L * N Y := add_le_add (hf Y) (hg Y)
    _ = (K + L) * N Y := by ring

lemma bndR_id : BndR (R := R) (id : Map a a) 1 := by
  intro Y; rw [stabH_id', one_mul]

end krausbnd

section dnormbnd

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma bnd_of_dnorm' {Φ : Map ι ι} (hlin : ∀ (z : ℂ) X, Φ (z • X) = z • Φ X) {K : ℝ} (hK : 0 ≤ K)
    (h : dnorm Φ ≤ ENNReal.ofReal K) : BndR (R := ι) Φ K := by
  have hd : ∀ Z : Matrix (ι × ι) (ι × ι) ℂ, N Z ≤ 1 → N (stab Φ Z) ≤ K := by
    intro Z hZ
    have hZ' : @QAlgorithms.traceNorm (ι × ι) _ (fun a b => Classical.propDecidable (a = b)) Z ≤ 1 := by
      rw [tn_congr_inst]; exact hZ
    have h1 : ENNReal.ofReal (@QAlgorithms.traceNorm (ι × ι) _
        (fun a b => Classical.propDecidable (a = b)) (stab Φ Z)) ≤ dnorm Φ := by
      show _ ≤ RandomDimReduction.Channel.diamond Φ
      unfold RandomDimReduction.Channel.diamond
      refine le_trans ?_ (le_iSup₂ Z ?_)
      · apply le_of_eq
        congr 1
        exact tn_congr_inst _ _ _
      · convert hZ' using 2
    have h2 := (ENNReal.ofReal_le_ofReal_iff hK).mp (h1.trans h)
    rw [tn_congr_inst] at h2
    exact h2
  have hstab : ∀ (z : ℂ) (Z : Matrix (ι × ι) (ι × ι) ℂ), stab Φ (z • Z) = z • stab Φ Z := by
    intro z Z
    ext i j
    have key := hlin z (Matrix.of fun x y => Z (i.1, x) (j.1, y))
    have e1 : (Matrix.of fun x y => (z • Z) (i.1, x) (j.1, y)) =
        z • (Matrix.of fun x y => Z (i.1, x) (j.1, y)) := by
      ext x y; simp
    show Φ (Matrix.of fun x y => (z • Z) (i.1, x) (j.1, y)) i.2 j.2 = (z • stab Φ Z) i j
    rw [e1, key]
    rfl
  intro Y
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / (K + 1) with hδ
  have hδpos : 0 < δ := div_pos hε (by linarith)
  set rr := N Y + δ with hrr
  have hrr0 : 0 < rr := by have := tn_nonneg Y; linarith
  have hZ : N (((1 / rr : ℝ) : ℂ) • Y) ≤ 1 := by
    rw [tn_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [div_mul_eq_mul_div, one_mul, div_le_one hrr0]
    linarith
  have h3 := hd _ hZ
  rw [hstab, tn_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
  have h4 : N (stab Φ Y) ≤ K * rr := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hrr0] at h3
    linarith
  have h5 : K * δ ≤ ε := by
    rw [hδ, mul_div_assoc']
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc N (stab Φ Y) ≤ K * rr := h4
    _ = K * N Y + K * δ := by rw [hrr]; ring
    _ ≤ K * N Y + ε := by linarith

lemma star_ite01 (p : Prop) [Decidable p] : star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

/-- The partial-permutation embedding of the reference. -/
def Jemb {R : Type} (e : R ↪ ι) : Matrix (ι × ι) (R × ι) ℂ :=
  Matrix.of fun xy rz => if xy.1 = e rz.1 ∧ xy.2 = rz.2 then 1 else 0

lemma Jt_mul_apply {R T : Type} [Fintype R] (e : R ↪ ι) (Z : Matrix (ι × ι) T ℂ) (r : R) (u : ι)
    (c : T) : ((Jemb e)ᴴ * Z) (r, u) c = Z (e r, u) c := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (e r)]
  · rw [Finset.sum_eq_single u]
    · simp [Jemb]
    · intro b _ hb; simp [Jemb, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [Jemb, hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_J_apply {R T : Type} [Fintype R] (e : R ↪ ι) (M : Matrix T (ι × ι) ℂ) (c : T) (r : R)
    (u : ι) : (M * Jemb e) c (r, u) = M c (e r, u) := by
  simp [Jemb, Matrix.mul_apply, Fintype.sum_prod_type, ite_and, mul_ite]

lemma J_mul_apply {R T : Type} [Fintype R] (e : R ↪ ι) (M : Matrix (R × ι) T ℂ) (r : R) (x : ι)
    (c : T) : (Jemb e * M) (e r, x) c = M (r, x) c := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single x]
    · simp [Jemb]
    · intro b _ hb; simp [Jemb, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun z _ => ?_
    have : e r ≠ e b := fun h' => hb (e.injective h').symm
    simp [Jemb, this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_Jt_apply {R T : Type} [Fintype R] (e : R ↪ ι) (M : Matrix T (R × ι) ℂ) (c : T) (r : R)
    (y : ι) : (M * (Jemb e)ᴴ) c (e r, y) = M c (r, y) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single y]
    · simp [Jemb]
    · intro b _ hb; simp [Jemb, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun z _ => ?_
    have : e r ≠ e b := fun h' => hb (e.injective h').symm
    simp [Jemb, this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Jemb_isom {R : Type} [Fintype R] [DecidableEq R] (e : R ↪ ι) : (Jemb e)ᴴ * Jemb e = 1 := by
  ext ⟨r, z⟩ ⟨r', z'⟩
  rw [Jt_mul_apply]
  simp [Jemb, Matrix.one_apply, e.injective.eq_iff, and_comm]

/-- A bound with reference `ι` transfers to any smaller reference `R`. -/
lemma bndR_embed {R : Type} [Fintype R] [DecidableEq R] (e : R ↪ ι) {Φ : Map ι ι} {K : ℝ}
    (hK : 0 ≤ K) (h : BndR (R := ι) Φ K) : BndR (R := R) Φ K := by
  intro Y
  set J := Jemb e with hJ
  have hJJ : Jᴴ * J = 1 := Jemb_isom e
  have hP : (1 - J * Jᴴ).PosSemidef := by
    apply one_sub_proj_psd
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    · rw [show J * Jᴴ * (J * Jᴴ) = J * (Jᴴ * J) * Jᴴ by simp only [Matrix.mul_assoc], hJJ,
        Matrix.mul_one]
  set Y' := J * Y * Jᴴ with hY'
  have hcomp : stab Φ Y = Jᴴ * stab Φ Y' * J := by
    ext ⟨r, u⟩ ⟨r', u'⟩
    have hblk : (fun x y => Y' (e r, x) (e r', y)) = (fun x y => Y (r, x) (r', y)) := by
      funext x y
      rw [hY', mul_Jt_apply, J_mul_apply]
    have rhs : (Jᴴ * stab Φ Y' * J) (r, u) (r', u') = stab Φ Y' (e r, u) (e r', u') := by
      rw [mul_J_apply, Jt_mul_apply]
    rw [rhs]
    show Φ (fun x y => Y (r, x) (r', y)) u u' = Φ (fun x y => Y' (e r, x) (e r', y)) u u'
    rw [hblk]
  rw [hcomp]
  have h1 : N (Jᴴ * stab Φ Y' * J) ≤ N (stab Φ Y') := by
    have := tn_mul_mul_le Jᴴ J (stab Φ Y') 1 1 zero_le_one zero_le_one
      (by rw [Matrix.conjTranspose_conjTranspose, Complex.ofReal_one, one_smul]; exact hP)
      (by rw [Complex.ofReal_one, one_smul]; exact hP)
    simpa [Real.sqrt_one] using this
  have h2 : N Y' ≤ N Y := by
    have h0 : (((1 : ℝ) : ℂ) • (1 : Matrix (R × ι) (R × ι) ℂ) - Jᴴ * J).PosSemidef := by
      rw [hJJ, Complex.ofReal_one, one_smul, sub_self]; exact Matrix.PosSemidef.zero
    have := tn_mul_mul_le J Jᴴ Y 1 1 zero_le_one zero_le_one h0
      (by rw [Matrix.conjTranspose_conjTranspose]; exact h0)
    simpa [Real.sqrt_one, hY'] using this
  calc N (Jᴴ * stab Φ Y' * J) ≤ N (stab Φ Y') := h1
    _ ≤ K * N Y' := h Y'
    _ ≤ K * N Y := mul_le_mul_of_nonneg_left h2 hK

end dnormbnd

end T14S

namespace T14QT
open scoped MatrixOrder ComplexOrder
section gate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma eig_abs_le {h : Matrix ι ι ℂ} (hh : h.IsHermitian) (hn : opNorm h ≤ 1) (k : ι) :
    |hh.eigenvalues k| ≤ 1 := by
  have hv := hh.mulVec_eigenvectorBasis k
  have hnorm : ‖hh.eigenvectorBasis k‖ = 1 := hh.eigenvectorBasis.orthonormal.1 k
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) h (hh.eigenvectorBasis k) =
      ((hh.eigenvalues k : ℝ) : ℂ) • hh.eigenvectorBasis k := by
    show WithLp.toLp 2 (h *ᵥ (hh.eigenvectorBasis k).ofLp) = _
    rw [hv]
    rfl
  have h2 := (Matrix.toEuclideanCLM (𝕜 := ℂ) h).le_opNorm (hh.eigenvectorBasis k)
  rw [h1, norm_smul, hnorm, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at h2
  exact h2.trans hn

/-- Conjugation of diagonal matrices by a unitary. -/
noncomputable def cd (V : Matrix ι ι ℂ) (a : ι → ℂ) : Matrix ι ι ℂ := V * Matrix.diagonal a * Vᴴ

lemma cd_mul {V : Matrix ι ι ℂ} (hVV : Vᴴ * V = 1) (a b : ι → ℂ) :
    cd V a * cd V b = cd V (fun k => a k * b k) := by
  unfold cd
  rw [show V * Matrix.diagonal a * Vᴴ * (V * Matrix.diagonal b * Vᴴ) =
    V * Matrix.diagonal a * (Vᴴ * V) * Matrix.diagonal b * Vᴴ by simp only [Matrix.mul_assoc],
    hVV, Matrix.mul_one, Matrix.mul_assoc V, Matrix.diagonal_mul_diagonal]

lemma cd_conjTranspose (V : Matrix ι ι ℂ) (a : ι → ℂ) :
    (cd V a)ᴴ = cd V (fun k => star (a k)) := by
  unfold cd
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  rfl

lemma cd_const {V : Matrix ι ι ℂ} (hVV' : V * Vᴴ = 1) (c : ℂ) :
    cd V (fun _ => c) = c • (1 : Matrix ι ι ℂ) := by
  unfold cd
  rw [show Matrix.diagonal (fun _ : ι => c) = c • (1 : Matrix ι ι ℂ) by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVV']

lemma cd_sub (V : Matrix ι ι ℂ) (a b : ι → ℂ) :
    cd V a - cd V b = cd V (fun k => a k - b k) := by
  unfold cd
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]

/-- `e^{−iηh} = V diag(e^{−iηλ_k}) V†`. -/
lemma exp_eq_cd {h : Matrix ι ι ℂ} (hh : h.IsHermitian) (η : ℝ) :
    NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h) =
      cd (hh.eigenvectorUnitary : Matrix ι ι ℂ)
        (fun k => Complex.exp ((-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ))) := by
  set V : Matrix ι ι ℂ := (hh.eigenvectorUnitary : Matrix ι ι ℂ) with hV
  have hVV : Vᴴ * V = 1 := by
    have := (hh.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  have hVV' : V * Vᴴ = 1 := by
    have := (hh.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  have hspec : h = V * Matrix.diagonal (fun k => (hh.eigenvalues k : ℂ)) * Vᴴ := by
    have := hh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  let Vu : (Matrix ι ι ℂ)ˣ := ⟨V, Vᴴ, hVV', hVV⟩
  have e1 : (-(Complex.I * (η : ℂ))) • h =
      (Vu : Matrix ι ι ℂ) * Matrix.diagonal (fun k => (-(Complex.I * (η : ℂ))) *
        (hh.eigenvalues k : ℂ)) * ((Vu⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) := by
    show _ = V * _ * Vᴴ
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  have hfun : NormedSpace.exp (fun k => (-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ)) =
      fun k => Complex.exp ((-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ)) := by
    funext k
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rw [e1, Matrix.exp_units_conj, Matrix.exp_diagonal, hfun]
  rfl

lemma norm_exp_sub_cos_sq (η lam : ℝ) (hlam : |lam| ≤ 1) (hη : |η| ≤ Real.pi / 2) :
    ‖Complex.exp ((-(Complex.I * (η : ℂ))) * (lam : ℂ)) - (Real.cos |η| : ℂ)‖ ^ 2 ≤
      Real.sin |η| ^ 2 := by
  have e : (-(Complex.I * (η : ℂ))) * (lam : ℂ) = ((-(η * lam) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
  ring_nf
  have hc : Real.cos |η| ≤ Real.cos (η * lam) := by
    rw [← Real.cos_abs (η * lam)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    · linarith [Real.pi_pos, abs_nonneg η]
    · rw [abs_mul]
      calc |η| * |lam| ≤ |η| * 1 := mul_le_mul_of_nonneg_left hlam (abs_nonneg _)
        _ = |η| := mul_one _
  have hc0 : 0 ≤ Real.cos |η| :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos, abs_nonneg η]) hη
  have h1 := Real.sin_sq_add_cos_sq (η * lam)
  have h2 := Real.sin_sq_add_cos_sq |η|
  simp only [Real.cos_neg, Real.sin_neg]
  nlinarith [mul_le_mul_of_nonneg_left hc hc0]

end gate
end T14QT

namespace T14S

open T14QT T14QU T14QV T14G
open scoped MatrixOrder ComplexOrder Kronecker

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

lemma exp_herm_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (h : Matrix ι ι ℂ)
    (hh : h.IsHermitian) (η : ℝ) :
    (NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h))ᴴ *
        NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h) = 1 ∧
      NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h) *
        (NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h))ᴴ = 1 := by
  set V : Matrix ι ι ℂ := (hh.eigenvectorUnitary : Matrix ι ι ℂ) with hV
  have hVV : Vᴴ * V = 1 := by
    have := (hh.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  have hVV' : V * Vᴴ = 1 := by
    have := (hh.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  set e : ι → ℂ := fun k => Complex.exp ((-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ))
    with he
  have hucd : NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h) = cd V e := exp_eq_cd hh η
  have hnorm_e : ∀ k, ‖e k‖ = 1 := by
    intro k
    have : (-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ) =
        ((-(η * hh.eigenvalues k) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [he, this, Complex.norm_exp_ofReal_mul_I]
  have hse : ∀ k, star (e k) * e k = 1 := by
    intro k
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm_e k]
    norm_num
  have hes : ∀ k, e k * star (e k) = 1 := fun k => by rw [mul_comm]; exact hse k
  constructor
  · rw [hucd, cd_conjTranspose, cd_mul hVV]
    simp only [hse]
    rw [cd_const hVV', one_smul]
  · rw [hucd, cd_conjTranspose, cd_mul hVV]
    simp only [hes]
    rw [cd_const hVV', one_smul]

section circU

variable {n D r : ℕ} (c : Circuit n D r)

lemma gate_unitary' (η : ℝ) (α : Loc c.size) :
    (c.gate η α)ᴴ * c.gate η α = 1 ∧ c.gate η α * (c.gate η α)ᴴ = 1 :=
  exp_herm_unitary (c.gen α) (c.gen_hermitian α) η

lemma unitary_mem (η : ℝ) : c.unitary η ∈ Matrix.unitaryGroup (Qb n) ℂ := by
  unfold Circuit.unitary layeredProd
  apply Submonoid.list_prod_mem
  intro x hx
  rw [List.mem_reverse, List.mem_map] at hx
  obtain ⟨α, _, rfl⟩ := hx
  rw [Matrix.mem_unitaryGroup_iff]; exact (gate_unitary' c η α).2

end circU

end T14S

namespace T14S

open T14QT T14QU T14QV T14G
open scoped MatrixOrder ComplexOrder Kronecker

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

section krausforms

variable {a : Type} [Fintype a] [DecidableEq a]

noncomputable def Kdep (p : a × a) : Matrix a a ℂ :=
  ((Real.sqrt (Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) • Matrix.single p.1 p.2 (1 : ℂ)

lemma sqrt_inv_card_sq : ((Real.sqrt (Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) *
    ((Real.sqrt (Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) = ((Fintype.card a : ℂ))⁻¹ := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))]
  push_cast; rfl

lemma sum_single_diag : ∑ x : a, (Matrix.single x x (1 : ℂ) : Matrix a a ℂ) = 1 := by
  rw [← Matrix.diagonal_one]
  ext u v
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv; simp
  · rw [if_neg huv]
    exact Finset.sum_eq_zero fun x _ => if_neg (by rintro ⟨rfl, rfl⟩; exact huv rfl)

lemma sum_single_trace (X : Matrix a a ℂ) :
    ∑ p : a × a, Matrix.single p.1 p.1 (X p.2 p.2) = X.trace • (1 : Matrix a a ℂ) := by
  rw [Fintype.sum_prod_type]
  ext x y
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag]
  by_cases hxy : x = y
  · subst hxy
    simp only [and_self, if_true, mul_one]
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hxy, if_false, mul_zero]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      if_neg (by rintro ⟨rfl, rfl⟩; exact hxy rfl)

lemma Kdep_sum [Nonempty a] : ∑ p : a × a, (Kdep p)ᴴ * Kdep p = 1 := by
  simp only [Kdep, Matrix.conjTranspose_smul, Matrix.conjTranspose_single, star_one,
    Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    sqrt_inv_card_sq, Matrix.single_mul_single_same, mul_one]
  rw [← Finset.smul_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, sum_single_diag]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),
    one_smul]

lemma depol_kraus : (depol a : Map a a) = fun X => ∑ p : a × a, Kdep p * X * (Kdep p)ᴴ := by
  funext X
  have e : ∀ p : a × a, Kdep p * X * (Kdep p)ᴴ =
      ((Fintype.card a : ℂ))⁻¹ • Matrix.single p.1 p.1 (X p.2 p.2) := by
    intro p
    simp only [Kdep, Matrix.conjTranspose_smul, Matrix.conjTranspose_single, star_one,
      Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      sqrt_inv_card_sq, Matrix.single_mul_mul_single, one_mul, mul_one]
  simp only [e]
  rw [← Finset.smul_sum, sum_single_trace]
  unfold depol tau
  rw [smul_smul, smul_smul, mul_comm]

end krausforms

section synkraus

variable {n : ℕ} (C : StabilizerCode n)

noncomputable def Ksyn (p : C.Syn × Qb n) : Matrix C.Syn (Qb n) ℂ :=
  Matrix.single p.1 p.2 (1 : ℂ) * C.proj p.1

lemma Ksyn_sum (hC : C.IsValid) : ∑ p : C.Syn × Qb n, (Ksyn C p)ᴴ * Ksyn C p = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Ksyn, Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one,
    proj_herm C hC]
  have e : ∀ s : C.Syn, ∑ x : Qb n, C.proj s * Matrix.single x s (1 : ℂ) *
      (Matrix.single s x (1 : ℂ) * C.proj s) = C.proj s := by
    intro s
    have h1 : ∀ x : Qb n, C.proj s * Matrix.single x s (1 : ℂ) * (Matrix.single s x (1 : ℂ) *
        C.proj s) = C.proj s * (Matrix.single x s (1 : ℂ) * Matrix.single s x (1 : ℂ)) *
          C.proj s := fun x => by simp only [Matrix.mul_assoc]
    simp only [h1, Matrix.single_mul_single_same, mul_one]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have h2 : ∑ x : Qb n, (Matrix.single x x (1 : ℂ) : QOp n) = 1 := by
      rw [← Matrix.diagonal_one]
      ext u v
      simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.diagonal_apply]
      by_cases huv : u = v
      · subst huv; simp
      · simp [huv]
    rw [h2, Matrix.mul_one, proj_idem C hC]
  simp only [e]
  exact sum_proj C

lemma synChannel_kraus (hC : C.IsValid) :
    (C.synChannel : Map (Qb n) C.Syn) = fun Y => ∑ p : C.Syn × Qb n, Ksyn C p * Y * (Ksyn C p)ᴴ := by
  funext Y
  rw [Fintype.sum_prod_type]
  simp only [Ksyn, Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one,
    proj_herm C hC]
  have e : ∀ (s : C.Syn) (x : Qb n), Matrix.single s x (1 : ℂ) * C.proj s * Y *
      (C.proj s * Matrix.single x s (1 : ℂ)) =
      Matrix.single s s ((C.proj s * Y * C.proj s) x x) := by
    intro s x
    rw [show Matrix.single s x (1 : ℂ) * C.proj s * Y * (C.proj s * Matrix.single x s (1 : ℂ)) =
      Matrix.single s x (1 : ℂ) * (C.proj s * Y * C.proj s) * Matrix.single x s (1 : ℂ) by
        simp only [Matrix.mul_assoc], Matrix.single_mul_mul_single, one_mul, mul_one]
  simp only [e]
  unfold StabilizerCode.synChannel
  ext t t'
  simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.single_apply]
  by_cases htt : t = t'
  · subst htt
    simp only [and_self, if_true]
    rw [Finset.sum_eq_single t]
    · simp only [if_true]
      rw [show (C.proj t * Y).trace = (C.proj t * Y * C.proj t).trace by
        rw [Matrix.trace_mul_comm (C.proj t * Y), ← Matrix.mul_assoc, proj_idem C hC]]
      simp only [Matrix.trace, Matrix.diag]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [htt, if_false]
    symm
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun x _ => ?_
    rw [if_neg]
    rintro ⟨rfl, rfl⟩; exact htt rfl

lemma trace_aux {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (P u : Matrix p p ℂ) (V : Matrix p q ℂ) (X : Matrix q q ℂ) (hP : P * P = P) :
    (Vᴴ * uᴴ * P * (P * u * V) * X).trace = (P * (u * (V * X * Vᴴ) * uᴴ)).trace := by
  calc (Vᴴ * uᴴ * P * (P * u * V) * X).trace = (Vᴴ * uᴴ * (P * P) * u * V * X).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((Vᴴ * uᴴ) * (P * u * V * X)).trace := by rw [hP]; simp only [Matrix.mul_assoc]
    _ = ((P * u * V * X) * (Vᴴ * uᴴ)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

lemma complementary_eq_syn (hC : C.IsValid) (u : QOp n) :
    C.complementary u = C.synChannel ∘ Ad u ∘ C.encode := by
  funext X
  have h1 : C.complementary u X =
      Matrix.diagonal (fun s => ((C.proj s * u * C.V)ᴴ * (C.proj s * u * C.V) * X).trace) := rfl
  have h2 : (C.synChannel ∘ Ad u ∘ C.encode) X =
      Matrix.diagonal (fun s => (C.proj s * (u * (C.V * X * C.Vᴴ) * uᴴ)).trace) := rfl
  rw [h1, h2]
  refine congrArg Matrix.diagonal (funext fun s => ?_)
  have h3 : (C.proj s * u * C.V)ᴴ = C.Vᴴ * uᴴ * C.proj s := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, proj_herm C hC, Matrix.mul_assoc]
  rw [h3]
  exact trace_aux _ _ _ _ (proj_idem C hC s)

lemma card_le (hC : C.IsValid) : Fintype.card (Lq C.k) ≤ Fintype.card (Qb n) := by
  have h1 : (1 : Matrix (Lq C.k) (Lq C.k) ℂ).rank = Fintype.card (Lq C.k) := Matrix.rank_one
  have h2 : (C.Vᴴ * C.V).rank ≤ C.V.rank := Matrix.rank_mul_le_right _ _
  have h3 : C.V.rank ≤ Fintype.card (Qb n) := Matrix.rank_le_card_height _
  rw [hC.2.1] at h2
  omega

end synkraus

end T14S

namespace T14S

open T14QT T14QU T14QV T14G
open scoped MatrixOrder ComplexOrder Kronecker

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

section lin

variable {n D r : ℕ} (c : Circuit n D r)

def IsLinMap {p : Type} [Fintype p] (Φ : Map p p) : Prop :=
  ∀ (z : ℂ) (X Y : Matrix p p ℂ), Φ (z • X + Y) = z • Φ X + Φ Y

lemma F_lin (η : ℝ) (α : Loc c.size) : IsLinMap (c.F η α) := by
  intro z X Y
  show c.gate η α * (z • X + Y) * (c.gate η α)ᴴ - (z • X + Y) =
    z • (c.gate η α * X * (c.gate η α)ᴴ - X) + (c.gate η α * Y * (c.gate η α)ᴴ - Y)
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  abel

lemma foldl_lin (η : ℝ) : ∀ (L : List (Loc c.size)) (acc : Map (Qb n) (Qb n)), IsLinMap acc →
    IsLinMap (L.foldl (fun acc α => c.F η α ∘ acc) acc)
  | [], acc, h => h
  | α :: L, acc, h => by
    rw [List.foldl_cons]
    apply foldl_lin η L
    intro z X Y
    simp only [Function.comp_apply]
    rw [h z X Y, F_lin c η α]

lemma FB_lin (η : ℝ) (B : Finset (Loc c.size)) : IsLinMap (c.FB η B) := by
  unfold Circuit.FB Circuit.ordComp
  exact foldl_lin c η _ id (fun z X Y => rfl)

lemma Tsmall_lin (Γ : SimpleGraph (Fin n)) (η : ℝ) (m : ℕ) : IsLinMap (c.Tsmall Γ η m) := by
  intro z X Y
  unfold Circuit.Tsmall
  simp only [Finset.sum_apply, FB_lin c η _ z X Y, Finset.sum_add_distrib, Finset.smul_sum]

lemma Phi_hom (Γ : SimpleGraph (Fin n)) (η : ℝ) (m : ℕ) :
    ∀ (z : ℂ) (X : QOp n), (Ad (c.unitary η) - c.Tsmall Γ η m) (z • X) =
      z • (Ad (c.unitary η) - c.Tsmall Γ η m) X := by
  intro z X
  have h0 : c.Tsmall Γ η m 0 = 0 := by
    have := Tsmall_lin c Γ η m 1 0 0
    rw [one_smul, add_zero, one_smul] at this
    simpa using this.symm
  have hT : c.Tsmall Γ η m (z • X) = z • c.Tsmall Γ η m X := by
    have := Tsmall_lin c Γ η m z X 0
    rwa [add_zero, h0, add_zero] at this
  simp only [Pi.sub_apply, Ad, hT, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

end lin

section leak

variable {n D r : ℕ} (C : StabilizerCode n) (c : Circuit n D r)

lemma dnorm_le_of_bndR {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (f : Map a b) (K : ℝ) (hK : 0 ≤ K) (h : BndR (R := a) f K) : dnorm f ≤ ENNReal.ofReal K := by
  unfold dnorm RandomDimReduction.Channel.diamond
  refine iSup₂_le fun Y hY => ENNReal.ofReal_le_ofReal ?_
  have hY' : N Y ≤ 1 := (tn_congr_inst _ _ Y).trans_le hY
  refine (tn_congr_inst _ _ _).trans_le ((h Y).trans ?_)
  calc K * N Y ≤ K * 1 := mul_le_mul_of_nonneg_left hY' hK
    _ = K := mul_one K

lemma synChannel_sub (A B : QOp n) : C.synChannel (A - B) = C.synChannel A - C.synChannel B := by
  unfold StabilizerCode.synChannel
  rw [Matrix.diagonal_sub]
  refine congrArg Matrix.diagonal (funext fun s => ?_)
  rw [Matrix.mul_sub, Matrix.trace_sub]

lemma bnd_dep : BndR (R := Lq C.k) (id - depol (Lq C.k)) 2 := by
  have hdep : BndR (R := Lq C.k) (depol (Lq C.k)) 1 := by
    rw [depol_kraus]; exact bndR_kraus Kdep Kdep_sum
  have := bndR_sub (bndR_id (R := Lq C.k) (a := Lq C.k)) hdep
  norm_num at this
  exact this

lemma bnd_enc (hC : C.IsValid) : BndR (R := Lq C.k) C.encode 1 := by
  have e : C.encode = fun X => ∑ _i : Unit, C.V * X * C.Vᴴ := by
    funext X; simp [StabilizerCode.encode, Ad]
  rw [e]
  exact bndR_kraus (fun _ : Unit => C.V) (by simp [hC.2.1])

lemma bnd_Ad (u : QOp n) (hu : uᴴ * u = 1) : BndR (R := Lq C.k) (Ad u : Map (Qb n) (Qb n)) 1 := by
  have e : (Ad u : Map (Qb n) (Qb n)) = fun X => ∑ _i : Unit, u * X * uᴴ := by
    funext X; simp [Ad]
  rw [e]
  exact bndR_kraus (fun _ : Unit => u) (by simp [hu])

lemma bnd_syn (hC : C.IsValid) : BndR (R := Lq C.k) C.synChannel 1 := by
  rw [synChannel_kraus C hC]; exact bndR_kraus _ (Ksyn_sum C hC)

theorem leak_le_two (hC : C.IsValid) (η : ℝ) :
    dnorm (C.complementary (c.unitary η) ∘ (id - depol (Lq C.k))) ≤ ENNReal.ofReal 2 := by
  have hu : (c.unitary η)ᴴ * c.unitary η = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp (unitary_mem c η)
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [complementary_eq_syn C hC]
  apply dnorm_le_of_bndR _ 2 (by norm_num)
  have := bndR_comp (bnd_syn C hC) (bndR_comp (bnd_Ad C _ hu) (bndR_comp (bnd_enc C hC)
    (bnd_dep C) zero_le_one) zero_le_one) zero_le_one
  norm_num at this
  exact this

theorem leak_le (hC : C.IsValid) (η : ℝ) (m : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hΦ : dnorm (Ad (c.unitary η) - c.Tsmall C.checkGraph η m) ≤ ENNReal.ofReal K)
    (hsmall : C.synChannel ∘ c.Tsmall C.checkGraph η m ∘ C.encode ∘ (id - depol (Lq C.k)) = 0) :
    dnorm (C.complementary (c.unitary η) ∘ (id - depol (Lq C.k))) ≤ ENNReal.ofReal (2 * K) := by
  have hcomp : C.complementary (c.unitary η) ∘ (id - depol (Lq C.k)) =
      C.synChannel ∘ (Ad (c.unitary η) - c.Tsmall C.checkGraph η m) ∘ C.encode ∘
        (id - depol (Lq C.k)) := by
    funext X
    have h1 := congrFun hsmall X
    simp only [Function.comp_apply, Pi.zero_apply, Pi.sub_apply] at h1
    rw [complementary_eq_syn C hC]
    simp only [Function.comp_apply, Pi.sub_apply]
    rw [synChannel_sub, h1, sub_zero]
  rw [hcomp]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (card_le C hC)
  have hΦ' : BndR (R := Lq C.k) (Ad (c.unitary η) - c.Tsmall C.checkGraph η m) K :=
    bndR_embed e hK (bnd_of_dnorm' (Phi_hom c C.checkGraph η m) hK hΦ)
  apply dnorm_le_of_bndR _ (2 * K) (by positivity)
  have := bndR_comp (bnd_syn C hC) (bndR_comp hΦ' (bndR_comp (bnd_enc C hC)
    (bnd_dep C) zero_le_one) hK) zero_le_one
  convert this using 1
  ring

end leak

end T14S

namespace T14S

open T14QT T14QU T14QV T14G
open scoped MatrixOrder ComplexOrder Kronecker

section counting

variable {n D r : ℕ} (C : StabilizerCode n) (c : Circuit n D r)

lemma chi_pos (w ℓ D r : ℕ) : 0 < chi w ℓ D r := lt_of_lt_of_le one_pos (le_max_left _ _)

lemma chi_ge_one (w ℓ D r : ℕ) : 1 ≤ chi w ℓ D r := le_max_left _ _

theorem xi_bound (w ℓ : ℕ) (hLDPC : C.IsLDPC w ℓ) (hD : 1 ≤ D) (hr : 1 ≤ r) (m : ℕ) (hm : 1 ≤ m)
    (a : ℝ) (ha : 0 ≤ a) (hq : chi w ℓ D r * a < 1) :
    c.Xi C.checkGraph m a ≤
      (D * n : ℝ) / chi w ℓ D r * ((chi w ℓ D r * a) ^ m / (1 - chi w ℓ D r * a)) := by
  classical
  set H := c.interactionGraph C.checkGraph with hH
  set L := Fintype.card (Loc c.size) with hL
  set χ := chi w ℓ D r with hχ
  have hχpos : 0 < χ := chi_pos w ℓ D r
  set q := χ * a with hqdef
  have hq0 : 0 ≤ q := mul_nonneg hχpos.le ha
  obtain ⟨h7a, h7b, -, -⟩ := lemma_7 C hLDPC c
  set Δ := D * (ℓ * (w - 1) + 1) * r - 1 with hΔ
  have hpos : 1 ≤ D * (ℓ * (w - 1) + 1) * r :=
    Nat.mul_pos (Nat.mul_pos hD (Nat.succ_pos _)) hr
  have hχeq : max 1 (Real.exp 1 * (Δ : ℝ)) = χ := by
    rw [hχ, chi, hΔ, Nat.cast_sub hpos, Nat.cast_one]
  have hNj : ∀ j, 1 ≤ j → ((((Finset.univ : Finset (Finset (Loc c.size))).filter
      fun K => K.card = j ∧ IsConnectedSet H K).card : ℕ) : ℝ) ≤ (L : ℝ) * χ ^ (j - 1) := by
    intro j hj
    have := lemma_13 H Δ (fun v => by convert h7b v) j hj
    rw [hχeq] at this
    convert this using 3
  -- regroup the sum by cardinality
  set S := (Finset.univ : Finset (Finset (Loc c.size))).filter
    (fun K => IsConnectedSet H K ∧ m ≤ K.card) with hS
  have hXi : c.Xi C.checkGraph m a = ∑ K ∈ S, a ^ K.card := by
    unfold Circuit.Xi
    rw [hS]
  have hmaps : ∀ K ∈ S, K.card ∈ Finset.Ico m (L + 1) := by
    intro K hK
    rw [hS, Finset.mem_filter] at hK
    rw [Finset.mem_Ico]
    exact ⟨hK.2.2, Nat.lt_succ_of_le (Finset.card_le_univ K)⟩
  rw [hXi, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hinner : ∀ j ∈ Finset.Ico m (L + 1), ∑ K ∈ S with K.card = j, a ^ K.card ≤
      (L : ℝ) / χ * q ^ j := by
    intro j hj
    have hj1 : 1 ≤ j := le_trans hm (Finset.mem_Ico.mp hj).1
    have e1 : ∑ K ∈ S with K.card = j, a ^ K.card = ∑ K ∈ S with K.card = j, a ^ j :=
      Finset.sum_congr rfl fun K hK => by rw [(Finset.mem_filter.mp hK).2]
    rw [e1, Finset.sum_const, nsmul_eq_mul]
    have hsub : (S.filter fun K => K.card = j) ⊆ (Finset.univ : Finset (Finset (Loc c.size))).filter
        fun K => K.card = j ∧ IsConnectedSet H K := by
      intro K hK
      rw [Finset.mem_filter] at hK ⊢
      rw [hS, Finset.mem_filter] at hK
      exact ⟨Finset.mem_univ _, hK.2, hK.1.2.1⟩
    have hcard : (((S.filter fun K => K.card = j).card : ℕ) : ℝ) ≤ (L : ℝ) * χ ^ (j - 1) :=
      le_trans (by exact_mod_cast Finset.card_le_card hsub) (hNj j hj1)
    have hpow : χ ^ (j - 1) * a ^ j = q ^ j / χ := by
      rw [hqdef, mul_pow, eq_div_iff hχpos.ne']
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
    calc (((S.filter fun K => K.card = j).card : ℕ) : ℝ) * a ^ j
        ≤ (L : ℝ) * χ ^ (j - 1) * a ^ j := mul_le_mul_of_nonneg_right hcard (pow_nonneg ha _)
      _ = (L : ℝ) / χ * q ^ j := by rw [mul_assoc, hpow]; ring
  calc ∑ j ∈ Finset.Ico m (L + 1), ∑ K ∈ S with K.card = j, a ^ K.card
      ≤ ∑ j ∈ Finset.Ico m (L + 1), (L : ℝ) / χ * q ^ j := Finset.sum_le_sum hinner
    _ = (L : ℝ) / χ * ∑ j ∈ Finset.Ico m (L + 1), q ^ j := by rw [Finset.mul_sum]
    _ ≤ (L : ℝ) / χ * (q ^ m / (1 - q)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hq0 hq) (by positivity)
    _ ≤ (D * n : ℝ) / χ * (q ^ m / (1 - q)) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg (pow_nonneg hq0 _) (by linarith))
        apply div_le_div_of_nonneg_right _ hχpos.le
        exact_mod_cast h7a

end counting

end T14S

namespace T14S

open T14QT T14QU T14QV T14G
open scoped MatrixOrder ComplexOrder Kronecker

section parta

lemma ennreal_le_of_sq_le (x : ℝ≥0∞) (y : ℝ) (hy : 0 ≤ y) (h : x ^ 2 ≤ ENNReal.ofReal (y ^ 2)) :
    x ≤ ENNReal.ofReal y := by
  by_contra hlt
  rw [not_le] at hlt
  have := ENNReal.pow_lt_pow_left two_ne_zero hlt
  rw [← ENNReal.ofReal_pow hy] at this
  exact absurd h (not_le.mpr this)

/-- `2 √B₀ ≤ 2 √(D/(χ(1-q))) √n q^{d/(2r)}` with `B₀ = (Dn/χ) q^m/(1-q)` and `m ≥ d/r`. -/
lemma real_bound (Dr χ q nr dr rr : ℝ) (m : ℕ) (hD : 0 ≤ Dr) (hχ : 0 < χ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hn : 0 ≤ nr) (hr : 0 < rr) (hm : dr / rr ≤ m) (hm1 : 1 ≤ m) (hd : 0 < dr) :
    2 * Real.sqrt (Dr * nr / χ * (q ^ m / (1 - q))) ≤
      2 * Real.sqrt (Dr / (χ * (1 - q))) * Real.sqrt nr * q ^ (dr / (2 * rr)) := by
  have h1q : 0 < 1 - q := by linarith
  have hP : 0 ≤ Dr / (χ * (1 - q)) := div_nonneg hD (mul_nonneg hχ.le h1q.le)
  have hB : Dr * nr / χ * (q ^ m / (1 - q)) = Dr / (χ * (1 - q)) * nr * q ^ m := by
    field_simp
  rw [hB, Real.sqrt_mul (mul_nonneg hP hn), Real.sqrt_mul hP]
  have hsq : Real.sqrt (q ^ m) = q ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0]
    congr 1; ring
  rw [hsq, mul_assoc 2, mul_assoc 2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hexp : dr / (2 * rr) ≤ (m : ℝ) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := (div_le_iff₀ hr).mp hm
    nlinarith
  rcases hq0.lt_or_eq with hq | hq
  · exact Real.rpow_le_rpow_of_exponent_ge hq hq1.le hexp
  · rw [← hq, Real.zero_rpow (by positivity)]
    exact Real.rpow_nonneg (le_refl 0) _

theorem part_a (w ℓ D r : ℕ) (hD : 1 ≤ D) (hr : 1 ≤ r) {n : ℕ} (C : StabilizerCode n)
    (hC : C.IsValid) (hLDPC : C.IsLDPC w ℓ) (d : ℕ) (hd1 : 1 ≤ d) (hd : C.DistanceAtLeast d)
    (η : ℝ) (hη : |η| ≤ Real.pi / 2) (hq : 2 * chi w ℓ D r * Real.sin |η| < 1)
    (U : Circuit n D r) :
    optErrCoherent C U η ≤
      ENNReal.ofReal (2 * Real.sqrt (D / (chi w ℓ D r * (1 - 2 * chi w ℓ D r * Real.sin |η|)))
        * Real.sqrt n * (2 * chi w ℓ D r * Real.sin |η|) ^ ((d : ℝ) / (2 * r))) := by
  set χ := chi w ℓ D r with hχ
  have hχpos : 0 < χ := chi_pos w ℓ D r
  set a := 2 * Real.sin |η| with ha
  have hsin : 0 ≤ Real.sin |η| := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg η)
    (by linarith [Real.pi_pos])
  have ha0 : 0 ≤ a := by positivity
  set q := 2 * χ * Real.sin |η| with hqdef
  have hqa : χ * a = q := by rw [ha, hqdef]; ring
  have hq0 : 0 ≤ q := by positivity
  set m := ⌈(d : ℝ) / r⌉₊ with hmdef
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    rw [hmdef]; exact (Nat.ceil_pos.mpr (div_pos hdpos hrpos)).ne')
  have hmle : (d : ℝ) / r ≤ m := Nat.le_ceil _
  set Ξ := U.Xi C.checkGraph m a with hΞ
  have hΞ0 : 0 ≤ Ξ := Finset.sum_nonneg fun K _ => pow_nonneg ha0 _
  set B0 := (D * n : ℝ) / χ * (q ^ m / (1 - q)) with hB0
  have hΞB : Ξ ≤ B0 := by
    have := xi_bound C U w ℓ hLDPC hD hr m hm1 a ha0 (by rw [hqa]; exact hq)
    rwa [hqa] at this
  set Bd := 2 * Real.sqrt (D / (χ * (1 - q))) * Real.sqrt n * q ^ ((d : ℝ) / (2 * r)) with hBd
  have hkey : 2 * Real.sqrt B0 ≤ Bd :=
    real_bound D χ q n d r m (by positivity) hχpos hq0 hq (by positivity) hrpos hmle hm1 hdpos
  have hBd0 : 0 ≤ Bd := le_trans (by positivity) hkey
  have hu : C.optErr (C.channelU (U.unitary η)) ^ 2 ≤
      dnorm (C.complementary (U.unitary η) ∘ (id - depol (Lq C.k))) :=
    lemma_6 C hC (U.unitary η) (unitary_mem U η)
  show C.optErr (C.channelU (U.unitary η)) ≤ ENNReal.ofReal Bd
  by_cases hsmall : B0 < 1 / 2
  · have hΞ1 : Ξ < 1 := by linarith
    have hF : ∀ α, dnorm (U.F η α) ≤ ENNReal.ofReal a := fun α =>
      lemma_10 (U.gen α) (U.gen_hermitian α) (U.gen_norm α) η hη
    have h3 := theorem_3 C.checkGraph U η m hm1 a ha0 hF hΞ1
    have h9 := (lemma_9 C hC hd hr U η).2
    have hleak := leak_le C U hC η m (Ξ / (1 - Ξ)) (div_nonneg hΞ0 (by linarith)) h3 h9
    have h4 : 2 * (Ξ / (1 - Ξ)) ≤ (2 * Real.sqrt Ξ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hΞ0]
      have h1Ξ : 0 < 1 - Ξ := by linarith
      rw [mul_div_assoc', div_le_iff₀ h1Ξ]
      nlinarith
    have h5 : C.optErr (C.channelU (U.unitary η)) ^ 2 ≤ ENNReal.ofReal ((2 * Real.sqrt Ξ) ^ 2) :=
      hu.trans (hleak.trans (ENNReal.ofReal_le_ofReal h4))
    refine (ennreal_le_of_sq_le _ _ (by positivity) h5).trans (ENNReal.ofReal_le_ofReal ?_)
    calc 2 * Real.sqrt Ξ ≤ 2 * Real.sqrt B0 := by gcongr
      _ ≤ Bd := hkey
  · rw [not_lt] at hsmall
    have h5 : C.optErr (C.channelU (U.unitary η)) ^ 2 ≤ ENNReal.ofReal ((Real.sqrt 2) ^ 2) := by
      rw [Real.sq_sqrt (by norm_num)]
      exact hu.trans (leak_le_two C U hC η)
    refine (ennreal_le_of_sq_le _ _ (Real.sqrt_nonneg _) h5).trans (ENNReal.ofReal_le_ofReal ?_)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc Real.sqrt 2 ≤ Real.sqrt (4 * B0) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt B0 := by rw [Real.sqrt_mul (by norm_num), h4]
      _ ≤ Bd := hkey

end parta

end T14S

namespace T14S

open Filter Topology

section asymp

lemma asymp_bound (A q : ℝ) (hA : 0 ≤ A) (hq0 : 0 < q) (hq1 : q < 1) (r : ℕ) (hr : 1 ≤ r)
    (K : ℝ) (hK : 0 < K) (hqK : q < Real.exp (-(r / K))) (N d : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (hd : ∀ᶠ i in atTop, K * Real.log (N i) ≤ d i) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ i₀ : ℕ, ∀ i ≥ i₀, A * Real.sqrt (N i) * q ^ ((d i : ℝ) / (2 * r)) ≤ ε := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  set β := -(K * Real.log q) / (2 * r) with hβ
  have hlogq : Real.log q < -(r / K) := by
    rw [← Real.exp_lt_exp, Real.exp_log hq0]; exact hqK
  have hβ1 : 1 / 2 < β := by
    rw [hβ, lt_div_iff₀ (by positivity)]
    have : K * Real.log q < -r := by
      have := mul_lt_mul_of_pos_left hlogq hK
      rwa [mul_neg, mul_div_cancel₀ _ hK.ne'] at this
    linarith
  have hlim : Tendsto (fun i => A * ((N i : ℝ) ^ (-(β - 1 / 2)))) atTop (𝓝 (A * 0)) :=
    ((tendsto_rpow_neg_atTop (by linarith)).comp
      (tendsto_natCast_atTop_atTop.comp hN)).const_mul A
  rw [mul_zero] at hlim
  have hev1 := hlim.eventually (gt_mem_nhds hε)
  have hev2 := hN.eventually_ge_atTop 1
  obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.mp ((hev1.and hev2).and hd)
  refine ⟨i₀, fun i hi => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hi₀ i hi
  have hNpos : (0 : ℝ) < N i := by exact_mod_cast h2
  have hexp : K * Real.log (N i) / (2 * r) ≤ (d i : ℝ) / (2 * r) :=
    div_le_div_of_nonneg_right h3 (by positivity)
  have hq_le : q ^ ((d i : ℝ) / (2 * r)) ≤ q ^ (K * Real.log (N i) / (2 * r)) :=
    Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hexp
  have hq_eq : q ^ (K * Real.log (N i) / (2 * r)) = (N i : ℝ) ^ (-β) := by
    rw [Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hNpos, hβ]
    congr 1
    field_simp
  have hsq : Real.sqrt (N i) * (N i : ℝ) ^ (-β) = (N i : ℝ) ^ (-(β - 1 / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]
    congr 1; ring
  calc A * Real.sqrt (N i) * q ^ ((d i : ℝ) / (2 * r))
      ≤ A * Real.sqrt (N i) * q ^ (K * Real.log (N i) / (2 * r)) :=
        mul_le_mul_of_nonneg_left hq_le (mul_nonneg hA (Real.sqrt_nonneg _))
    _ = A * (N i : ℝ) ^ (-(β - 1 / 2)) := by rw [hq_eq, mul_assoc, hsq]
    _ ≤ ε := h1.le

/-- From `|η| < arcsin t` with `0 < t ≤ 1`: `|η| ≤ π/2` and `sin |η| < t`. -/
lemma sin_lt_of_lt_arcsin (η t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (h : |η| < Real.arcsin t) :
    |η| ≤ Real.pi / 2 ∧ Real.sin |η| < t := by
  have hle : Real.arcsin t ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two t
  refine ⟨by linarith, ?_⟩
  have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [abs_nonneg η, Real.pi_pos])
    hle h
  rwa [Real.sin_arcsin (by linarith) ht1] at this

end asymp

end T14S

open T14S Filter in
/-- **Theorem 14 (optimal recovery threshold)**, arXiv:2609.20537v1, p. 14. -/
theorem solution (w ℓ D r : ℕ) (hw : 1 ≤ w) (hℓ : 1 ≤ ℓ) (hD : 1 ≤ D) (hr : 1 ≤ r)
    (N : ℕ → ℕ) (C : (i : ℕ) → StabilizerCode (N i)) (d : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (hC : ∀ i, (C i).IsValid) (hLDPC : ∀ i, (C i).IsLDPC w ℓ)
    (hd : ∀ i, 1 ≤ d i ∧ (C i).DistanceAtLeast (d i)) :
    (∀ (i : ℕ) (η : ℝ), |η| ≤ Real.pi / 2 → 2 * chi w ℓ D r * Real.sin |η| < 1 →
      ∀ U : Circuit (N i) D r,
        optErrCoherent (C i) U η ≤
          ENNReal.ofReal (2 * Real.sqrt (D / (chi w ℓ D r * (1 - 2 * chi w ℓ D r * Real.sin |η|)))
            * Real.sqrt (N i) * (2 * chi w ℓ D r * Real.sin |η|) ^ ((d i : ℝ) / (2 * r)))) ∧
    (∀ cd : ℝ, 0 < cd → (∀ i, cd * Real.log (N i) ≤ d i) →
      ∀ η : ℝ, |η| < Real.arcsin (Real.exp (-(r / cd)) / (2 * chi w ℓ D r)) →
        ∀ ε : ℝ, 0 < ε → ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ U : Circuit (N i) D r,
          optErrCoherent (C i) U η ≤ ENNReal.ofReal ε) ∧
    (Tendsto (fun i => (d i : ℝ) / Real.log (N i)) atTop atTop →
      ∀ η : ℝ, |η| < Real.arcsin (1 / (2 * chi w ℓ D r)) →
        ∀ ε : ℝ, 0 < ε → ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ U : Circuit (N i) D r,
          optErrCoherent (C i) U η ≤ ENNReal.ofReal ε) := by
  set χ := chi w ℓ D r with hχ
  have hχpos : 0 < χ := chi_pos w ℓ D r
  have hχ1 : 1 ≤ χ := chi_ge_one w ℓ D r
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hA : ∀ (i : ℕ) (η : ℝ), |η| ≤ Real.pi / 2 → 2 * χ * Real.sin |η| < 1 →
      ∀ U : Circuit (N i) D r, optErrCoherent (C i) U η ≤
        ENNReal.ofReal (2 * Real.sqrt (D / (χ * (1 - 2 * χ * Real.sin |η|)))
          * Real.sqrt (N i) * (2 * χ * Real.sin |η|) ^ ((d i : ℝ) / (2 * r))) :=
    fun i η hη hq U => part_a w ℓ D r hD hr (C i) (hC i) (hLDPC i) (d i) (hd i).1 (hd i).2 η hη hq U
  have hlim : ∀ η : ℝ, |η| ≤ Real.pi / 2 → ∀ K : ℝ, 0 < K →
      2 * χ * Real.sin |η| < Real.exp (-(r / K)) → 2 * χ * Real.sin |η| < 1 →
      (∀ᶠ i in atTop, K * Real.log (N i) ≤ d i) → ∀ ε : ℝ, 0 < ε →
        ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ U : Circuit (N i) D r,
          optErrCoherent (C i) U η ≤ ENNReal.ofReal ε := by
    intro η hη K hK hqK hq1 hdev ε hε
    have hsin : 0 ≤ Real.sin |η| := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg η)
      (by linarith [Real.pi_pos])
    have hq0 : 0 ≤ 2 * χ * Real.sin |η| := by positivity
    rcases hq0.lt_or_eq with hqpos | hq0'
    · obtain ⟨i₀, hi₀⟩ := asymp_bound (2 * Real.sqrt (D / (χ * (1 - 2 * χ * Real.sin |η|))))
        (2 * χ * Real.sin |η|) (by positivity) hqpos hq1 r hr K hK hqK N d hN hdev ε hε
      exact ⟨i₀, fun i hi U => (hA i η hη hq1 U).trans (ENNReal.ofReal_le_ofReal (hi₀ i hi))⟩
    · refine ⟨0, fun i _ U => (hA i η hη hq1 U).trans (ENNReal.ofReal_le_ofReal ?_)⟩
      have hdi : (0 : ℝ) < d i := by exact_mod_cast (hd i).1
      rw [← hq0', Real.zero_rpow (by positivity), mul_zero]
      exact hε.le
  have hdev_of : Tendsto (fun i => (d i : ℝ) / Real.log (N i)) atTop atTop → ∀ K : ℝ,
      ∀ᶠ i in atTop, K * Real.log (N i) ≤ d i := by
    intro hdlog K
    filter_upwards [hdlog.eventually_ge_atTop K] with i hi
    rcases le_or_gt (Real.log (N i)) 0 with hl | hl
    · have h0 : Real.log (N i) = 0 := le_antisymm hl (Real.log_natCast_nonneg _)
      rw [h0, mul_zero]; exact Nat.cast_nonneg _
    · exact (le_div_iff₀ hl).mp hi
  refine ⟨hA, ?_, ?_⟩
  · intro cd hcd hdcd η hη ε hε
    set t := Real.exp (-(r / cd)) / (2 * χ) with ht
    have hexp1 : Real.exp (-(r / cd)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (r : ℝ) / cd := div_nonneg hrpos.le hcd.le
      linarith)
    have ht0 : 0 < t := div_pos (Real.exp_pos _) (by positivity)
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one (by positivity)]
      linarith
    obtain ⟨hη2, hsin⟩ := sin_lt_of_lt_arcsin η t ht0 ht1 hη
    have hqK : 2 * χ * Real.sin |η| < Real.exp (-(r / cd)) := by
      have := mul_lt_mul_of_pos_left hsin (by positivity : (0 : ℝ) < 2 * χ)
      rwa [ht, mul_div_cancel₀ _ (by positivity : (2 * χ : ℝ) ≠ 0)] at this
    have hq1 : 2 * χ * Real.sin |η| < 1 := lt_of_lt_of_le hqK hexp1
    exact hlim η hη2 cd hcd hqK hq1 (Filter.Eventually.of_forall hdcd) ε hε
  · intro hdlog η hη ε hε
    set t := 1 / (2 * χ) with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one (by positivity)]
      linarith
    obtain ⟨hη2, hsin⟩ := sin_lt_of_lt_arcsin η t ht0 ht1 hη
    have hq1 : 2 * χ * Real.sin |η| < 1 := by
      have := mul_lt_mul_of_pos_left hsin (by positivity : (0 : ℝ) < 2 * χ)
      rwa [ht, mul_one_div_cancel (by positivity : (2 * χ : ℝ) ≠ 0)] at this
    have hsin0 : 0 ≤ Real.sin |η| := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg η)
      (by linarith [Real.pi_pos])
    have hq0 : 0 ≤ 2 * χ * Real.sin |η| := by positivity
    by_cases hqpos : 0 < 2 * χ * Real.sin |η|
    · have hlogq : Real.log (2 * χ * Real.sin |η|) < 0 := Real.log_neg hqpos hq1
      set K := -(2 * (r : ℝ)) / Real.log (2 * χ * Real.sin |η|) with hK
      have hKpos : 0 < K := div_pos_of_neg_of_neg (by linarith) hlogq
      have hqK : 2 * χ * Real.sin |η| < Real.exp (-(r / K)) := by
        have e : -((r : ℝ) / K) = Real.log (2 * χ * Real.sin |η|) / 2 := by
          rw [hK]; field_simp
        rw [e]
        calc 2 * χ * Real.sin |η| = Real.exp (Real.log (2 * χ * Real.sin |η|)) :=
              (Real.exp_log hqpos).symm
          _ < Real.exp (Real.log (2 * χ * Real.sin |η|) / 2) := by
              apply Real.exp_lt_exp.mpr; linarith
      exact hlim η hη2 K hKpos hqK hq1 (hdev_of hdlog K) ε hε
    · have hq0' : 2 * χ * Real.sin |η| = 0 := le_antisymm (not_lt.mp hqpos) hq0
      have hqK : 2 * χ * Real.sin |η| < Real.exp (-((r : ℝ) / 1)) := by
        rw [hq0']; exact Real.exp_pos _
      exact hlim η hη2 1 one_pos hqK hq1 (hdev_of hdlog 1) ε hε
