-- Prove2me | solution 1 for CoherentQLDPC.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:34:28.75022+00:00
-- url     : https://prove2.me/submissions/30f71686-8706-48a3-9417-84cedda4afd1

import Mathlib
import Definitions.hex_b0.hex_ab.Def_CoherentQLDPC_Channels

open Matrix
open scoped ENNReal

open CoherentQLDPC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace CQAux39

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
end CQAux39

namespace CQAux39T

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
end CQAux39T

namespace CQAux39U

open CQAux39T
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
end CQAux39U

namespace CQAux39V

open CQAux39T CQAux39U
open scoped MatrixOrder ComplexOrder

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize



section synd

variable {n : ℕ} (C : StabilizerCode n)

lemma gen_herm (j : Fin C.m) : (C.gen j)ᴴ = C.gen j := by
  rw [CQAux39.gen_eq, Matrix.conjTranspose_smul, CQAux39.pauliOp_conjTranspose]
  congr 1
  unfold CQAux39.gsign
  split_ifs <;> simp

lemma fac_herm (t : Fin C.m → Bool) (j : Fin C.m) : (CQAux39.fac C t j)ᴴ = CQAux39.fac C t j := by
  unfold CQAux39.fac
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, gen_herm]
  congr 1
  · simp
  · congr 2
    split_ifs <;> simp

variable (hcomm : ∀ i j, C.gen i * C.gen j = C.gen j * C.gen i)
include hcomm

lemma synProj_herm (t : Fin C.m → Bool) : (C.synProj t)ᴴ = C.synProj t := by
  rw [CQAux39.synProj_eq, Matrix.conjTranspose_list_prod, List.map_ofFn]
  have hf : (Matrix.conjTranspose ∘ CQAux39.fac C t) = CQAux39.fac C t := by
    funext j; exact fac_herm C t j
  rw [hf]
  have hpw : (List.ofFn (CQAux39.fac C t)).reverse.Pairwise Commute := by
    rw [List.pairwise_reverse, List.pairwise_ofFn]
    intro i k _
    exact CQAux39.fac_comm C hcomm t t k i
  exact (List.reverse_perm _).prod_eq' hpw

lemma synProj_mul_gen (t : Fin C.m → Bool) (j : Fin C.m) :
    C.synProj t * C.gen j = CQAux39.bsign (t j) • C.synProj t := by
  rw [← (CQAux39.gen_comm_synProj C hcomm t j).eq, CQAux39.gen_mul_synProj C hcomm]

lemma synProj_idem (t : Fin C.m → Bool) : C.synProj t * C.synProj t = C.synProj t := by
  have hfac : ∀ j, C.synProj t * CQAux39.fac C t j = C.synProj t := by
    intro j
    unfold CQAux39.fac
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, synProj_mul_gen C hcomm,
      smul_smul]
    have : (if t j = true then (-1 : ℂ) else 1) * CQAux39.bsign (t j) = 1 := by
      unfold CQAux39.bsign; split_ifs <;> norm_num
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
  conv_lhs => rw [CQAux39.synProj_eq C t]
  exact key _ _ hfac

lemma synProj_orth (s t : Fin C.m → Bool) (hst : s ≠ t) : C.synProj s * C.synProj t = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, s j ≠ t j := Function.ne_iff.mp hst
  have h1 : C.gen j * (C.synProj s * C.synProj t) =
      CQAux39.bsign (s j) • (C.synProj s * C.synProj t) := by
    rw [← Matrix.mul_assoc, CQAux39.gen_mul_synProj C hcomm, Matrix.smul_mul]
  have h2 : C.gen j * (C.synProj s * C.synProj t) =
      CQAux39.bsign (t j) • (C.synProj s * C.synProj t) := by
    rw [← Matrix.mul_assoc, (CQAux39.gen_comm_synProj C hcomm s j).eq, Matrix.mul_assoc,
      CQAux39.gen_mul_synProj C hcomm, Matrix.mul_smul]
  rw [h1] at h2
  have h3 : (CQAux39.bsign (s j) - CQAux39.bsign (t j)) • (C.synProj s * C.synProj t) = 0 := by
    rw [sub_smul, h2, sub_self]
  have h4 : CQAux39.bsign (s j) - CQAux39.bsign (t j) ≠ 0 := by
    unfold CQAux39.bsign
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
end CQAux39V

namespace L6G

open CQAux39T CQAux39U CQAux39V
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

end L6G

namespace L6G

open CQAux39T CQAux39U CQAux39V
open scoped MatrixOrder ComplexOrder Kronecker

local notation "N" => QAlgorithms.traceNorm

section ps

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma trace_mul_psd_nonneg {P Q : Matrix κ κ ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace.re := by
  obtain ⟨a, ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  rw [ha, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have h := (hQ.mul_mul_conjTranspose_same a).trace_nonneg
  rw [Complex.nonneg_iff] at h
  simpa [Matrix.mul_assoc] using h.1

lemma powers_stormer (A B : Matrix κ κ ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ Θ : Matrix κ κ ℂ, Θᴴ = Θ ∧ Θ * Θ = 1 ∧
      ((A - B) * (A - B)).trace.re ≤ (Θ * (A * A - B * B)).trace.re := by
  set D := A - B with hD
  have hDsa : IsSelfAdjoint D := by
    show Dᴴ = D
    rw [hD, Matrix.conjTranspose_sub, hA.isHermitian.eq, hB.isHermitian.eq]
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ D) := fun f =>
    Matrix.finite_real_spectrum.continuousOn _
  set Θ := cfc (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else -1) D with hΘ
  set Dp := cfc (fun x : ℝ => max x 0) D with hDp
  set Dm := cfc (fun x : ℝ => max (-x) 0) D with hDm
  have hDeq : D = Dp - Dm := by
    rw [hDp, hDm, ← cfc_sub _ _ D (hc _) (hc _)]
    conv_lhs => rw [← cfc_id' ℝ D hDsa]
    refine cfc_congr fun x _ => ?_
    rcases le_total 0 x with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have hΘD : Θ * D = Dp + Dm := by
    conv_lhs => rw [show D = cfc (fun x : ℝ => x) D from (cfc_id' ℝ D hDsa).symm]
    rw [hΘ, hDp, hDm, ← cfc_mul _ _ D (hc _) (hc _), ← cfc_add D _ _ (hc _) (hc _)]
    refine cfc_congr fun x _ => ?_
    rcases le_total 0 x with h | h
    · simp [h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · rcases h.lt_or_eq with h' | h'
      · simp [not_le.mpr h', max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      · subst h'; simp
  have hDΘ : D * Θ = Dp + Dm := by
    conv_lhs => rw [show D = cfc (fun x : ℝ => x) D from (cfc_id' ℝ D hDsa).symm]
    rw [hΘ, hDp, hDm, ← cfc_mul _ _ D (hc _) (hc _), ← cfc_add D _ _ (hc _) (hc _)]
    refine cfc_congr fun x _ => ?_
    rcases le_total 0 x with h | h
    · simp [h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · rcases h.lt_or_eq with h' | h'
      · simp [not_le.mpr h', max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      · subst h'; simp
  have hpm : Dp * Dm = 0 := by
    rw [hDp, hDm, ← cfc_mul _ _ D (hc _) (hc _)]
    rw [show (0 : Matrix κ κ ℂ) = cfc (fun _ : ℝ => (0 : ℝ)) D from (cfc_zero ℝ D).symm]
    refine cfc_congr fun x _ => ?_
    rcases le_total 0 x with h | h
    · simp [max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h]
  have hmp : Dm * Dp = 0 := by
    rw [hDp, hDm, ← cfc_mul _ _ D (hc _) (hc _)]
    rw [show (0 : Matrix κ κ ℂ) = cfc (fun _ : ℝ => (0 : ℝ)) D from (cfc_zero ℝ D).symm]
    refine cfc_congr fun x _ => ?_
    rcases le_total 0 x with h | h
    · simp [max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h]
  have hΘΘ : Θ * Θ = 1 := by
    rw [hΘ, ← cfc_mul _ _ D (hc _) (hc _)]
    rw [show (1 : Matrix κ κ ℂ) = cfc (fun _ : ℝ => (1 : ℝ)) D from (cfc_const_one ℝ D hDsa).symm]
    refine cfc_congr fun x _ => ?_
    split_ifs <;> norm_num
  have hΘh : Θᴴ = Θ := by
    have : IsSelfAdjoint Θ := cfc_predicate _ _
    exact this
  have hDp_psd : Dp.PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef, hDp]
    exact cfc_nonneg fun x _ => le_max_right _ _
  have hDm_psd : Dm.PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef, hDm]
    exact cfc_nonneg fun x _ => le_max_right _ _
  refine ⟨Θ, hΘh, hΘΘ, ?_⟩
  have h0 : A - B = Dp - Dm := by rw [← hD]; exact hDeq
  have hAB : A = B + Dp - Dm := by
    have e : A = B + (A - B) := by abel
    rw [h0] at e
    rw [e]; abel
  have e2 : (A - B) * (A + B) + (A + B) * (A - B) = (A * A - B * B) + (A * A - B * B) := by
    noncomm_ring
  have htr2 : (Θ * (A * A - B * B)).trace + (Θ * (A * A - B * B)).trace =
      ((Dp + Dm) * (A + B)).trace + ((Dp + Dm) * (A + B)).trace := by
    rw [← Matrix.trace_add, ← Matrix.mul_add, ← e2, Matrix.mul_add, Matrix.trace_add]
    congr 1
    · rw [← Matrix.mul_assoc, ← hD, hΘD]
    · rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← hD, hDΘ]
  have e3 : Dp * (A + B) = (2 : ℂ) • (Dp * B) + Dp * Dp := by
    rw [hAB, show B + Dp - Dm + B = B + B + Dp - Dm by abel]
    simp only [Matrix.mul_add, Matrix.mul_sub, hpm, two_smul]
    abel
  have e4 : Dm * (A + B) = (2 : ℂ) • (Dm * A) + Dm * Dm := by
    have hB' : B = A - Dp + Dm := by rw [hAB]; abel
    rw [hB', show A + (A - Dp + Dm) = A + A - Dp + Dm by abel]
    simp only [Matrix.mul_add, Matrix.mul_sub, hmp, two_smul]
    abel
  have e5 : (A - B) * (A - B) = Dp * Dp + Dm * Dm := by
    rw [← hD, hDeq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, hpm, hmp]
    abel
  have key : ((Dp + Dm) * (A + B)).trace.re =
      2 * (Dp * B).trace.re + 2 * (Dm * A).trace.re + ((A - B) * (A - B)).trace.re := by
    rw [Matrix.add_mul, e3, e4, e5]
    simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, smul_eq_mul]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    ring
  have h1 := trace_mul_psd_nonneg hDp_psd hB
  have h2 := trace_mul_psd_nonneg hDm_psd hA
  have h3 : (Θ * (A * A - B * B)).trace.re = ((Dp + Dm) * (A + B)).trace.re := by
    have := congrArg Complex.re htr2
    simp only [Complex.add_re] at this
    linarith
  rw [h3, key]
  linarith

end ps

end L6G

namespace L6G

open CQAux39T CQAux39U CQAux39V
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

end L6G

namespace L6S

open CQAux39T CQAux39U CQAux39V L6G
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

end L6S

namespace L6S

open CQAux39T CQAux39U CQAux39V L6G
open scoped MatrixOrder ComplexOrder Kronecker

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

section part1

variable {n : ℕ} (C : StabilizerCode n) (U : QOp n)

lemma tn_congr_mul {κ : Type} [Fintype κ] [DecidableEq κ] (X Y : Matrix κ κ ℂ)
    (h : Xᴴ * X = Yᴴ * Y) : N X = N Y := by
  unfold QAlgorithms.traceNorm; rw [h]

theorem part1 (hC : C.IsValid) (hU : U ∈ Matrix.unitaryGroup (Qb n) ℂ) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : dnorm (C.complementary U ∘ (id - depol (Lq C.k))) ≤ ENNReal.ofReal δ)
    (ρ : Matrix (Lq C.k) (Lq C.k) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    1 - δ / 2 ≤ ∑ s, Real.sqrt (cs C U s) * N (Gop C U s * ρ) := by
  set R := psqrt ρ with hRdef
  have hRpsd : R.PosSemidef := psqrt_psd ρ
  have hRh : R.IsHermitian := hRpsd.isHermitian
  have hRR : R * R = ρ := psqrt_mul_self hρ
  set Y : Matrix (Lq C.k × Lq C.k) (Lq C.k × Lq C.k) ℂ :=
    fun a b => R a.2 a.1 * star (R b.2 b.1) with hY
  set v : Lq C.k × Lq C.k → ℂ := fun a => R a.2 a.1 with hv
  have hYv : Y = Matrix.vecMulVec v (star v) := by
    ext a b; simp [hY, hv, Matrix.vecMulVec_apply]
  have hYpsd : Y.PosSemidef := by rw [hYv]; exact Matrix.posSemidef_vecMulVec_self_star v
  have hNY : N Y = 1 := by
    rw [tn_psd' hYpsd]
    have : Y.trace = (R * R).trace := by
      simp only [Matrix.trace, Matrix.diag, hY, Fintype.sum_prod_type, Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hRh.apply i x]
    rw [this, hRR, htr]; simp
  set O := stab (C.complementary U ∘ (id - depol (Lq C.k))) Y with hO
  have hNO : N O ≤ δ := by
    have h1 : ENNReal.ofReal (N O) ≤ dnorm (C.complementary U ∘ (id - depol (Lq C.k))) := by
      unfold dnorm RandomDimReduction.Channel.diamond
      refine le_iSup₂_of_le Y ?_ ?_
      · exact ((tn_congr_inst _ _ Y).trans hNY).le
      · exact le_of_eq (congrArg ENNReal.ofReal (tn_congr_inst _ _ _))
    exact (ENNReal.ofReal_le_ofReal_iff hδ0).mp (h1.trans hδ)
  -- the operators of Powers–Størmer
  set As : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ := fun s => psqrt (R * Mop C U s * R) with hAs
  set Bs : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ :=
    fun s => ((Real.sqrt (cs C U s) : ℝ) : ℂ) • R with hBs
  have hRMR : ∀ s, (R * Mop C U s * R).PosSemidef := fun s => by
    have := (Mop_psd C U s).conjTranspose_mul_mul_same R
    rwa [hRh.eq] at this
  have hAA : ∀ s, As s * As s = R * Mop C U s * R := fun s => psqrt_mul_self (hRMR s)
  have hBB : ∀ s, Bs s * Bs s = ((cs C U s : ℝ) : ℂ) • (R * R) := fun s => by
    simp only [hBs, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (cs_nonneg C U s)]
  have hPS : ∀ s, ∃ Θ : Matrix (Lq C.k) (Lq C.k) ℂ, Θᴴ = Θ ∧ Θ * Θ = 1 ∧
      ((As s - Bs s) * (As s - Bs s)).trace.re ≤ (Θ * (As s * As s - Bs s * Bs s)).trace.re :=
    fun s => powers_stormer _ _ (psqrt_psd _) (psd_smul_nonneg hRpsd (Real.sqrt_nonneg _))
  choose Θ hΘh hΘΘ hΘle using hPS
  -- the block contraction
  set Z : Matrix (Lq C.k × C.Syn) (Lq C.k × C.Syn) ℂ := Matrix.blockDiagonal fun s => (Θ s)ᵀ
    with hZ
  have hZs : ∀ s, (Θ s)ᵀ * ((Θ s)ᵀ)ᴴ = 1 := by
    intro s
    have h1 : ((Θ s)ᵀ)ᴴ = ((Θ s)ᴴ)ᵀ := by ext i j; rfl
    rw [h1, hΘh s, ← Matrix.transpose_mul, hΘΘ s, Matrix.transpose_one]
  have hZZ : Z * Zᴴ = 1 := by
    rw [hZ, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    simp only [hZs]
    exact Matrix.blockDiagonal_one
  have hZh : Zᴴ = Z := by
    rw [hZ, Matrix.blockDiagonal_conjTranspose]
    congr 1
    funext s
    have h1 : ((Θ s)ᵀ)ᴴ = ((Θ s)ᴴ)ᵀ := by ext i j; rfl
    rw [h1, hΘh s]
  have htrZ : (Zᴴ * O).trace =
      ∑ s, (Θ s * (R * Mop C U s * R - ((cs C U s : ℝ) : ℂ) • (R * R))).trace := by
    rw [hZh]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, hZ,
      Matrix.blockDiagonal_apply, Matrix.transpose_apply, hO]
    simp only [hY, stab_leak_apply C U R hRh]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [Ne.symm hts]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hZc : (1 - Z * Zᴴ).PosSemidef := by rw [hZZ, sub_self]; exact Matrix.PosSemidef.zero
  have hZO := hold_contr Z O hZc
  have hsum1 : ∑ s, (Θ s * (R * Mop C U s * R - ((cs C U s : ℝ) : ℂ) • (R * R))).trace.re ≤ δ := by
    have := (Complex.re_le_norm _).trans hZO
    rw [htrZ, Complex.re_sum] at this
    linarith
  have hAsh : ∀ s, (As s)ᴴ = As s := fun s => (psqrt_psd _).isHermitian.eq
  have hstep : ∀ s, (As s * As s).trace.re + (Bs s * Bs s).trace.re -
      2 * (Real.sqrt (cs C U s) * N (Gop C U s * ρ)) ≤
      (Θ s * (R * Mop C U s * R - ((cs C U s : ℝ) : ℂ) • (R * R))).trace.re := by
    intro s
    have h1 := hΘle s
    have h2 : ((As s - Bs s) * (As s - Bs s)).trace.re =
        (As s * As s).trace.re + (Bs s * Bs s).trace.re - 2 * (As s * Bs s).trace.re := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]
      rw [Matrix.trace_mul_comm (Bs s) (As s)]
      ring
    have h3 : (As s * Bs s).trace.re ≤ Real.sqrt (cs C U s) * N (Gop C U s * ρ) := by
      have e : As s * Bs s = ((Real.sqrt (cs C U s) : ℝ) : ℂ) • (As s * R) := by
        simp only [hBs, Matrix.mul_smul]
      rw [e, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      have h4 : N (As s * R) = N (Gop C U s * ρ) := by
        apply tn_congr_mul
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAsh, hRh.eq, Gop_herm, ← hRR]
        calc R * As s * (As s * R) = R * (As s * As s) * R := by simp only [Matrix.mul_assoc]
          _ = R * (R * Mop C U s * R) * R := by rw [hAA s]
          _ = R * R * (Gop C U s * Gop C U s) * (R * R) := by
              rw [Gop_mul_self]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [Matrix.conjTranspose_mul, hRh.eq]; simp only [Matrix.mul_assoc]
      rw [← h4]
      exact (Complex.re_le_norm _).trans (abs_trace_le_tn _)
    rw [hAA s, hBB s] at h1
    rw [hAA s, hBB s] at h2 ⊢
    linarith
  have hA_sum : ∑ s, (As s * As s).trace.re = 1 := by
    simp only [hAA]
    rw [← Complex.re_sum, ← Matrix.trace_sum]
    rw [show ∑ s, R * Mop C U s * R = R * (∑ s, Mop C U s) * R by
      simp only [Matrix.mul_sum, Matrix.sum_mul], sum_Mop C U hC hU, Matrix.mul_one, hRR, htr]
    simp
  have hB_sum : ∑ s, (Bs s * Bs s).trace.re = 1 := by
    simp only [hBB, Matrix.trace_smul, smul_eq_mul, hRR, htr, mul_one, Complex.ofReal_re]
    exact sum_cs C U hC hU
  have hfin := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hstep s)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hA_sum, hB_sum, ← Finset.mul_sum] at hfin
  linarith

end part1

end L6S

namespace L6S

open CQAux39T CQAux39U CQAux39V L6G
open scoped MatrixOrder ComplexOrder Kronecker

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

section part2

variable {n : ℕ} (C : StabilizerCode n) (U : QOp n)

def Dset : Set (Matrix (Lq C.k) (Lq C.k) ℂ) :=
  {ρ | ρ.PosSemidef ∧ ρ.trace = 1 ∧ ∀ i j, ‖ρ i j‖ ≤ 1}

def Wset : Set (C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ) :=
  {W | ∀ s, (1 - W s * (W s)ᴴ).PosSemidef ∧ ∀ i j, ‖W s i j‖ ≤ 1}

noncomputable def fval (ρ : Matrix (Lq C.k) (Lq C.k) ℂ) (W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ) :
    ℝ :=
  ∑ s, Real.sqrt (cs C U s) * ((W s)ᴴ * (Gop C U s * ρ)).trace.re

lemma isClosed_psd {κ : Type} [Fintype κ] [DecidableEq κ] :
    IsClosed {ρ : Matrix κ κ ℂ | ρ.PosSemidef} := by
  have e : {ρ : Matrix κ κ ℂ | ρ.PosSemidef} =
      {ρ | ρᴴ = ρ} ∩ ⋂ x : κ → ℂ, ({ρ | 0 ≤ (star x ⬝ᵥ (ρ *ᵥ x)).re} ∩
        {ρ | (star x ⬝ᵥ (ρ *ᵥ x)).im = 0}) := by
    ext ρ
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun x => ?_⟩
      have := Complex.nonneg_iff.mp (h2 x)
      exact ⟨this.1, this.2.symm⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun x => Complex.nonneg_iff.mpr ⟨(h2 x).1, (h2 x).2.symm⟩⟩
  rw [e]
  have hc : ∀ x : κ → ℂ, Continuous fun ρ : Matrix κ κ ℂ => star x ⬝ᵥ (ρ *ᵥ x) := fun x =>
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  refine (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun x => ?_)
  exact (isClosed_le continuous_const (Complex.continuous_re.comp (hc x))).inter
    (isClosed_eq (Complex.continuous_im.comp (hc x)) continuous_const)

lemma isCompact_box {κ : Type} [Fintype κ] :
    IsCompact {ρ : Matrix κ κ ℂ | ∀ i j, ‖ρ i j‖ ≤ 1} := by
  have : {ρ : Matrix κ κ ℂ | ∀ i j, ‖ρ i j‖ ≤ 1} =
      Set.pi Set.univ (fun _ : κ => Set.pi Set.univ (fun _ : κ => Metric.closedBall (0 : ℂ) 1)) := by
    ext ρ
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h i _ j _
      simpa [Metric.mem_closedBall, dist_zero_right] using h i j
    · intro h i j
      have := h i (Set.mem_univ _) j (Set.mem_univ _)
      simpa [Metric.mem_closedBall, dist_zero_right] using this
  rw [this]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _

lemma isClosed_box {κ : Type} [Fintype κ] :
    IsClosed {ρ : Matrix κ κ ℂ | ∀ i j, ‖ρ i j‖ ≤ 1} := by
  have : {ρ : Matrix κ κ ℂ | ∀ i j, ‖ρ i j‖ ≤ 1} = ⋂ i, ⋂ j, {ρ | ‖ρ i j‖ ≤ 1} := by
    ext ρ; simp
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le ((continuous_apply j).comp (continuous_apply i)).norm continuous_const

lemma Dset_compact : IsCompact (Dset C) := by
  refine (isCompact_box (κ := Lq C.k)).of_isClosed_subset ?_ (fun ρ hρ => hρ.2.2)
  have e : Dset C = {ρ | ρ.PosSemidef} ∩ {ρ | ρ.trace = 1} ∩ {ρ | ∀ i j, ‖ρ i j‖ ≤ 1} := by
    ext ρ; simp [Dset, and_assoc]
  rw [e]
  exact (isClosed_psd.inter (isClosed_eq continuous_id.matrix_trace continuous_const)).inter
    isClosed_box

lemma Wset_compact : IsCompact (Wset C) := by
  have hbox : IsCompact {W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ | ∀ s, ∀ i j, ‖W s i j‖ ≤ 1} := by
    have : {W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ | ∀ s, ∀ i j, ‖W s i j‖ ≤ 1} =
        Set.pi Set.univ (fun _ : C.Syn => {ρ : Matrix (Lq C.k) (Lq C.k) ℂ | ∀ i j, ‖ρ i j‖ ≤ 1}) := by
      ext W; simp
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_box
  refine hbox.of_isClosed_subset ?_ (fun W hW s => (hW s).2)
  have e : Wset C = ⋂ s, ({W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ | (1 - W s * (W s)ᴴ).PosSemidef} ∩
      {W | ∀ i j, ‖W s i j‖ ≤ 1}) := by
    ext W; simp [Wset]
  rw [e]
  refine isClosed_iInter fun s => ?_
  have hcs : Continuous fun W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ => W s := continuous_apply s
  refine IsClosed.inter ?_ ?_
  · exact isClosed_psd.preimage (continuous_const.sub (hcs.matrix_mul hcs.matrix_conjTranspose))
  · exact isClosed_box.preimage hcs

lemma rsmul_eq {κ : Type} (a : ℝ) (W : Matrix κ κ ℂ) : a • W = (a : ℂ) • W := by
  ext i j; simp [Complex.real_smul]

lemma Dset_convex : Convex ℝ (Dset C) := by
  intro ρ1 h1 ρ2 h2 a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · rw [rsmul_eq, rsmul_eq]
    exact (psd_smul_nonneg h1.1 ha).add (psd_smul_nonneg h2.1 hb)
  · rw [rsmul_eq, rsmul_eq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h1.2.1, h2.2.1]
    simp only [smul_eq_mul, mul_one]
    exact_mod_cast hab
  · intro i j
    rw [rsmul_eq, rsmul_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc ‖(a : ℂ) * ρ1 i j + (b : ℂ) * ρ2 i j‖ ≤ ‖(a : ℂ) * ρ1 i j‖ + ‖(b : ℂ) * ρ2 i j‖ :=
          norm_add_le _ _
      _ = a * ‖ρ1 i j‖ + b * ‖ρ2 i j‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
            Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by
          gcongr
          · exact h1.2.2 i j
          · exact h2.2.2 i j
      _ = 1 := by rw [mul_one, mul_one, hab]

lemma contr_identity {κ : Type} [Fintype κ] [DecidableEq κ] (W1 W2 : Matrix κ κ ℂ) (a : ℝ) :
    1 - ((a : ℂ) • W1 + ((1 - a : ℝ) : ℂ) • W2) * ((a : ℂ) • W1 + ((1 - a : ℝ) : ℂ) • W2)ᴴ =
      (a : ℂ) • (1 - W1 * W1ᴴ) + ((1 - a : ℝ) : ℂ) • (1 - W2 * W2ᴴ) +
        ((a * (1 - a) : ℝ) : ℂ) • ((W1 - W2) * (W1 - W2)ᴴ) := by
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal]
  simp only [Matrix.conjTranspose_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]
  module

lemma Wset_convex : Convex ℝ (Wset C) := by
  intro W1 h1 W2 h2 a b ha hb hab
  intro s
  obtain rfl : b = 1 - a := by linarith
  refine ⟨?_, ?_⟩
  · have e : (a • W1 + (1 - a) • W2) s = (a : ℂ) • W1 s + ((1 - a : ℝ) : ℂ) • W2 s := by
      simp only [Pi.add_apply, Pi.smul_apply, rsmul_eq]
    rw [e, contr_identity]
    exact ((psd_smul_nonneg (h1 s).1 ha).add (psd_smul_nonneg (h2 s).1 hb)).add
      (psd_smul_nonneg (by simpa using posSemidef_conjTranspose_mul_self (W1 s - W2 s)ᴴ)
        (mul_nonneg ha hb))
  · intro i j
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    calc ‖(a : ℂ) * W1 s i j + ((1 - a : ℝ) : ℂ) * W2 s i j‖
        ≤ ‖(a : ℂ) * W1 s i j‖ + ‖((1 - a : ℝ) : ℂ) * W2 s i j‖ := norm_add_le _ _
      _ = a * ‖W1 s i j‖ + (1 - a) * ‖W2 s i j‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
            Real.norm_of_nonneg hb]
      _ ≤ a * 1 + (1 - a) * 1 := by
          gcongr
          · exact (h1 s).2 i j
          · exact (h2 s).2 i j
      _ = 1 := by ring

lemma fval_cont_rho (W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ) :
    Continuous fun ρ => fval C U ρ W := by
  unfold fval
  refine continuous_finset_sum _ fun s _ => continuous_const.mul ?_
  exact Complex.continuous_re.comp
    ((continuous_const.matrix_mul (continuous_const.matrix_mul continuous_id)).matrix_trace)

lemma fval_cont_W (ρ : Matrix (Lq C.k) (Lq C.k) ℂ) : Continuous fun W => fval C U ρ W := by
  unfold fval
  refine continuous_finset_sum _ fun s _ => continuous_const.mul ?_
  exact Complex.continuous_re.comp
    (((continuous_apply s).matrix_conjTranspose.matrix_mul continuous_const).matrix_trace)

lemma fval_add_rho (ρ1 ρ2 : Matrix (Lq C.k) (Lq C.k) ℂ) (W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ)
    (a b : ℝ) : fval C U (a • ρ1 + b • ρ2) W = a * fval C U ρ1 W + b * fval C U ρ2 W := by
  unfold fval
  rw [rsmul_eq, rsmul_eq]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> (refine Finset.sum_congr rfl fun s _ => ?_; ring)

lemma fval_add_W (ρ : Matrix (Lq C.k) (Lq C.k) ℂ) (W1 W2 : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ)
    (a b : ℝ) : fval C U ρ (a • W1 + b • W2) = a * fval C U ρ W1 + b * fval C U ρ W2 := by
  unfold fval
  simp only [Pi.add_apply, Pi.smul_apply, rsmul_eq, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.add_mul,
    Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re,
    Complex.re_ofReal_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> (refine Finset.sum_congr rfl fun s _ => ?_; ring)

lemma entry_le_of_contr {κ : Type} [Fintype κ] [DecidableEq κ] (W : Matrix κ κ ℂ)
    (h : (1 - W * Wᴴ).PosSemidef) (i j : κ) : ‖W i j‖ ≤ 1 := by
  have hd := h.diag_nonneg (i := i)
  rw [Complex.nonneg_iff] at hd
  have hz : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have e : ((1 - W * Wᴴ) i i).re = 1 - ∑ l, ‖W i l‖ ^ 2 := by
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.sub_re, Complex.one_re, Complex.re_sum, hz]
  have hsum : ‖W i j‖ ^ 2 ≤ ∑ l, ‖W i l‖ ^ 2 :=
    Finset.single_le_sum (f := fun l => ‖W i l‖ ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ j)
  have h1 : ‖W i j‖ ^ 2 ≤ 1 := by linarith [hd.1]
  nlinarith [norm_nonneg (W i j)]

theorem saddle : ∃ ρ0 ∈ Dset C, ∃ W0 ∈ Wset C,
    ∀ ρ ∈ Dset C, ∀ W ∈ Wset C, fval C U ρ0 W ≤ fval C U ρ W0 := by
  have ne_X : (Dset C).Nonempty := by
    obtain ⟨i0⟩ : Nonempty (Lq C.k) := inferInstance
    refine ⟨Matrix.vecMulVec (Pi.single i0 1) (star (Pi.single i0 1)), ?_, ?_, ?_⟩
    · exact Matrix.posSemidef_vecMulVec_self_star _
    · rw [Matrix.trace_vecMulVec]
      simp [dotProduct, Pi.single_apply]
    · intro i j
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply]
      by_cases hi : i = i0 <;> by_cases hj : j = i0 <;> simp [hi, hj]
  have ne_Y : (Wset C).Nonempty := ⟨0, fun s => ⟨by simpa using Matrix.PosSemidef.one, by simp⟩⟩
  have hconv : ∀ W ∈ Wset C, QuasiconvexOn ℝ (Dset C) (fun ρ => fval C U ρ W) := fun W _ =>
    ConvexOn.quasiconvexOn ⟨Dset_convex C, fun ρ1 _ ρ2 _ a b _ _ _ => by
      dsimp only; rw [fval_add_rho]; simp only [smul_eq_mul]; exact le_rfl⟩
  have hconc : ∀ ρ ∈ Dset C, QuasiconcaveOn ℝ (Wset C) (fun W => fval C U ρ W) := fun ρ _ =>
    ConcaveOn.quasiconcaveOn ⟨Wset_convex C, fun W1 _ W2 _ a b _ _ _ => by
      dsimp only; rw [fval_add_W]; simp only [smul_eq_mul]; exact le_rfl⟩
  obtain ⟨a, ha, b, hb, h⟩ := Sion.exists_isSaddlePointOn (f := fun ρ W => fval C U ρ W) ne_X
    (Dset_convex C) (Dset_compact C)
    (fun W _ => (fval_cont_rho C U W).lowerSemicontinuous.lowerSemicontinuousOn _) hconv
    (Wset_convex C) ne_Y (Wset_compact C)
    (fun ρ _ => (fval_cont_W C U ρ).upperSemicontinuous.upperSemicontinuousOn _) hconc
  exact ⟨a, ha, b, hb, fun ρ hρ W hW => h ρ hρ W hW⟩

theorem part2 (hC : C.IsValid) (hU : U ∈ Matrix.unitaryGroup (Qb n) ℂ) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : dnorm (C.complementary U ∘ (id - depol (Lq C.k))) ≤ ENNReal.ofReal δ) :
    ∃ W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ, (∀ s, (1 - W s * (W s)ᴴ).PosSemidef) ∧
      ∀ ρ ∈ Dset C, 1 - δ / 2 ≤ fval C U ρ W := by
  obtain ⟨ρ0, hρ0, W0, hW0, hsad⟩ := saddle C U
  refine ⟨W0, fun s => (hW0 s).1, fun ρ hρ => ?_⟩
  set Wp : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ := fun s => polW (Gop C U s * ρ0) with hWpdef
  have hWp : Wp ∈ Wset C := fun s =>
    ⟨one_sub_WWs_psd _, entry_le_of_contr _ (one_sub_WWs_psd _)⟩
  have h1 := hsad ρ hρ Wp hWp
  have h2 : fval C U ρ0 Wp = ∑ s, Real.sqrt (cs C U s) * N (Gop C U s * ρ0) := by
    unfold fval
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [traceNorm_eq_polW]
  have h3 := part1 C U hC hU δ hδ0 hδ ρ0 hρ0.1 hρ0.2.1
  linarith

end part2

end L6S

namespace L6S

open CQAux39T CQAux39U CQAux39V L6G
open scoped MatrixOrder ComplexOrder Kronecker

local notation "N" => QAlgorithms.traceNorm

section part2b

variable {n : ℕ} (C : StabilizerCode n) (U : QOp n)

noncomputable def Hop (W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ) : Matrix (Lq C.k) (Lq C.k) ℂ :=
  ∑ s, ((Real.sqrt (cs C U s) : ℝ) : ℂ) • ((W s)ᴴ * Gop C U s)

lemma qform_ct {κ : Type} [Fintype κ] (H : Matrix κ κ ℂ) (x : κ → ℂ) :
    star x ⬝ᵥ (Hᴴ *ᵥ x) = star (star x ⬝ᵥ (H *ᵥ x)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, star_sum, star_mul', star_star,
    Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma qform_trace {κ : Type} [Fintype κ] (H : Matrix κ κ ℂ) (x : κ → ℂ) :
    (H * Matrix.vecMulVec x (star x)).trace = star x ⬝ᵥ (H *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma fval_eq_Hop (ρ : Matrix (Lq C.k) (Lq C.k) ℂ) (W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ) :
    fval C U ρ W = (Hop C U W * ρ).trace.re := by
  unfold fval Hop
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.mul_assoc]

theorem part2b (hC : C.IsValid) (hU : U ∈ Matrix.unitaryGroup (Qb n) ℂ) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : dnorm (C.complementary U ∘ (id - depol (Lq C.k))) ≤ ENNReal.ofReal δ) :
    ∃ W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ, (∀ s, (1 - W s * (W s)ᴴ).PosSemidef) ∧
      (((δ - 2 : ℝ) : ℂ) • (1 : Matrix (Lq C.k) (Lq C.k) ℂ) + Hop C U W + (Hop C U W)ᴴ).PosSemidef := by
  obtain ⟨W, hW, hf⟩ := part2 C U hC hU δ hδ0 hδ
  refine ⟨W, hW, ?_⟩
  set H := Hop C U W with hH
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · show (((δ - 2 : ℝ) : ℂ) • (1 : Matrix (Lq C.k) (Lq C.k) ℂ) + H + Hᴴ)ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Complex.star_def,
      Complex.conj_ofReal]
    abel
  · intro x
    set t : ℝ := ∑ i, ‖x i‖ ^ 2 with ht
    have hq1 : star x ⬝ᵥ ((1 : Matrix (Lq C.k) (Lq C.k) ℂ) *ᵥ x) = (t : ℂ) := by
      rw [Matrix.one_mulVec, ht]
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    have hkey : (1 - δ / 2) * t ≤ (star x ⬝ᵥ (H *ᵥ x)).re := by
      rcases (show (0 : ℝ) ≤ t from Finset.sum_nonneg fun i _ => sq_nonneg _).lt_or_eq with htp | ht0
      · set ρ : Matrix (Lq C.k) (Lq C.k) ℂ := ((t⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec x (star x) with hρ
        have hxi : ∀ i, ‖x i‖ ≤ Real.sqrt t := fun i => by
          apply Real.le_sqrt_of_sq_le
          exact Finset.single_le_sum (f := fun l => ‖x l‖ ^ 2) (fun l _ => sq_nonneg _)
            (Finset.mem_univ i)
        have hρD : ρ ∈ Dset C := by
          refine ⟨psd_smul_nonneg (Matrix.posSemidef_vecMulVec_self_star x)
            (inv_nonneg.mpr htp.le), ?_, ?_⟩
          · have htr' : x ⬝ᵥ star x = (t : ℂ) := by
              rw [dotProduct_comm, ← hq1, Matrix.one_mulVec]
            rw [hρ, Matrix.trace_smul, Matrix.trace_vecMulVec, htr']
            simp only [smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ htp.ne', Complex.ofReal_one]
          · intro i j
            rw [hρ, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, norm_mul, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr htp.le), Pi.star_apply,
              norm_star]
            have h2 : ‖x i‖ * ‖x j‖ ≤ t := by
              calc ‖x i‖ * ‖x j‖ ≤ Real.sqrt t * Real.sqrt t :=
                    mul_le_mul (hxi i) (hxi j) (norm_nonneg _) (Real.sqrt_nonneg _)
                _ = t := Real.mul_self_sqrt htp.le
            calc t⁻¹ * (‖x i‖ * ‖x j‖) ≤ t⁻¹ * t :=
                  mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr htp.le)
              _ = 1 := inv_mul_cancel₀ htp.ne'
        have h1 := hf ρ hρD
        rw [fval_eq_Hop, ← hH, hρ, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          Complex.re_ofReal_mul, qform_trace] at h1
        have := mul_le_mul_of_nonneg_left h1 htp.le
        rw [← mul_assoc, mul_inv_cancel₀ htp.ne', one_mul] at this
        linarith
      · have hx0 : x = 0 := by
          funext i
          have : ‖x i‖ ^ 2 = 0 := by
            have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (‖x l‖))).mp ht0.symm
            exact h0 i (Finset.mem_univ i)
          simpa using this
        subst hx0
        simp [← ht0]
    have hsum : star x ⬝ᵥ ((((δ - 2 : ℝ) : ℂ) • (1 : Matrix (Lq C.k) (Lq C.k) ℂ) + H + Hᴴ) *ᵥ x) =
        (((δ - 2) * t + 2 * (star x ⬝ᵥ (H *ᵥ x)).re : ℝ) : ℂ) := by
      rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add, Matrix.smul_mulVec,
        dotProduct_smul, hq1, qform_ct]
      apply Complex.ext
      · simp only [Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.star_def, Complex.conj_re]
        ring
      · simp only [Complex.add_im, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.star_def, Complex.conj_im]
        ring
    rw [hsum]
    exact Complex.zero_le_real.mpr (by nlinarith)

end part2b

end L6S

namespace L6S

open CQAux39T CQAux39U CQAux39V L6G
open scoped MatrixOrder ComplexOrder Kronecker

local notation "N" => QAlgorithms.traceNorm

section part3

variable {n : ℕ} (C : StabilizerCode n) (U : QOp n)

/-- Selection of the block `s` of an operator on `S ⊗ P`. -/
noncomputable def Esel (s : C.Syn) : Matrix (Qb n) (C.Syn × Qb n) ℂ :=
  Matrix.of fun x sy => if sy.1 = s ∧ sy.2 = x then 1 else 0

lemma Esel_blockOp (s s' : C.Syn) (Z : QOp n) :
    Esel C s * C.blockOp s' Z * (Esel C s)ᴴ = if s = s' then Z else 0 := by
  classical
  ext x y
  simp only [Matrix.mul_apply, Esel, Matrix.of_apply, Matrix.conjTranspose_apply,
    StabilizerCode.blockOp, Matrix.kroneckerMap_apply, Matrix.single_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  by_cases hss : s = s'
  · subst hss
    rw [if_pos rfl]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single x]
          · simp
          · intro b _ hb; simp [hb, Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hss]
    simp only [Matrix.zero_apply]
    refine Finset.sum_eq_zero fun s2 _ => Finset.sum_eq_zero fun y2 _ => ?_
    by_cases h2 : s2 = s
    · subst h2
      rw [Finset.sum_eq_zero]
      · simp
      intro s1 _
      refine Finset.sum_eq_zero fun x1 _ => ?_
      by_cases h1 : s1 = s2
      · subst h1
        have hne : s' ≠ s1 := fun h => hss h.symm
        simp [hss, hne]
      · simp [h1]
    · simp [h2]

lemma sum_Esel : ∑ s : C.Syn, (Esel C s)ᴴ * Esel C s = 1 := by
  classical
  ext ⟨s1, x⟩ ⟨s2, y⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Esel, Matrix.of_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply]
  by_cases h : (s1, x) = (s2, y)
  · rw [if_pos h]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [Finset.sum_eq_single s1]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : s1 = s ∧ x = z
    · by_cases h2 : s2 = s ∧ y = z
      · exfalso; apply h; rw [h1.1, h1.2, h2.1, h2.2]
      · simp [h2]
    · rw [if_neg h1, star_zero, zero_mul]

noncomputable def Eop (W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ) (s : C.Syn) :
    Matrix (Lq C.k) (Lq C.k) ℂ := psqrt (1 - W s * (W s)ᴴ)

noncomputable def Fs (W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ) (s : C.Syn) (j : Fin 2) :
    Matrix (Lq C.k) (Lq C.k) ℂ := if j = 0 then (W s)ᴴ else Eop C W s

noncomputable def Lfam (W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ) (k : C.Syn × Fin 2) :
    Matrix (Lq C.k) (Lq C.k) ℂ := Fs C W k.1 k.2 * Gop C U k.1

lemma Fs_zero (W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ) (s : C.Syn) : Fs C W s 0 = (W s)ᴴ := by
  simp [Fs]

lemma Fs_one (W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ) (s : C.Syn) : Fs C W s 1 = Eop C W s := by
  simp [Fs]

lemma sum_Fs (W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ) (hW : ∀ s, (1 - W s * (W s)ᴴ).PosSemidef)
    (s : C.Syn) : ∑ j : Fin 2, (Fs C W s j)ᴴ * Fs C W s j = 1 := by
  rw [Fin.sum_univ_two, Fs_zero, Fs_one]
  have hE : (Eop C W s)ᴴ = Eop C W s := (psqrt_psd _).isHermitian.eq
  rw [hE, Eop, psqrt_mul_self (hW s), Matrix.conjTranspose_conjTranspose]
  abel

lemma Esel_sum (M : Matrix (Lq C.k) (Qb n) ℂ) (s : C.Syn) (Z : C.Syn → QOp n) :
    ∑ s', (M * Esel C s) * C.blockOp s' (Z s') * (M * Esel C s)ᴴ = M * Z s * Mᴴ := by
  have e : ∀ s', (M * Esel C s) * C.blockOp s' (Z s') * (M * Esel C s)ᴴ =
      M * (Esel C s * C.blockOp s' (Z s') * (Esel C s)ᴴ) * Mᴴ := fun s' => by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  simp only [e, Esel_blockOp]
  rw [Finset.sum_eq_single s]
  · rw [if_pos rfl]
  · intro b _ hb; rw [if_neg (Ne.symm hb)]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem part3 (hC : C.IsValid) (W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ)
    (hW : ∀ s, (1 - W s * (W s)ᴴ).PosSemidef) :
    ∃ R : Map (C.Syn × Qb n) (Lq C.k), IsCPTP R ∧
      ∀ X, R (C.channelU U X) = ∑ k, Lfam C U W k * X * (Lfam C U W k)ᴴ := by
  classical
  set a0 : Lq C.k := fun _ => 0
  set T : C.Syn → Matrix (Qb n) (Lq C.k) ℂ := fun s => polR (Kop C U s) with hT
  set Q : C.Syn → QOp n := fun s => 1 - T s * (T s)ᴴ with hQ
  set A : C.Syn → Fin 2 → Matrix (Lq C.k) (Qb n) ℂ := fun s j => Fs C W s j * (T s)ᴴ with hA
  have hAA : ∀ s, ∑ j, (A s j)ᴴ * A s j = T s * (T s)ᴴ := fun s => by
    simp only [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have : ∀ j, T s * (Fs C W s j)ᴴ * (Fs C W s j * (T s)ᴴ) =
        T s * ((Fs C W s j)ᴴ * Fs C W s j) * (T s)ᴴ := fun j => by simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl (fun j _ => this j), ← Matrix.sum_mul, ← Matrix.mul_sum,
      sum_Fs C W hW s, Matrix.mul_one]
  let K : (C.Syn × Fin 2) ⊕ (C.Syn × Qb n) → Matrix (Lq C.k) (C.Syn × Qb n) ℂ := fun i =>
    match i with
    | Sum.inl (s, j) => A s j * Esel C s
    | Sum.inr (s, u) => (Matrix.single a0 u (1 : ℂ)) * Q s * Esel C s
  set R : Map (C.Syn × Qb n) (Lq C.k) := fun X => ∑ i, K i * X * (K i)ᴴ with hR
  have hQh : ∀ s, (Q s)ᴴ = Q s := fun s => by
    simp only [hQ, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hQi : ∀ s, Q s * Q s = Q s := fun s => by
    simp only [hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    rw [polR_polR_star_idem]
    abel
  have hQK : ∀ s, Q s * Kop C U s = 0 := fun s => polR_compl _
  have hTK : ∀ s, (T s)ᴴ * Kop C U s = Gop C U s := fun s => polR_star_M _
  have hsu : ∑ u : Qb n, (Matrix.single a0 u (1 : ℂ))ᴴ * Matrix.single a0 u (1 : ℂ) =
      (1 : QOp n) := by
    simp only [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]
    rw [← Matrix.diagonal_one]
    ext x y
    rw [Matrix.sum_apply, Matrix.diagonal_apply]
    simp only [Matrix.single_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [if_neg hxy]; refine Finset.sum_eq_zero fun u _ => ?_
      rw [if_neg]; rintro ⟨rfl, rfl⟩; exact hxy rfl
  have hsumK : ∑ i, (K i)ᴴ * K i = 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [K, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have e1 : ∀ s : C.Syn, ∑ j : Fin 2, (Esel C s)ᴴ * ((A s j)ᴴ * (A s j * Esel C s)) =
        (Esel C s)ᴴ * (T s * (T s)ᴴ * Esel C s) := by
      intro s
      have hj : ∀ j, (Esel C s)ᴴ * ((A s j)ᴴ * (A s j * Esel C s)) =
          (Esel C s)ᴴ * ((A s j)ᴴ * A s j) * Esel C s := fun j => by simp only [Matrix.mul_assoc]
      rw [Finset.sum_congr rfl (fun j _ => hj j), ← Matrix.sum_mul, ← Matrix.mul_sum, hAA,
        Matrix.mul_assoc]
    have e2 : ∀ s : C.Syn, ∑ u : Qb n, (Esel C s)ᴴ * ((Q s)ᴴ * ((Matrix.single a0 u (1 : ℂ))ᴴ *
        (Matrix.single a0 u (1 : ℂ) * (Q s * Esel C s)))) = (Esel C s)ᴴ * (Q s * Esel C s) := by
      intro s
      have hu : ∀ u : Qb n, (Esel C s)ᴴ * ((Q s)ᴴ * ((Matrix.single a0 u (1 : ℂ))ᴴ *
          (Matrix.single a0 u (1 : ℂ) * (Q s * Esel C s)))) =
          (Esel C s)ᴴ * (Q s)ᴴ * ((Matrix.single a0 u (1 : ℂ))ᴴ * Matrix.single a0 u (1 : ℂ)) *
            (Q s * Esel C s) := by
        intro u; simp only [Matrix.mul_assoc]
      rw [Finset.sum_congr rfl (fun u _ => hu u), ← Matrix.sum_mul, ← Matrix.mul_sum, hsu,
        Matrix.mul_one, hQh, Matrix.mul_assoc, ← Matrix.mul_assoc (Q s) (Q s), hQi]
    simp only [e1, e2]
    rw [← Finset.sum_add_distrib, ← sum_Esel C]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Matrix.mul_add, ← Matrix.add_mul, hQ]
    simp only [add_sub_cancel, Matrix.one_mul]
  refine ⟨R, ?_, ?_⟩
  · let e := Fintype.equivFin ((C.Syn × Fin 2) ⊕ (C.Syn × Qb n))
    refine ⟨Fintype.card ((C.Syn × Fin 2) ⊕ (C.Syn × Qb n)), fun j => K (e.symm j), ?_,
      fun X => ?_⟩
    · rw [← hsumK]
      exact Equiv.sum_comp e.symm (fun i => (K i)ᴴ * K i)
    · show ∑ i, K i * X * (K i)ᴴ = _
      exact (Equiv.sum_comp e.symm (fun i => K i * X * (K i)ᴴ)).symm
  · intro X
    show ∑ i, K i * C.channelU U X * (K i)ᴴ = _
    rw [channelU_eq C U hC X]
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [K, Esel_sum]
    have h0 : ∀ (s : C.Syn) (u : Qb n), Matrix.single a0 u (1 : ℂ) * Q s *
        (Kop C U s * X * (Kop C U s)ᴴ) * (Matrix.single a0 u (1 : ℂ) * Q s)ᴴ = 0 := by
      intro s u
      rw [show Matrix.single a0 u (1 : ℂ) * Q s * (Kop C U s * X * (Kop C U s)ᴴ) *
          (Matrix.single a0 u (1 : ℂ) * Q s)ᴴ = Matrix.single a0 u (1 : ℂ) * (Q s * Kop C U s) *
            X * (Kop C U s)ᴴ * (Matrix.single a0 u (1 : ℂ) * Q s)ᴴ by simp only [Matrix.mul_assoc],
        hQK]
      simp
    have h1 : ∀ (s : C.Syn) (j : Fin 2), A s j * (Kop C U s * X * (Kop C U s)ᴴ) * (A s j)ᴴ =
        Lfam C U W (s, j) * X * (Lfam C U W (s, j))ᴴ := by
      intro s j
      simp only [hA, Lfam]
      rw [← hTK s]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    simp only [h0, h1, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type]

end part3

end L6S

namespace L6S

open CQAux39T CQAux39U CQAux39V L6G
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

end L6S

namespace L6S

open CQAux39T CQAux39U CQAux39V L6G
open scoped MatrixOrder ComplexOrder Kronecker

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

section part4

variable {n : ℕ} (C : StabilizerCode n) (U : QOp n)

noncomputable def gfam (k : C.Syn × Fin 2) : Matrix (Lq C.k) (Lq C.k) ℂ :=
  if k.2 = 0 then ((Real.sqrt (cs C U k.1) : ℝ) : ℂ) • 1 else 0

lemma gfam_zero (s : C.Syn) : gfam C U (s, 0) = ((Real.sqrt (cs C U s) : ℝ) : ℂ) • 1 := by
  simp [gfam]

lemma gfam_one (s : C.Syn) : gfam C U (s, 1) = 0 := by simp [gfam]

lemma sum_LL (hC : C.IsValid) (hU : U ∈ Matrix.unitaryGroup (Qb n) ℂ)
    (W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ) (hW : ∀ s, (1 - W s * (W s)ᴴ).PosSemidef) :
    ∑ k, (Lfam C U W k)ᴴ * Lfam C U W k = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Lfam, Matrix.conjTranspose_mul, Gop_herm]
  have : ∀ s, ∑ j : Fin 2, Gop C U s * (Fs C W s j)ᴴ * (Fs C W s j * Gop C U s) = Mop C U s :=
    fun s => by
      have hj : ∀ j, Gop C U s * (Fs C W s j)ᴴ * (Fs C W s j * Gop C U s) =
          Gop C U s * ((Fs C W s j)ᴴ * Fs C W s j) * Gop C U s := fun j => by
        simp only [Matrix.mul_assoc]
      rw [Finset.sum_congr rfl (fun j _ => hj j), ← Matrix.sum_mul, ← Matrix.mul_sum,
        sum_Fs C W hW s, Matrix.mul_one, Gop_mul_self]
  simp only [this]
  exact sum_Mop C U hC hU

lemma sum_gL (W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ) :
    ∑ k, (gfam C U k)ᴴ * Lfam C U W k = Hop C U W := by
  rw [Fintype.sum_prod_type]
  unfold Hop
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fin.sum_univ_two, gfam_zero, gfam_one, Lfam, Fs_zero]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.one_mul, Matrix.conjTranspose_zero,
    Matrix.zero_mul, add_zero]

lemma sum_Lg (W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ) :
    ∑ k, (Lfam C U W k)ᴴ * gfam C U k = (Hop C U W)ᴴ := by
  rw [← sum_gL, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

lemma sum_gg (hC : C.IsValid) (hU : U ∈ Matrix.unitaryGroup (Qb n) ℂ) :
    ∑ k, (gfam C U k)ᴴ * gfam C U k = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, gfam_zero, gfam_one, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.conjTranspose_zero, Matrix.zero_mul, add_zero,
    smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (cs_nonneg C U _)]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, sum_cs C U hC hU, Complex.ofReal_one, one_smul]

lemma sum_DD (hC : C.IsValid) (hU : U ∈ Matrix.unitaryGroup (Qb n) ℂ)
    (W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ) (hW : ∀ s, (1 - W s * (W s)ᴴ).PosSemidef) :
    ∑ k, (Lfam C U W k - gfam C U k)ᴴ * (Lfam C U W k - gfam C U k) =
      (2 : ℂ) • (1 : Matrix (Lq C.k) (Lq C.k) ℂ) - Hop C U W - (Hop C U W)ᴴ := by
  have e : ∀ k, (Lfam C U W k - gfam C U k)ᴴ * (Lfam C U W k - gfam C U k) =
      (Lfam C U W k)ᴴ * Lfam C U W k - (Lfam C U W k)ᴴ * gfam C U k -
        (gfam C U k)ᴴ * Lfam C U W k + (gfam C U k)ᴴ * gfam C U k := fun k => by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_LL C U hC hU W hW, sum_Lg, sum_gL, sum_gg C U hC hU, two_smul]
  abel

end part4

end L6S

namespace L6S

open CQAux39T CQAux39U CQAux39V L6G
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

section part4d

variable {n : ℕ} (C : StabilizerCode n) (U : QOp n)

theorem part4 (hC : C.IsValid) (hU : U ∈ Matrix.unitaryGroup (Qb n) ℂ)
    (W : C.Syn → Matrix (Lq C.k) (Lq C.k) ℂ) (hW : ∀ s, (1 - W s * (W s)ᴴ).PosSemidef)
    (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hPSD : (((δ - 2 : ℝ) : ℂ) • (1 : Matrix (Lq C.k) (Lq C.k) ℂ) + Hop C U W +
      (Hop C U W)ᴴ).PosSemidef)
    (Y : Matrix (Lq C.k × Lq C.k) (Lq C.k × Lq C.k) ℂ) :
    N (stab ((fun X => ∑ k, Lfam C U W k * X * (Lfam C U W k)ᴴ) - id) Y) ≤
      2 * Real.sqrt δ * N Y := by
  set L := Lfam C U W with hL
  set g := gfam C U with hg
  set Lt : C.Syn × Fin 2 → Matrix (Lq C.k × Lq C.k) (Lq C.k × Lq C.k) ℂ :=
    fun k => (1 : Matrix (Lq C.k) (Lq C.k) ℂ) ⊗ₖ L k with hLt
  set gt : C.Syn × Fin 2 → Matrix (Lq C.k × Lq C.k) (Lq C.k × Lq C.k) ℂ :=
    fun k => (1 : Matrix (Lq C.k) (Lq C.k) ℂ) ⊗ₖ g k with hgt
  set Dt : C.Syn × Fin 2 → Matrix (Lq C.k × Lq C.k) (Lq C.k × Lq C.k) ℂ :=
    fun k => Lt k - gt k with hDt
  have hΛ : (fun X => ∑ k, L k * X * (L k)ᴴ) = ∑ k, (Ad (L k) : Map (Lq C.k) (Lq C.k)) := by
    funext X; simp [Finset.sum_apply, Ad]
  have hstabΛ : stab (fun X => ∑ k, L k * X * (L k)ᴴ) Y = ∑ k, Lt k * Y * (Lt k)ᴴ := by
    rw [hΛ, stabH_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [stabH_Ad_rect]
  have hY : ∑ k, gt k * Y * (gt k)ᴴ = Y := by
    rw [Fintype.sum_prod_type]
    simp only [hgt, Fin.sum_univ_two, hg, gfam_zero, gfam_one]
    have h0 : (1 : Matrix (Lq C.k) (Lq C.k) ℂ) ⊗ₖ (0 : Matrix (Lq C.k) (Lq C.k) ℂ) = 0 := by
      ext ⟨i1, i2⟩ ⟨j1, j2⟩; simp [Matrix.kroneckerMap_apply]
    have h1 : ∀ c : ℂ, (1 : Matrix (Lq C.k) (Lq C.k) ℂ) ⊗ₖ (c • (1 : Matrix (Lq C.k) (Lq C.k) ℂ)) =
        c • (1 : Matrix (Lq C.k × Lq C.k) (Lq C.k × Lq C.k) ℂ) := fun c => by
      rw [Matrix.kronecker_smul, Matrix.one_kronecker_one]
    simp only [h0, h1, Matrix.zero_mul, Matrix.conjTranspose_zero, Matrix.mul_zero, add_zero,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (cs_nonneg C U _)]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, sum_cs C U hC hU, Complex.ofReal_one, one_smul]
  have hdiff : stab ((fun X => ∑ k, L k * X * (L k)ᴴ) - id) Y =
      ∑ k, Dt k * Y * (Lt k)ᴴ + ∑ k, gt k * Y * (Dt k)ᴴ := by
    rw [stabH_sub, hstabΛ, stabH_id']
    rw [show (∑ k, Lt k * Y * (Lt k)ᴴ) - Y = (∑ k, Lt k * Y * (Lt k)ᴴ) - ∑ k, gt k * Y * (gt k)ᴴ by
      rw [hY]]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hDt, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hLt1 : (((1 : ℝ) : ℂ) • (1 : Matrix (Lq C.k × Lq C.k) (Lq C.k × Lq C.k) ℂ) -
      ∑ k, (Lt k)ᴴ * Lt k).PosSemidef := by
    simp only [hLt, kron_ct_mul]
    rw [kron_sum]
    apply kron_psd
    rw [hL, sum_LL C U hC hU W hW, Complex.ofReal_one, one_smul, sub_self]
    exact Matrix.PosSemidef.zero
  have hgt1 : (((1 : ℝ) : ℂ) • (1 : Matrix (Lq C.k × Lq C.k) (Lq C.k × Lq C.k) ℂ) -
      ∑ k, (gt k)ᴴ * gt k).PosSemidef := by
    simp only [hgt, kron_ct_mul]
    rw [kron_sum]
    apply kron_psd
    rw [hg, sum_gg C U hC hU, Complex.ofReal_one, one_smul, sub_self]
    exact Matrix.PosSemidef.zero
  have hDt1 : (((δ : ℝ) : ℂ) • (1 : Matrix (Lq C.k × Lq C.k) (Lq C.k × Lq C.k) ℂ) -
      ∑ k, (Dt k)ᴴ * Dt k).PosSemidef := by
    simp only [hDt, hLt, hgt, kron_sub, kron_ct_mul]
    rw [kron_sum]
    apply kron_psd
    rw [hL, hg, sum_DD C U hC hU W hW]
    convert hPSD using 1
    simp only [Complex.ofReal_sub, sub_smul]
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
    abel
  rw [hdiff]
  calc N (∑ k, Dt k * Y * (Lt k)ᴴ + ∑ k, gt k * Y * (Dt k)ᴴ)
      ≤ N (∑ k, Dt k * Y * (Lt k)ᴴ) + N (∑ k, gt k * Y * (Dt k)ᴴ) := tn_add _ _
    _ ≤ Real.sqrt δ * Real.sqrt 1 * N Y + Real.sqrt 1 * Real.sqrt δ * N Y :=
        add_le_add (tn_sum_pair Dt Lt Y δ 1 hδ0 zero_le_one hDt1 hLt1)
          (tn_sum_pair gt Dt Y 1 δ zero_le_one hδ0 hgt1 hDt1)
    _ = 2 * Real.sqrt δ * N Y := by rw [Real.sqrt_one]; ring

end part4d

end L6S

open L6S L6G CQAux39T CQAux39U CQAux39V in
/-- **Lemma 6**, arXiv:2609.20537v1, p. 9, in squared form. -/
theorem solution {n : ℕ} (C : StabilizerCode n) (hC : C.IsValid)
    (U : QOp n) (hU : U ∈ Matrix.unitaryGroup (Qb n) ℂ) :
    C.optErr (C.channelU U) ^ 2 ≤ dnorm (C.complementary U ∘ (id - depol (Lq C.k))) := by
  set Dg := dnorm (C.complementary U ∘ (id - depol (Lq C.k))) with hDg
  by_cases htop : Dg = ⊤
  · rw [htop]; exact le_top
  set δ := Dg.toReal with hδdef
  have hδ0 : 0 ≤ δ := ENNReal.toReal_nonneg
  have hδ : Dg ≤ ENNReal.ofReal δ := by rw [hδdef, ENNReal.ofReal_toReal htop]
  obtain ⟨W, hW, hPSD⟩ := part2b C U hC hU δ hδ0 hδ
  obtain ⟨R, hR, hRN⟩ := part3 C U hC W hW
  have hcomp : R ∘ C.channelU U = fun X => ∑ k, Lfam C U W k * X * (Lfam C U W k)ᴴ :=
    funext hRN
  have hd : dnorm (R ∘ C.channelU U - id) ≤ ENNReal.ofReal (2 * Real.sqrt δ) := by
    rw [hcomp]
    unfold dnorm RandomDimReduction.Channel.diamond
    refine iSup₂_le fun Y hY => ?_
    apply ENNReal.ofReal_le_ofReal
    have h1 := part4 C U hC hU W hW δ hδ0 hPSD Y
    have hY' : QAlgorithms.traceNorm Y ≤ 1 := (tn_congr_inst _ _ Y).trans_le hY
    refine (tn_congr_inst _ _ _).trans_le (h1.trans ?_)
    calc 2 * Real.sqrt δ * QAlgorithms.traceNorm Y ≤ 2 * Real.sqrt δ * 1 :=
          mul_le_mul_of_nonneg_left hY' (by positivity)
      _ = 2 * Real.sqrt δ := mul_one _
  have hopt : C.optErr (C.channelU U) ≤ ENNReal.ofReal (Real.sqrt δ) := by
    unfold StabilizerCode.optErr
    refine (iInf₂_le R hR).trans ?_
    calc dnorm (R ∘ C.channelU U - id) / 2 ≤ ENNReal.ofReal (2 * Real.sqrt δ) / 2 :=
          ENNReal.div_le_div_right hd 2
      _ = ENNReal.ofReal (Real.sqrt δ) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
            ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
  calc C.optErr (C.channelU U) ^ 2 ≤ (ENNReal.ofReal (Real.sqrt δ)) ^ 2 :=
        pow_le_pow_left₀ (zero_le) hopt 2
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hδ0]
    _ = Dg := by rw [hδdef, ENNReal.ofReal_toReal htop]
