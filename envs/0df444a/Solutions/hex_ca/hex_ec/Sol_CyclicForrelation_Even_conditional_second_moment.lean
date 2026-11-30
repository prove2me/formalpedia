-- Prove2me | solution 1 for CyclicForrelation.Even.conditional_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:28:09.302538+00:00
-- url     : https://prove2.me/submissions/a7546d28-bffd-46fc-8e1f-16ca349f590f

import Theorems.hex_10.hex_2c.Thm_CyclicForrelation_Even_hadamard_mul_self
import Definitions.hex_8f.hex_4b.Def_CyclicForrelation_Even_sampling

open Matrix

namespace CyclicForrelation.Even.AuxCSM

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Path expansion of a product of matrices. -/
lemma path_prod (M : ℕ → Matrix α α ℝ) : ∀ (k : ℕ) (a b : α),
    ((List.range k).map M).prod a b =
      ∑ w : Fin (k + 1) → α, (if w 0 = a ∧ w (Fin.last k) = b then (1 : ℝ) else 0) *
        ∏ j : Fin k, M j (w j.castSucc) (w j.succ) := by
  intro k
  induction k with
  | zero =>
    intro a b
    simp only [List.range_zero, List.map_nil, List.prod_nil, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one]
    rw [← (Equiv.funUnique (Fin 1) α).symm.sum_comp]
    simp only [Matrix.one_apply, Fin.last]
    simp only [Equiv.funUnique_symm_apply, uniqueElim_const]
    rcases eq_or_ne a b with rfl | h
    · simp
    · rw [Finset.sum_eq_zero]
      · simp [h]
      · intro c _
        by_cases hc : c = a
        · subst hc; simp [h]
        · simp [hc]
  | succ k ih =>
    intro a b
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, Matrix.mul_apply]
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 2) => α)).sum_comp, Fintype.sum_prod_type_right]
    simp_rw [ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro w _
    simp only [Fin.snocEquiv_apply]
    simp only [Fin.prod_univ_castSucc]
    have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
    have hs : ∀ j : Fin k, (j.succ.castSucc : Fin (k + 2)) = j.castSucc.succ := fun j => rfl
    simp only [h0, Fin.snoc_castSucc, ← hs, Fin.snoc_last, Fin.succ_last, Fin.val_castSucc,
      Fin.val_last]
    simp only [ite_and, ite_mul, one_mul, zero_mul]
    by_cases ha : w 0 = a
    · simp only [ha, if_true]
      rw [Finset.sum_eq_single (w (Fin.last k)), Finset.sum_eq_single b]
      · simp
      · intro d _ hd; simp [hd]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · simp
    · simp [ha]

lemma snoc_succ_eq (k : ℕ) (v : Fin (k + 1) → α) (j : Fin (k + 1)) :
    Fin.snoc (α := fun _ => α) v (v 0) j.succ = v (cycleNext j) := by
  unfold Fin.snoc cycleNext
  by_cases h : j.val < k
  · have h1 : (j.succ : Fin (k + 2)).val < k + 1 := by simp; omega
    rw [dif_pos h1]
    simp only [cast_eq]
    congr 1
    apply Fin.ext; simp [Nat.mod_eq_of_lt (show j.val + 1 < k + 1 by omega)]
  · have h1 : ¬ (j.succ : Fin (k + 2)).val < k + 1 := by simp; omega
    rw [dif_neg h1]
    have hj : j.val = k := by omega
    simp only [cast_eq]
    congr 1
    apply Fin.ext; simp [hj]

lemma trace_cycle (M : ℕ → Matrix α α ℝ) (k : ℕ) (hk : 1 ≤ k) :
    trace ((List.range k).map M).prod =
      ∑ v : Fin k → α, ∏ j : Fin k, M j (v j) (v (cycleNext j)) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold Matrix.trace
  simp only [Matrix.diag_apply]
  simp_rw [path_prod]
  rw [Finset.sum_comm]
  rw [← (Fin.snocEquiv (fun _ : Fin (k + 2) => α)).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl ?_
  intro v _
  simp only [Fin.snocEquiv_apply]
  have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
  simp only [h0, Fin.snoc_castSucc, Fin.snoc_last, ite_and, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (v 0)]
  · simp only [if_true]
    rw [Finset.sum_eq_single (v 0)]
    · simp only [if_true]
      refine Finset.prod_congr rfl ?_
      intro j _
      rw [snoc_succ_eq]
    · intro d _ hd; simp [hd]
    · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

end CyclicForrelation.Even.AuxCSM

open Matrix

namespace CyclicForrelation.Even.AuxCSM

section generic
variable {α : Type} [Fintype α] [DecidableEq α]

def IsContr (M : Matrix α α ℝ) : Prop := ∀ x : α → ℝ, ∑ i, (M *ᵥ x) i ^ 2 ≤ ∑ i, x i ^ 2

omit [DecidableEq α] in
lemma IsContr.mul {M N : Matrix α α ℝ} (hM : IsContr M) (hN : IsContr N) : IsContr (M * N) := by
  intro x; rw [← Matrix.mulVec_mulVec]; exact (hM _).trans (hN x)

lemma isContr_one : IsContr (1 : Matrix α α ℝ) := by intro x; simp

lemma isContr_diagonal (d : α → ℝ) (hd : ∀ i, d i ^ 2 ≤ 1) : IsContr (diagonal d) := by
  intro x
  simp only [mulVec_diagonal]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_pow]
  nlinarith [hd i, sq_nonneg (x i)]

lemma isContr_of_orth (K : Matrix α α ℝ) (h : Kᵀ * K = 1) : IsContr K := by
  intro x
  have e1 : ∑ i, (K *ᵥ x) i ^ 2 = (K *ᵥ x) ⬝ᵥ (K *ᵥ x) := by simp [dotProduct, sq]
  have e2 : (K *ᵥ x) ⬝ᵥ (K *ᵥ x) = x ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, h, Matrix.vecMul_one]
  rw [e1, e2]
  simp [dotProduct, sq]

lemma diag_le_one (Y : Matrix α α ℝ) (hY : IsContr Y) (e : α) : Y e e ≤ 1 := by
  have h := hY (Pi.single e 1)
  rw [Matrix.mulVec_single_one] at h
  have h1 : ∑ i, (Pi.single e (1 : ℝ) : α → ℝ) i ^ 2 = 1 := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have h2 : (Y e e) ^ 2 ≤ ∑ i, (Y.col e) i ^ 2 := by
    have := Finset.single_le_sum (f := fun i => (Y.col e) i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ e)
    simpa [Matrix.col] using this
  nlinarith

lemma trace_prod_rotate (l : List (Matrix α α ℝ)) (n : ℕ) (hn : n ≤ l.length) :
    trace (l.rotate n).prod = trace l.prod := by
  rw [List.rotate_eq_drop_append_take hn, List.prod_append, Matrix.trace_mul_comm,
    ← List.prod_append, List.take_append_drop]

lemma trace_diag_mul_le (d : α → ℝ) (hd : ∀ i, 0 ≤ d i) (Y : Matrix α α ℝ) (hY : IsContr Y) :
    trace (diagonal d * Y) ≤ ∑ i, d i := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.diagonal_mul]
  apply Finset.sum_le_sum
  intro i _
  have := diag_le_one Y hY i
  nlinarith [hd i]

end generic

end CyclicForrelation.Even.AuxCSM

open Matrix

namespace CyclicForrelation.Even.AuxCSM

abbrev P2 (n : ℕ) := Cube n × Cube n

noncomputable def K2 (n : ℕ) : Matrix (P2 n) (P2 n) ℝ :=
  Matrix.of fun w w' => hadamard n w.1 w'.1 * hadamard n w.2 w'.2

def u2 (n : ℕ) : P2 n → ℝ := fun w => if w.1 = w.2 then 1 else 0

lemma signValue_mul_self (b : Bool) : signValue b * signValue b = 1 := by
  cases b <;> simp [signValue]

lemma cubeSize_pos (n : ℕ) : (0 : ℝ) < (cubeSize n : ℝ) := by
  unfold cubeSize; positivity

lemma hadamard_symm (n : ℕ) (x y : Cube n) : hadamard n x y = hadamard n y x := by
  unfold hadamard character characterBit binaryDot
  simp only [mul_comm (x _) (y _)]

lemma hadamard_mul_self' (n : ℕ) (x y : Cube n) :
    hadamard n x y * hadamard n x y = 1 / (cubeSize n : ℝ) := by
  unfold hadamard character
  have hN := cubeSize_pos n
  have hs : Real.sqrt (cubeSize n : ℝ) * Real.sqrt (cubeSize n : ℝ) = cubeSize n :=
    Real.mul_self_sqrt hN.le
  have hs0 : Real.sqrt (cubeSize n : ℝ) ≠ 0 := by positivity
  rw [div_mul_div_comm, signValue_mul_self, hs]

lemma K2_transpose (n : ℕ) : (K2 n)ᵀ = K2 n := by
  ext w w'
  simp [K2, hadamard_symm n w.1 w'.1, hadamard_symm n w.2 w'.2]

lemma H_entry (n : ℕ) (a c : Cube n) :
    ∑ b, hadamard n a b * hadamard n b c = if a = c then 1 else 0 := by
  have e := congrFun (congrFun (CyclicForrelation.Even.hadamard_mul_self n) a) c
  rw [Matrix.mul_apply] at e
  rw [e, Matrix.one_apply]

lemma K2_mul_self (n : ℕ) : K2 n * K2 n = 1 := by
  ext ⟨a, a'⟩ ⟨c, c'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [K2, Matrix.of_apply]
  have : ∀ b b' : Cube n, hadamard n a b * hadamard n a' b' * (hadamard n b c * hadamard n b' c')
      = (hadamard n a b * hadamard n b c) * (hadamard n a' b' * hadamard n b' c') := by
    intro b b'; ring
  simp only [this]
  rw [← Finset.sum_mul_sum, H_entry, H_entry, Matrix.one_apply]
  by_cases h1 : a = c <;> by_cases h2 : a' = c' <;> simp [h1, h2, Prod.mk.injEq]

lemma K2_mulVec_u (n : ℕ) : K2 n *ᵥ u2 n = u2 n := by
  funext ⟨b, b'⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, K2, Matrix.of_apply, u2]
  simp only [mul_ite, mul_one, mul_zero]
  have : ∀ x : Cube n, (∑ y : Cube n, if x = y then hadamard n b x * hadamard n b' y else 0)
      = hadamard n b x * hadamard n x b' := by
    intro x; rw [Finset.sum_ite_eq]; simp [hadamard_symm n b' x]
  simp only [this, H_entry]

lemma K2_contr (n : ℕ) : IsContr (K2 n) := by
  apply isContr_of_orth
  rw [K2_transpose, K2_mul_self]

lemma sum_u2 (n : ℕ) : ∑ w : P2 n, u2 n w = (cubeSize n : ℝ) := by
  simp only [u2, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ]
  simp [cubeSize, ZMod.card]

/-- D_u K D_u is the rank-one matrix (1/N) u uᵀ. -/
lemma DKD (n : ℕ) : diagonal (u2 n) * K2 n * diagonal (u2 n) =
    (1 / (cubeSize n : ℝ)) • vecMulVec (u2 n) (u2 n) := by
  ext ⟨a, a'⟩ ⟨c, c'⟩
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, K2, Matrix.of_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, u2, smul_eq_mul]
  by_cases h1 : a = a' <;> by_cases h2 : c = c' <;> simp [h1, h2, hadamard_mul_self']

end CyclicForrelation.Even.AuxCSM

open Matrix

namespace CyclicForrelation.Even.AuxCSM

def V2 {n k : ℕ} (f : OracleTuple n k) (S : Finset (Fin k)) (j : Fin k) : P2 n → ℝ :=
  fun w => if j ∈ S then u2 n w else signValue (f j w.1) * signValue (f j w.2)

noncomputable def Mfin {n k : ℕ} (f : OracleTuple n k) (S : Finset (Fin k)) (j : Fin k) :
    Matrix (P2 n) (P2 n) ℝ := diagonal (V2 f S j) * K2 n

noncomputable def Mfam {n k : ℕ} (f : OracleTuple n k) (S : Finset (Fin k)) :
    ℕ → Matrix (P2 n) (P2 n) ℝ := fun i => if h : i < k then Mfin f S ⟨i, h⟩ else 1

variable {n k : ℕ} (f : OracleTuple n k) (S : Finset (Fin k))

lemma signValue_sq (b : Bool) : signValue b ^ 2 = 1 := by cases b <;> simp [signValue]

lemma V2_sq_le (j : Fin k) (w : P2 n) : V2 f S j w ^ 2 ≤ 1 := by
  unfold V2 u2
  split_ifs <;> simp [mul_pow, signValue_sq]

lemma V2_mul_u (j : Fin k) (w : P2 n) : V2 f S j w * u2 n w = u2 n w := by
  unfold V2 u2
  by_cases h : w.1 = w.2
  · split_ifs <;> simp_all [signValue_mul_self]
  · simp [h]

lemma Mfam_contr (i : ℕ) : IsContr (Mfam f S i) := by
  unfold Mfam
  split_ifs
  · exact (isContr_diagonal _ (V2_sq_le f S _)).mul (K2_contr n)
  · exact isContr_one

lemma Mfam_fix (i : ℕ) : Mfam f S i *ᵥ u2 n = u2 n := by
  unfold Mfam
  split_ifs
  · unfold Mfin
    rw [← Matrix.mulVec_mulVec, K2_mulVec_u]
    funext w
    rw [mulVec_diagonal]
    exact V2_mul_u f S _ w
  · simp

lemma listprod_contr (l : List ℕ) : IsContr ((l.map (Mfam f S)).prod) := by
  induction l with
  | nil => simpa using (isContr_one (α := P2 n))
  | cons a l ih => simpa using (Mfam_contr f S a).mul ih

lemma listprod_fix (l : List ℕ) : (l.map (Mfam f S)).prod *ᵥ u2 n = u2 n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih, Mfam_fix]

omit f S in
lemma rotate_head (hk : 2 ≤ k) (v : Fin k) :
    ∃ rest : List ℕ, (List.range k).rotate v = v.val :: ((v.val + 1) % k) :: rest := by
  set R := (List.range k).rotate v with hR
  have hlen : R.length = k := by rw [hR, List.length_rotate, List.length_range]
  have h0 : 0 < R.length := by omega
  have h1 : 1 < R.length := by omega
  refine ⟨R.drop 2, ?_⟩
  have e0 := List.drop_eq_getElem_cons h0
  have e1 := List.drop_eq_getElem_cons h1
  simp only [List.drop_zero] at e0
  rw [e0, e1]
  have g0 : R[0] = v.val := by
    simp [hR, List.getElem_rotate, Nat.mod_eq_of_lt v.isLt]
  have g1 : R[1] = (v.val + 1) % k := by
    simp [hR, List.getElem_rotate, add_comm]
  rw [g0, g1]
  rfl

lemma Mfam_fin (j : Fin k) : Mfam f S j.val = Mfin f S j := by
  unfold Mfam; rw [dif_pos j.isLt]

lemma Mfam_next (j : Fin k) : Mfam f S ((j.val + 1) % k) = Mfin f S (cycleNext j) := by
  rw [← Mfam_fin]; rfl

lemma trace_rot (hk : 2 ≤ k) (v : Fin k) :
    ∃ Z : Matrix (P2 n) (P2 n) ℝ, IsContr Z ∧ Z *ᵥ u2 n = u2 n ∧
      trace ((List.range k).map (Mfam f S)).prod =
        trace (Mfin f S v * (Mfin f S (cycleNext v) * Z)) := by
  obtain ⟨rest, hrest⟩ := rotate_head hk v
  refine ⟨(rest.map (Mfam f S)).prod, listprod_contr f S rest, listprod_fix f S rest, ?_⟩
  have hl : v.val ≤ ((List.range k).map (Mfam f S)).length := by
    simpa using v.isLt.le
  rw [← trace_prod_rotate _ v.val hl, ← List.map_rotate, hrest]
  simp only [List.map_cons, List.prod_cons, Mfam_fin, Mfam_next]

lemma trace_le (hk : 2 ≤ k) (hS : S.Nonempty) :
    trace ((List.range k).map (Mfam f S)).prod ≤ (cubeSize n : ℝ) := by
  obtain ⟨v, hv⟩ := hS
  obtain ⟨Z, hZ, -, he⟩ := trace_rot f S hk v
  rw [he]
  have hV : V2 f S v = u2 n := by funext w; simp [V2, hv]
  unfold Mfin
  rw [hV, Matrix.mul_assoc, ← sum_u2 n]
  apply trace_diag_mul_le
  · intro w; unfold u2; split_ifs <;> norm_num
  · exact (K2_contr n).mul (((isContr_diagonal _ (V2_sq_le f S _)).mul (K2_contr n)).mul hZ)

lemma trace_eq (hk : 2 ≤ k) (j : Fin k) (hj : j ∈ S) (hj' : cycleNext j ∈ S) :
    trace ((List.range k).map (Mfam f S)).prod = 1 := by
  obtain ⟨Z, -, hZu, he⟩ := trace_rot f S hk j
  rw [he]
  have hV : V2 f S j = u2 n := by funext w; simp [V2, hj]
  have hV' : V2 f S (cycleNext j) = u2 n := by funext w; simp [V2, hj']
  unfold Mfin
  rw [hV, hV']
  have : diagonal (u2 n) * K2 n * (diagonal (u2 n) * K2 n * Z) =
      (diagonal (u2 n) * K2 n * diagonal (u2 n)) * (K2 n * Z) := by
    simp only [Matrix.mul_assoc]
  rw [this, DKD, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm, Matrix.mul_vecMulVec,
    Matrix.trace_vecMulVec, ← Matrix.mulVec_mulVec, hZu, K2_mulVec_u]
  have hu : u2 n ⬝ᵥ u2 n = (cubeSize n : ℝ) := by
    rw [← sum_u2 n]
    simp only [dotProduct]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    unfold u2; split_ifs <;> norm_num
  rw [hu, smul_eq_mul]
  have := cubeSize_pos n
  field_simp

end CyclicForrelation.Even.AuxCSM

open Matrix

namespace CyclicForrelation.Even.AuxCSM

def chi (d : ZMod 2) : ℝ := signValue (decide (d = 1))

lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have hc : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl <;>
    simp [chi, signValue, h01, h11]

lemma chi_sum {ι : Type} (s : Finset ι) (d : ι → ZMod 2) :
    chi (∑ i ∈ s, d i) = ∏ i ∈ s, chi (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi, signValue]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

lemma N_HH (n : ℕ) (a b a' b' : Cube n) :
    (cubeSize n : ℝ) * (hadamard n a b * hadamard n a' b') =
      chi (binaryDot a b) * chi (binaryDot a' b') := by
  unfold hadamard character characterBit chi
  have hN := cubeSize_pos n
  have hs : Real.sqrt (cubeSize n : ℝ) ^ 2 = cubeSize n := Real.sq_sqrt hN.le
  have hs0 : Real.sqrt (cubeSize n : ℝ) ≠ 0 := by positivity
  field_simp
  rw [hs]; ring

variable {n k : ℕ} (f : OracleTuple n k) (S : Finset (Fin k))

lemma kernel_pair (z z' : Fin k → Cube n) :
    (if ∀ j ∈ S, z j = z' j then (1 : ℝ) else 0) * (cycleKernel f z * cycleKernel f z') =
      (cubeSize n : ℝ) ^ k *
        ∏ j, Mfin f S j (z j, z' j) (z (cycleNext j), z' (cycleNext j)) := by
  unfold Mfin cycleKernel
  simp only [Matrix.diagonal_mul, K2, Matrix.of_apply]
  rw [Finset.prod_mul_distrib]
  have e2 : (cubeSize n : ℝ) ^ k * ∏ j, (hadamard n (z j) (z (cycleNext j)) *
      hadamard n (z' j) (z' (cycleNext j))) =
      signValue (decide ((∑ j, binaryDot (z j) (z (cycleNext j))) = 1)) *
        signValue (decide ((∑ j, binaryDot (z' j) (z' (cycleNext j))) = 1)) := by
    have h1 := chi_sum Finset.univ (fun j => binaryDot (z j) (z (cycleNext j)))
    have h2 := chi_sum Finset.univ (fun j => binaryDot (z' j) (z' (cycleNext j)))
    unfold chi at h1 h2
    rw [h1, h2, ← Finset.prod_mul_distrib]
    rw [show (cubeSize n : ℝ) ^ k = ∏ _j : Fin k, (cubeSize n : ℝ) by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [N_HH]; rfl
  have e1 : (if ∀ j ∈ S, z j = z' j then (1 : ℝ) else 0) *
      ((∏ j, signValue (f j (z j))) * (∏ j, signValue (f j (z' j)))) =
      ∏ j, V2 f S j (z j, z' j) := by
    by_cases h : ∀ j ∈ S, z j = z' j
    · rw [if_pos h, one_mul, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      unfold V2 u2
      by_cases hj : j ∈ S
      · simp only [hj, if_true, h j hj, signValue_mul_self]
      · simp [hj]
    · rw [if_neg h, zero_mul]
      push Not at h
      obtain ⟨j, hj, hne⟩ := h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [V2, u2, hj, hne]
  linear_combination
    (signValue (decide ((∑ j, binaryDot (z j) (z (cycleNext j))) = 1)) *
      signValue (decide ((∑ j, binaryDot (z' j) (z' (cycleNext j))) = 1))) * e1 -
    (∏ j, V2 f S j (z j, z' j)) * e2

lemma pair_sum_eq_trace (hk : 1 ≤ k) :
    ∑ z : Fin k → Cube n, ∑ z' : Fin k → Cube n,
      (if ∀ j ∈ S, z j = z' j then (1 : ℝ) else 0) * (cycleKernel f z * cycleKernel f z') =
      (cubeSize n : ℝ) ^ k * trace ((List.range k).map (Mfam f S)).prod := by
  simp_rw [kernel_pair]
  rw [trace_cycle _ k hk]
  simp only [← Finset.mul_sum]
  congr 1
  rw [← Fintype.sum_prod_type',
    ← (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Cube n) (fun _ => Cube n)).sum_comp]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Mfam_fin]
  rfl

end CyclicForrelation.Even.AuxCSM

open Matrix

namespace CyclicForrelation.Even.AuxCSM

variable {n k : ℕ} (f : OracleTuple n k) (S : Finset (Fin k))

lemma sq_sum_eq :
    ∑ x : ({j // j ∈ S} → Cube n),
      (∑ y : ({j // j ∉ S} → Cube n),
        cycleKernel f (fun j => if hj : j ∈ S then x ⟨j, hj⟩ else y ⟨j, hj⟩)) ^ 2 =
    ∑ z : Fin k → Cube n, ∑ z' : Fin k → Cube n,
      (if ∀ j ∈ S, z j = z' j then (1 : ℝ) else 0) * (cycleKernel f z * cycleKernel f z') := by
  set e := Equiv.piEquivPiSubtypeProd (fun j : Fin k => j ∈ S) (fun _ => Cube n) with he
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl (fun y' _ => ?_)
    rw [if_pos]
    · simp only [one_mul]; rfl
    · intro j hj; simp [he, hj]
  · intro x' _ hx'
    apply Finset.sum_eq_zero
    intro y' _
    rw [if_neg, zero_mul]
    intro h
    apply hx'
    funext ⟨j, hj⟩
    have := h j hj
    simp [he, hj] at this
    exact this.symm
  · simp

lemma card_S : (Fintype.card ({j // j ∈ S} → Cube n) : ℝ) = (cubeSize n : ℝ) ^ S.card := by
  rw [Fintype.card_fun, Fintype.card_coe]
  simp [cubeSize, ZMod.card]

lemma card_prod :
    (Fintype.card ({j // j ∈ S} → Cube n) : ℝ) * (Fintype.card ({j // j ∉ S} → Cube n) : ℝ) =
      (cubeSize n : ℝ) ^ k := by
  have h := Fintype.card_congr (Equiv.piEquivPiSubtypeProd (fun j : Fin k => j ∈ S) (fun _ => Cube n))
  rw [Fintype.card_prod] at h
  rw [← Nat.cast_mul, ← h]
  simp [cubeSize, ZMod.card]

lemma csm_eq (hk : 1 ≤ k) :
    conditionalSecondMoment f S =
      trace ((List.range k).map (Mfam f S)).prod * (cubeSize n : ℝ) ^ S.card /
        (cubeSize n : ℝ) ^ k := by
  unfold conditionalSecondMoment conditionalKernel
  have hsum := sq_sum_eq f S
  rw [pair_sum_eq_trace f S hk] at hsum
  simp only [div_pow]
  rw [← Finset.sum_div, hsum]
  have hc := card_prod (n := n) S
  rw [card_S] at hc ⊢
  have hN := cubeSize_pos n
  have hNk : (0 : ℝ) < (cubeSize n : ℝ) ^ k := pow_pos hN k
  have hNr : (0 : ℝ) < (cubeSize n : ℝ) ^ S.card := pow_pos hN _
  have hCy : (0 : ℝ) < (Fintype.card ({j // j ∉ S} → Cube n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  field_simp
  rw [← hc]
  ring

end CyclicForrelation.Even.AuxCSM

open CyclicForrelation.Even CyclicForrelation.Even.AuxCSM in
theorem solution (n k : ℕ) (hk : 4 ≤ k) (heven : Even k)
    (f : OracleTuple n k) (S : Finset (Fin k)) (hS : S.Nonempty) :
    (CycleIndependent S → conditionalSecondMoment f S ≤
      (cubeSize n : ℝ) ^ ((S.card : ℝ) - (k : ℝ) + 1)) ∧
    (¬ CycleIndependent S → conditionalSecondMoment f S =
      (cubeSize n : ℝ) ^ ((S.card : ℝ) - (k : ℝ))) := by
  have hN := cubeSize_pos n
  have hNk : (0 : ℝ) < (cubeSize n : ℝ) ^ k := pow_pos hN k
  have hNr : (0 : ℝ) < (cubeSize n : ℝ) ^ S.card := pow_pos hN _
  rw [csm_eq f S (by omega)]
  constructor
  · intro _
    have ht := trace_le f S (by omega) hS
    rw [Real.rpow_add hN, Real.rpow_sub hN, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_one]
    rw [div_le_iff₀ hNk, div_mul_eq_mul_div, div_mul_cancel₀ _ hNk.ne']
    nlinarith
  · intro hind
    unfold CycleIndependent at hind
    push Not at hind
    obtain ⟨j, hj, hj'⟩ := hind
    rw [trace_eq f S (by omega) j hj hj', Real.rpow_sub hN, Real.rpow_natCast, Real.rpow_natCast,
      one_mul]
