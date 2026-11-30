-- Prove2me | solution 1 for AgnosticTNS.proposition_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:47:44.527655+00:00
-- url     : https://prove2.me/submissions/c7407e61-db0e-4606-a064-f62306b53ca2

import Mathlib
import Definitions.hex_e0.hex_e7.Def_AgnosticTNS_expVal
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_7e.hex_77.Def_AgnosticTNS_embedOp
import Definitions.hex_0e.hex_35.Def_AgnosticTNS_zeroProj
import Definitions.hex_1a.hex_ba.Def_AgnosticTNS_ptrace
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid
import Definitions.hex_2b.hex_c8.Def_AgnosticTNS_Run_Kupto
import Definitions.hex_6d.hex_d8.Def_AgnosticTNS_Run_Ucomp
import Definitions.hex_85.hex_27.Def_AgnosticTNS_OPT
import Definitions.hex_76.hex_66.Def_AgnosticTNS_Run_IsAccurate
import Definitions.hex_4e.hex_1b.Def_AgnosticTNS_Run_psiHat
import Definitions.hex_1c.hex_19.Def_AgnosticTNS_pP
import Definitions.hex_d8.hex_ca.Def_AgnosticTNS_LambdaP
import Definitions.hex_91.hex_0c.Def_AgnosticTNS_gammaP
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Theorems.hex_77.hex_96.Thm_AgnosticTNS_corollary_3_3
import Theorems.hex_4b.hex_31.Thm_AgnosticTNS_lemma_3_4
open Matrix
open scoped ComplexOrder MatrixOrder

namespace AgnosticTNS.P35

set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def NN (v : ι → ℂ) : ℝ := ∑ x, ‖v x‖ ^ 2

lemma expVal_mulVec (X A : Matrix ι ι ℂ) (v : ι → ℂ) :
    expVal X (A *ᵥ v) = expVal (Aᴴ * X * A) v := by
  unfold expVal
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma NN_eq (v : ι → ℂ) : NN v = expVal 1 v := by
  unfold NN expVal
  rw [Matrix.one_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  norm_cast

lemma NN_nonneg (v : ι → ℂ) : 0 ≤ NN v := Finset.sum_nonneg fun _ _ => by positivity

lemma expVal_add (X Y : Matrix ι ι ℂ) (v : ι → ℂ) : expVal (X + Y) v = expVal X v + expVal Y v := by
  unfold expVal; rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma expVal_sub (X Y : Matrix ι ι ℂ) (v : ι → ℂ) : expVal (X - Y) v = expVal X v - expVal Y v := by
  unfold expVal; rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

lemma expVal_diag (f : ι → ℝ) (w : ι → ℂ) :
    expVal (Matrix.diagonal fun i => (f i : ℂ)) w = ∑ i, f i * ‖w i‖ ^ 2 := by
  unfold expVal
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, Complex.conj_mul']
  norm_cast

lemma herm_quad (X : Matrix ι ι ℂ) (hX : X.IsHermitian) (v : ι → ℂ) :
    expVal X v = ∑ i, hX.eigenvalues i *
      ‖(star (hX.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) i‖ ^ 2 ∧
    NN (star (hX.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) = NN v := by
  set U : Matrix ι ι ℂ := (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  have hspec : X = U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hX.spectral_theorem]
    rfl
  have h1 : U * star U = 1 := Unitary.coe_mul_star_self _
  constructor
  · rw [← expVal_diag, expVal_mulVec, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose,
      ← Matrix.star_eq_conjTranspose, ← hspec]
  · rw [NN_eq, NN_eq, expVal_mulVec, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose,
      Matrix.mul_one, ← Matrix.star_eq_conjTranspose, h1]

lemma psd_quad_le (Y : Matrix ι ι ℂ) (hY : Y.PosSemidef) (v : ι → ℂ) :
    expVal Y v ≤ NN v * Y.trace.re := by
  obtain ⟨h1, h2⟩ := herm_quad Y hY.1 v
  have htr : Y.trace.re = ∑ i, hY.1.eigenvalues i := by
    rw [hY.1.trace_eq_sum_eigenvalues]; simp
  rw [h1, ← h2, htr, mul_comm, NN, Finset.sum_mul_sum]
  apply Finset.sum_le_sum; intro i _
  have hle : ‖(star (hY.1.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) i‖ ^ 2 ≤
      ∑ j, ‖(star (hY.1.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖(star (hY.1.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) j‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  calc hY.1.eigenvalues i * ‖(star (hY.1.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) i‖ ^ 2
      ≤ hY.1.eigenvalues i * ∑ j, ‖(star (hY.1.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hle (hY.eigenvalues_nonneg i)
    _ = _ := by rw [Finset.mul_sum]

lemma traceNorm_eq (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    WildeQIT.traceNorm X = ∑ i, |hX.eigenvalues i| := by
  set U : Matrix ι ι ℂ := (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  have hspec : X = U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hX.spectral_theorem]
    rfl
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have conj_mul : ∀ d e : ι → ℂ, (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal e * star U) =
      U * Matrix.diagonal (fun i => d i * e i) * star U := by
    intro d e
    have : U * Matrix.diagonal d * star U * (U * Matrix.diagonal e * star U) =
        U * Matrix.diagonal d * (star U * U) * Matrix.diagonal e * star U := by
      simp only [Matrix.mul_assoc]
    rw [this, hU, Matrix.mul_one, Matrix.mul_assoc U (Matrix.diagonal d), Matrix.diagonal_mul_diagonal]
  have trace_conj : ∀ d : ι → ℂ, Matrix.trace (U * Matrix.diagonal d * star U) = ∑ i, d i := by
    intro d; rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
  set B : Matrix ι ι ℂ := U * Matrix.diagonal (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) * star U
  have hB : 0 ≤ B := by
    rw [Matrix.nonneg_iff_posSemidef]
    have := (Matrix.PosSemidef.diagonal (R := ℂ) (n := ι)
      (d := fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) (fun i => by
        simp only [Pi.zero_apply]; exact_mod_cast abs_nonneg _)).mul_mul_conjTranspose_same U
    simpa [B, Matrix.star_eq_conjTranspose] using this
  have hBB : B * B = Xᴴ * X := by
    have e1 : Xᴴ * X = (U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U) *
        (U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U) := by
      rw [hX.eq, ← hspec]
    rw [e1, conj_mul, conj_mul]
    have : (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ) * ((|hX.eigenvalues i| : ℝ) : ℂ)) =
        fun i => ((hX.eigenvalues i : ℝ) : ℂ) * ((hX.eigenvalues i : ℝ) : ℂ) := by
      funext i; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, abs_mul_abs_self]
    rw [this]
  unfold WildeQIT.traceNorm
  rw [CFC.sqrt_unique hBB hB, trace_conj]
  simp [Complex.ofReal_re]

lemma herm_abs_le (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (v : ι → ℂ) :
    |expVal A v| ≤ WildeQIT.traceNorm A * NN v := by
  obtain ⟨h1, h2⟩ := herm_quad A hA v
  rw [h1, traceNorm_eq A hA, ← h2, NN, Finset.sum_mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (pow_two_nonneg ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) i‖)]
  have hle : ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) i‖ ^ 2 ≤
      ∑ j, ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) j‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  calc |hA.eigenvalues i| * ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) i‖ ^ 2
      ≤ |hA.eigenvalues i| * ∑ j, ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

end AgnosticTNS.P35

open Matrix
open scoped ComplexOrder Kronecker

namespace AgnosticTNS.P35

set_option linter.unusedSectionVars false
variable {n d : ℕ}

abbrev ex (d : ℕ) (A : Finset (Fin n)) :
    (Fin n → Fin d) ≃ (↥A → Fin d) × ({i // i ∉ A} → Fin d) :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ A) (fun _ => Fin d)

lemma ex_symm_mem (A : Finset (Fin n)) (a : ↥A → Fin d) (b : {i // i ∉ A} → Fin d) (i : Fin n)
    (h : i ∈ A) : (ex d A).symm (a, b) i = a ⟨i, h⟩ := by
  simp [ex, Equiv.piEquivPiSubtypeProd, h]

lemma ex_symm_nmem (A : Finset (Fin n)) (a : ↥A → Fin d) (b : {i // i ∉ A} → Fin d) (i : Fin n)
    (h : i ∉ A) : (ex d A).symm (a, b) i = b ⟨i, h⟩ := by
  simp [ex, Equiv.piEquivPiSubtypeProd, h]

lemma embed_sub (A : Finset (Fin n)) (X : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) :
    (embedOp A X).submatrix (ex d A).symm (ex d A).symm = X ⊗ₖ (1 : Matrix _ _ ℂ) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [submatrix_apply, embedOp, of_apply, kronecker_apply, one_apply]
  have h1 : (fun x : ↥A => (ex d A).symm (a, b) x.1) = a := by
    funext x; exact ex_symm_mem A a b x.1 x.2
  have h2 : (fun x : ↥A => (ex d A).symm (a', b') x.1) = a' := by
    funext x; exact ex_symm_mem A a' b' x.1 x.2
  rw [h1, h2]
  by_cases hb : b = b'
  · subst hb
    rw [if_pos (fun i hi => by rw [ex_symm_nmem A a b i hi, ex_symm_nmem A a' b i hi]), if_pos rfl,
      mul_one]
  · rw [if_neg hb, mul_zero, if_neg]
    intro h; apply hb; funext j
    have := h j.1 j.2
    rwa [ex_symm_nmem A a b j.1 j.2, ex_symm_nmem A a' b' j.1 j.2] at this

lemma embed_eq (A : Finset (Fin n)) (X : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) :
    embedOp A X = (X ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix (ex d A) (ex d A) := by
  rw [← embed_sub, submatrix_submatrix]; simp

lemma embed_mul (A : Finset (Fin n)) (X Y : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) :
    embedOp A (X * Y) = embedOp A X * embedOp A Y := by
  rw [embed_eq, embed_eq, embed_eq, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]

lemma embed_one (A : Finset (Fin n)) :
    embedOp A (1 : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) = 1 := by
  rw [embed_eq, one_kronecker_one]; simp

lemma embed_conjTranspose (A : Finset (Fin n)) (X : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) :
    (embedOp A X)ᴴ = embedOp A Xᴴ := by
  rw [embed_eq, embed_eq, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

lemma zeroProj_herm (Q : Finset (Fin n)) : (zeroProj (d := d) Q)ᴴ = zeroProj Q := by
  unfold zeroProj; rw [diagonal_conjTranspose]; congr 1; funext x
  by_cases h : ∀ q ∈ Q, (x q : ℕ) = 0 <;> simp [h]

lemma zeroProj_mul (Q Q' : Finset (Fin n)) :
    zeroProj (d := d) Q * zeroProj Q' = zeroProj (Q ∪ Q') := by
  unfold zeroProj; rw [diagonal_mul_diagonal]; congr 1; funext x
  by_cases h1 : ∀ q ∈ Q, (x q : ℕ) = 0 <;> by_cases h2 : ∀ q ∈ Q', (x q : ℕ) = 0
  · rw [if_pos h1, if_pos h2, if_pos, mul_one]
    intro q hq; rcases Finset.mem_union.1 hq with h | h; exacts [h1 q h, h2 q h]
  · rw [if_neg h2, mul_zero, if_neg]; intro h; exact h2 fun q hq => h q (Finset.mem_union_right _ hq)
  · rw [if_neg h1, zero_mul, if_neg]; intro h; exact h1 fun q hq => h q (Finset.mem_union_left _ hq)
  · rw [if_neg h1, zero_mul, if_neg]; intro h; exact h1 fun q hq => h q (Finset.mem_union_left _ hq)

lemma zeroProj_idem (Q : Finset (Fin n)) : zeroProj (d := d) Q * zeroProj Q = zeroProj Q := by
  rw [zeroProj_mul, Finset.union_self]

lemma embed_comm_zero (A Q : Finset (Fin n)) (hAQ : Disjoint A Q)
    (X : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) :
    embedOp A X * zeroProj Q = zeroProj Q * embedOp A X := by
  unfold zeroProj
  ext x y
  rw [mul_diagonal, diagonal_mul]
  simp only [embedOp, of_apply]
  by_cases h : ∀ i, i ∉ A → x i = y i
  · rw [if_pos h]
    have : (∀ q ∈ Q, (y q : ℕ) = 0) ↔ (∀ q ∈ Q, (x q : ℕ) = 0) := by
      constructor <;> intro hq q hqQ
      · rw [h q (Finset.disjoint_right.1 hAQ hqQ)]; exact hq q hqQ
      · rw [← h q (Finset.disjoint_right.1 hAQ hqQ)]; exact hq q hqQ
    by_cases hx : ∀ q ∈ Q, (x q : ℕ) = 0
    · rw [if_pos (this.2 hx), if_pos hx]; ring
    · rw [if_neg (fun hy => hx (this.1 hy)), if_neg hx]; ring
  · rw [if_neg h]; ring

lemma embed_zero_eq (M R : Finset (Fin n)) :
    embedOp M (Matrix.diagonal fun y : ↥M → Fin d =>
      if ∀ q : ↥M, q.1 ∉ R → (y q : ℕ) = 0 then (1 : ℂ) else 0) = zeroProj (M \ R) := by
  ext x y
  simp only [embedOp, zeroProj, of_apply, diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos (fun _ _ => rfl), if_pos rfl, if_pos rfl]
    congr 1
    apply propext; constructor
    · intro h q hq; exact h ⟨q, (Finset.mem_sdiff.1 hq).1⟩ (Finset.mem_sdiff.1 hq).2
    · intro h q hq; exact h q.1 (Finset.mem_sdiff.2 ⟨q.2, hq⟩)
  · rw [if_neg hxy]
    by_cases h : ∀ i, i ∉ M → x i = y i
    · rw [if_pos h, if_neg]
      intro he; apply hxy; funext i
      by_cases hi : i ∈ M
      · exact congrFun he ⟨i, hi⟩
      · exact h i hi
    · rw [if_neg h]

lemma ptrace_eq (A : Finset (Fin n)) (X : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    ptrace A X = WildeQIT.partialTraceRight (X.submatrix (ex d A).symm (ex d A).symm) := by
  ext a b
  simp only [ptrace, of_apply, WildeQIT.partialTraceRight, submatrix_apply]
  have key : ∀ x y : Fin n → Fin d,
      ((∀ i : ↥A, x i = a i) ∧ (∀ i : ↥A, y i = b i) ∧ (∀ i, i ∉ A → x i = y i)) ↔
      ((ex d A x).1 = a ∧ (ex d A y).1 = b ∧ (ex d A x).2 = (ex d A y).2) := by
    intro x y
    simp only [ex, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_mk, funext_iff, Subtype.forall]
  simp_rw [key]
  rw [← (ex d A).symm.sum_comp]
  simp_rw [← (ex d A).symm.sum_comp, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; rw [if_neg]; tauto
      · simp
    · intro b' _ hb'; apply Finset.sum_eq_zero; intro k' _; rw [if_neg]; tauto
    · simp
  · intro a' _ ha'; apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro b' _
    apply Finset.sum_eq_zero; intro k' _; rw [if_neg]; tauto
  · simp

end AgnosticTNS.P35

open Matrix

namespace AgnosticTNS.P35

set_option linter.unusedSectionVars false

section lists
variable {L : ℕ}

lemma filter_split (l : List (Fin L)) (hl : l.Pairwise (· < ·)) (t : ℕ) (c : Fin L → Prop)
    [DecidablePred c] :
    l.filter (fun j => decide (j.val < t + 1 ∧ c j)) =
      l.filter (fun j => decide (j.val < t ∧ c j)) ++ l.filter (fun j => decide (j.val = t ∧ c j)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    have ih := ih hl.2
    simp only [List.filter_cons, decide_eq_true_eq]
    rcases lt_trichotomy a.val t with h1 | h1 | h1
    · have h2 : a.val < t + 1 := by omega
      have h3 : a.val ≠ t := by omega
      by_cases hc : c a
      · rw [if_pos ⟨h2, hc⟩, if_pos ⟨h1, hc⟩, if_neg (fun h => h3 h.1), ih, List.cons_append]
      · rw [if_neg (fun h => hc h.2), if_neg (fun h => hc h.2), if_neg (fun h => hc h.2), ih]
    · have hnil : l.filter (fun j => decide (j.val < t ∧ c j)) = [] := by
        rw [List.filter_eq_nil_iff]; intro b hb
        have := hl.1 b hb
        have : t < b.val := by rw [← h1]; exact this
        simp; omega
      have h2 : a.val < t + 1 := by omega
      by_cases hc : c a
      · rw [if_pos ⟨h2, hc⟩, if_neg (fun h => by omega), if_pos ⟨h1, hc⟩, ih, hnil]; simp
      · rw [if_neg (fun h => hc h.2), if_neg (fun h => hc h.2), if_neg (fun h => hc h.2), ih]
    · have h2 : ¬ a.val < t + 1 := by omega
      have h3 : ¬ a.val < t := by omega
      have h4 : a.val ≠ t := by omega
      rw [if_neg (fun h => h2 h.1), if_neg (fun h => h3 h.1), if_neg (fun h => h4 h.1), ih]

lemma filter_eq_single (i : Fin L) (c : Fin L → Prop) [DecidablePred c] :
    (List.finRange L).filter (fun j => decide (j.val = i.val ∧ c j)) = if c i then [i] else [] := by
  by_cases hc : c i
  · rw [if_pos hc]
    have : (List.finRange L).filter (fun j => decide (j.val = i.val ∧ c j)) =
        (List.finRange L).filter (· = i) := by
      apply List.filter_congr; intro j _
      by_cases hj : j = i
      · subst hj; simp [hc]
      · have : j.val ≠ i.val := fun h => hj (Fin.ext h)
        simp [this, hj]
    rw [this, List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange L) (List.mem_finRange i)]
    rfl
  · rw [if_neg hc, List.filter_eq_nil_iff]
    intro j _ h
    simp only [decide_eq_true_eq] at h
    have : j = i := Fin.ext h.1
    exact hc (this ▸ h.2)

lemma foldl_filter_succ {β : Type*} (c : Fin L → Prop) [DecidablePred c] (f : β → Fin L → β)
    (b : β) (i : Fin L) :
    ((List.finRange L).filter fun j => decide (j.val < i.val + 1 ∧ c j)).foldl f b =
      if c i then f (((List.finRange L).filter fun j => decide (j.val < i.val ∧ c j)).foldl f b) i
      else ((List.finRange L).filter fun j => decide (j.val < i.val ∧ c j)).foldl f b := by
  rw [filter_split _ (List.pairwise_lt_finRange L), filter_eq_single, List.foldl_append]
  split_ifs <;> simp

lemma foldl_filter_big {β : Type*} (c : Fin L → Prop) [DecidablePred c] (f : β → Fin L → β)
    (b : β) (t : ℕ) (ht : L ≤ t) :
    ((List.finRange L).filter fun j => decide (j.val < t ∧ c j)).foldl f b =
      ((List.finRange L).filter fun j => decide (c j)).foldl f b := by
  congr 1; apply List.filter_congr; intro j _
  have : j.val < t := by omega
  simp [this]

lemma foldl_filter_zero {β : Type*} (c : Fin L → Prop) [DecidablePred c] (f : β → Fin L → β)
    (b : β) : ((List.finRange L).filter fun j => decide (j.val < 0 ∧ c j)).foldl f b = b := by
  simp

end lists

section seq
variable {n : ℕ} (Ls : LearningSequence n)

def Anc : Fin Ls.L → Fin Ls.L → Prop := Relation.ReflTransGen (fun a b => b ∈ Ls.I a)

lemma anc_le {a b : Fin Ls.L} (h : Anc Ls a b) : b ≤ a := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans (le_of_lt (Ls.I_lt _ _ hbc)) ih

lemma F_disj_S (m j : Fin Ls.L) (hmj : m < j) : Disjoint (Ls.F j) (Ls.S m) := by
  refine (WellFoundedLT.induction (motive := fun m => ∀ j, m < j → Disjoint (Ls.F j) (Ls.S m)) m ?_) j hmj
  intro m ih j hmj
  rw [Ls.S_eq m, Finset.disjoint_union_right, Finset.disjoint_biUnion_right]
  exact ⟨Ls.F_disjoint j m (ne_of_gt hmj),
    fun c hc => ih c (Ls.I_lt m c hc) j (lt_trans (Ls.I_lt m c hc) hmj)⟩

lemma mem_S_F (k : Fin Ls.L) (x : Fin n) (hx : x ∈ Ls.S k) : ∃ m, x ∈ Ls.F m ∧ Anc Ls k m := by
  refine (WellFoundedLT.induction (motive := fun k => ∀ x, x ∈ Ls.S k → ∃ m, x ∈ Ls.F m ∧ Anc Ls k m)
    k ?_) x hx
  intro k ih x hx
  rw [Ls.S_eq k, Finset.mem_union, Finset.mem_biUnion] at hx
  rcases hx with h | ⟨c, hc, hxc⟩
  · exact ⟨k, h, Relation.ReflTransGen.refl⟩
  · obtain ⟨m, hm, ha⟩ := ih c (Ls.I_lt k c hc) x hxc
    exact ⟨m, hm, Relation.ReflTransGen.head hc ha⟩

lemma parent_eq {c j p : Fin Ls.L} (hj : c ∈ Ls.I j) (hp : c ∈ Ls.I p) : j = p := by
  have hc : c.val ≠ Ls.L - 1 := by
    have := Ls.I_lt j c hj; have := j.2; omega
  exact (Ls.parent_unique c hc).unique hj hp

lemma anc_total {a b m : Fin Ls.L} (ha : Anc Ls a m) (hb : Anc Ls b m) :
    Anc Ls a b ∨ Anc Ls b a := by
  induction ha generalizing b with
  | refl => right; exact hb
  | @tail c m hac hcm ih =>
    rcases Relation.ReflTransGen.cases_tail hb with h | ⟨c', hbc', hc'm⟩
    · subst h; left; exact Relation.ReflTransGen.tail hac hcm
    · have := parent_eq Ls hcm hc'm
      subst this
      exact ih hbc'

lemma S_meet {c k : Fin Ls.L} {x : Fin n} (hc : x ∈ Ls.S c) (hk : x ∈ Ls.S k) :
    Anc Ls c k ∨ Anc Ls k c := by
  obtain ⟨m, hm, ham⟩ := mem_S_F Ls c x hc
  obtain ⟨m', hm', ham'⟩ := mem_S_F Ls k x hk
  have : m = m' := by
    by_contra hne
    exact Finset.disjoint_left.1 (Ls.F_disjoint m m' hne) hm hm'
  subst this
  exact anc_total Ls ham ham'

lemma anc_child {k c j : Fin Ls.L} (hk : Anc Ls k c) (hc : c ∈ Ls.I j) (hne : k ≠ c) :
    Anc Ls k j := by
  rcases Relation.ReflTransGen.cases_tail hk with h | ⟨p, hkp, hcp⟩
  · exact absurd h.symm hne
  · rw [parent_eq Ls hc hcp]; exact hkp

variable (R : Fin Ls.L → Finset (Fin n))

lemma M_sub_S (hR : ∀ i, R i ⊆ Mset Ls R i) (i : Fin Ls.L) : Mset Ls R i ⊆ Ls.S i := by
  refine WellFoundedLT.induction (motive := fun i => Mset Ls R i ⊆ Ls.S i) i ?_
  intro i ih
  unfold Mset; rw [Ls.S_eq i]
  exact Finset.union_subset_union le_rfl
    (Finset.biUnion_mono fun c hc => (hR c).trans (ih c (Ls.I_lt i c hc)))

lemma E_key (hR : ∀ i, R i ⊆ Mset Ls R i) (j k : Fin Ls.L) (hkj : k < j) :
    Mset Ls R j ∩ Ls.S k ⊆ R k := by
  refine (WellFoundedLT.induction (motive := fun j => ∀ k, k < j → Mset Ls R j ∩ Ls.S k ⊆ R k) j ?_) k hkj
  intro j ih k hkj x hx
  rw [Finset.mem_inter] at hx
  obtain ⟨hxM, hxS⟩ := hx
  unfold Mset at hxM
  rw [Finset.mem_union, Finset.mem_biUnion] at hxM
  rcases hxM with hF | ⟨c, hc, hxc⟩
  · exact absurd hxS (Finset.disjoint_left.1 (F_disj_S Ls k j hkj) hF)
  · rcases lt_trichotomy k c with hkc | hkc | hkc
    · exact ih c (Ls.I_lt j c hc) k hkc (Finset.mem_inter.2 ⟨hR c hxc, hxS⟩)
    · subst hkc; exact hxc
    · have hxSc : x ∈ Ls.S c := M_sub_S Ls R hR c (hR c hxc)
      rcases S_meet Ls hxSc hxS with h | h
      · exact absurd (anc_le Ls h) (not_le.2 hkc)
      · have := anc_le Ls (anc_child Ls h hc (ne_of_gt hkc))
        exact absurd this (not_le.2 hkj)

lemma Q_disj_M (hR : ∀ i, R i ⊆ Mset Ls R i) {k j : Fin Ls.L} (hkj : k < j) :
    Disjoint (Mset Ls R k \ R k) (Mset Ls R j) := by
  rw [Finset.disjoint_left]
  intro x hx hxj
  rw [Finset.mem_sdiff] at hx
  exact hx.2 (E_key Ls R hR j k hkj (Finset.mem_inter.2 ⟨hxj, M_sub_S Ls R hR k hx.1⟩))

lemma cover (hR : ∀ i, R i ⊆ Mset Ls R i) (p : Fin Ls.L → ℕ)
    (hval : ∀ i, (Mset Ls R i).card ≤ p i → R i = Mset Ls R i) (i : Fin Ls.L) (x : Fin n)
    (hx : x ∈ Ls.S i) (hxR : x ∉ R i) :
    ∃ k, p k < (Mset Ls R k).card ∧ x ∈ Mset Ls R k \ R k := by
  refine (WellFoundedLT.induction (motive := fun i => ∀ x, x ∈ Ls.S i → x ∉ R i →
    ∃ k, p k < (Mset Ls R k).card ∧ x ∈ Mset Ls R k \ R k) i ?_) x hx hxR
  intro i ih x hx hxR
  by_cases hxM : x ∈ Mset Ls R i
  · by_cases hc : p i < (Mset Ls R i).card
    · exact ⟨i, hc, Finset.mem_sdiff.2 ⟨hxM, hxR⟩⟩
    · exact absurd (hval i (not_lt.1 hc) ▸ hxM) hxR
  · rw [Ls.S_eq i, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with hF | ⟨c, hc, hxc⟩
    · exact absurd (Finset.mem_union_left _ hF) hxM
    · have hxRc : x ∉ R c := fun h =>
        hxM (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, h⟩))
      exact ih c (Ls.I_lt i c hc) x hxc hxRc

lemma Q_disj_root (hR : ∀ i, R i ⊆ Mset Ls R i) (k : Fin Ls.L) :
    Disjoint (Mset Ls R k \ R k) (R Ls.root) := by
  by_cases hk : k = Ls.root
  · subst hk; exact Finset.sdiff_disjoint
  · have hlt : k < Ls.root := by
      have h1 := k.2
      have h2 : k.val ≠ Ls.L - 1 := fun h => hk (Fin.ext h)
      show k.val < Ls.L - 1; omega
    exact (Q_disj_M Ls R hR hlt).mono_right (hR _)

end seq
end AgnosticTNS.P35

open Matrix

namespace AgnosticTNS.P35

section runK
variable {n d : ℕ} {Ls : LearningSequence n} (run : Run d n Ls) (p : Fin Ls.L → ℕ)

noncomputable def Uupto (t : ℕ) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ((List.finRange Ls.L).filter fun j => j.val < t ∧ p j < (Mset Ls run.R j).card).foldl
    (fun U j => embedOp (Mset Ls run.R j) (run.U j) * U) 1

noncomputable def Qset (t : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin Ls.L => j.val < t ∧ p j < (Mset Ls run.R j).card).biUnion
    (fun j => Mset Ls run.R j \ run.R j)

lemma Kupto_step (i : Fin Ls.L) : run.Kupto p (i.val + 1) =
    if p i < (Mset Ls run.R i).card then
      zeroProj (Mset Ls run.R i \ run.R i) * embedOp (Mset Ls run.R i) (run.U i) * run.Kupto p i.val
    else run.Kupto p i.val := by
  unfold Run.Kupto
  exact foldl_filter_succ (fun j => p j < (Mset Ls run.R j).card) _ 1 i

lemma Uupto_step (i : Fin Ls.L) : Uupto run p (i.val + 1) =
    if p i < (Mset Ls run.R i).card then
      embedOp (Mset Ls run.R i) (run.U i) * Uupto run p i.val
    else Uupto run p i.val := by
  unfold Uupto
  exact foldl_filter_succ (fun j => p j < (Mset Ls run.R j).card) _ 1 i

lemma Kupto_big (t : ℕ) (ht : Ls.L ≤ t) : run.Kupto p (t + 1) = run.Kupto p t := by
  unfold Run.Kupto
  rw [foldl_filter_big (fun j => p j < (Mset Ls run.R j).card) _ 1 (t + 1) (by omega),
    foldl_filter_big (fun j => p j < (Mset Ls run.R j).card) _ 1 t ht]

lemma Uupto_big (t : ℕ) (ht : Ls.L ≤ t) : Uupto run p (t + 1) = Uupto run p t := by
  unfold Uupto
  rw [foldl_filter_big (fun j => p j < (Mset Ls run.R j).card) _ 1 (t + 1) (by omega),
    foldl_filter_big (fun j => p j < (Mset Ls run.R j).card) _ 1 t ht]

lemma Kupto_zero : run.Kupto p 0 = 1 := by
  unfold Run.Kupto; exact foldl_filter_zero _ _ 1

lemma Uupto_L : Uupto run p Ls.L = run.Ucomp p := by
  unfold Uupto Run.Ucomp
  exact foldl_filter_big (fun j => p j < (Mset Ls run.R j).card) _ 1 Ls.L le_rfl

lemma Qset_zero : Qset run p 0 = ∅ := by
  unfold Qset; simp

lemma Qset_step (i : Fin Ls.L) : Qset run p (i.val + 1) =
    (if p i < (Mset Ls run.R i).card then Mset Ls run.R i \ run.R i else ∅) ∪ Qset run p i.val := by
  ext x
  simp only [Qset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨j, ⟨hj, hc⟩, hx⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact Or.inr ⟨j, ⟨h, hc⟩, hx⟩
    · have : j = i := Fin.ext h
      subst this; left; rw [if_pos hc]; exact hx
  · rintro (h | ⟨j, ⟨hj, hc⟩, hx⟩)
    · split_ifs at h with hc
      · exact ⟨i, ⟨Nat.lt_succ_self _, hc⟩, h⟩
      · simp at h
    · exact ⟨j, ⟨Nat.lt_succ_of_lt hj, hc⟩, hx⟩

lemma Qset_big (t : ℕ) (ht : Ls.L ≤ t) : Qset run p (t + 1) = Qset run p t := by
  unfold Qset; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have := j.2; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

lemma zeroProj_empty : zeroProj (d := d) (∅ : Finset (Fin n)) = 1 := by
  unfold zeroProj; simp

lemma K_eq (hR : ∀ i, run.R i ⊆ Mset Ls run.R i) (t : ℕ) :
    run.Kupto p t = zeroProj (Qset run p t) * Uupto run p t := by
  induction t with
  | zero =>
    rw [Kupto_zero, Qset_zero, zeroProj_empty, Matrix.one_mul]
    unfold Uupto; exact (foldl_filter_zero _ _ 1).symm
  | succ t ih =>
    by_cases ht : t < Ls.L
    · have hs := Kupto_step run p ⟨t, ht⟩
      have hu := Uupto_step run p ⟨t, ht⟩
      have hq := Qset_step run p ⟨t, ht⟩
      simp only at hs hu hq
      rw [hs, hu, hq, ih]
      split_ifs with hc
      · have hdis : Disjoint (Mset Ls run.R ⟨t, ht⟩) (Qset run p t) := by
          unfold Qset; rw [Finset.disjoint_biUnion_right]; intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact (Q_disj_M Ls run.R hR (show j < ⟨t, ht⟩ from hj.1)).symm
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (embedOp _ _) (zeroProj _), embed_comm_zero _ _ hdis,
          Matrix.mul_assoc, ← Matrix.mul_assoc (zeroProj _) (zeroProj _), zeroProj_mul]
      · rw [Finset.empty_union]
    · have ht' : Ls.L ≤ t := not_lt.1 ht
      rw [Kupto_big run p t ht', Uupto_big run p t ht', Qset_big run p t ht', ih]

lemma Qset_L (hR : ∀ i, run.R i ⊆ Mset Ls run.R i)
    (hval : ∀ i, (Mset Ls run.R i).card ≤ p i → run.R i = Mset Ls run.R i) :
    Qset run p Ls.L = Finset.univ \ run.R Ls.root := by
  ext x
  simp only [Qset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨j, ⟨_, _⟩, hx⟩
    exact Finset.disjoint_left.1 (Q_disj_root Ls run.R hR j) (Finset.mem_sdiff.2 hx)
  · intro hx
    have hS : x ∈ Ls.S Ls.root := by
      have := Ls.S_root; unfold LearningSequence.root; rw [this]; exact Finset.mem_univ x
    obtain ⟨k, hk, hxk⟩ := cover Ls run.R hR p hval Ls.root x hS hx
    exact ⟨k, ⟨k.2, hk⟩, Finset.mem_sdiff.1 hxk⟩

end runK
end AgnosticTNS.P35

open Matrix
open scoped ComplexOrder

namespace AgnosticTNS.P35

section E1
variable {n d : ℕ}

lemma expVal_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (A : Matrix ι ι ℂ)
    (w : ι → ℂ) : expVal (A.submatrix e.symm e.symm) (w ∘ e.symm) = expVal A w := by
  unfold expVal
  rw [submatrix_mulVec_equiv]
  congr 1
  simp only [dotProduct, Function.comp_apply, Equiv.symm_symm, Pi.star_apply]
  have : (w ∘ e.symm) ∘ e = w := by funext x; simp
  rw [this]
  exact Equiv.sum_comp e.symm (fun x => star (w x) * (A *ᵥ w) x)

lemma NN_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (w : ι → ℂ) :
    NN (w ∘ e.symm) = NN w := by
  unfold NN; exact Equiv.sum_comp e.symm (fun x => ‖w x‖ ^ 2)

lemma trace_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    (A.submatrix e.symm e.symm).trace = A.trace := by
  unfold Matrix.trace; simp only [diag_apply, submatrix_apply]
  exact Equiv.sum_comp e.symm (fun x => A x x)

lemma NN_zero_le (Q : Finset (Fin n)) (v : (Fin n → Fin d) → ℂ) :
    NN (zeroProj Q *ᵥ v) ≤ NN v := by
  unfold NN zeroProj
  apply Finset.sum_le_sum; intro x _
  rw [mulVec_diagonal]
  split_ifs <;> simp

lemma NN_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℂ) (hE : Eᴴ * E = 1)
    (v : ι → ℂ) : NN (E *ᵥ v) = NN v := by
  rw [NN_eq, NN_eq, expVal_mulVec, Matrix.mul_one, hE]

lemma trace_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (E Y : Matrix ι ι ℂ) (hE : Eᴴ * E = 1) :
    (E * Y * Eᴴ).trace = Y.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hE, Matrix.one_mul]

lemma trace_zero_le (Q : Finset (Fin n)) (Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hY : Y.PosSemidef) : (zeroProj Q * Y * (zeroProj Q)ᴴ).trace.re ≤ Y.trace.re := by
  rw [zeroProj_herm]
  unfold zeroProj Matrix.trace
  simp only [diag_apply, mul_diagonal, diagonal_mul, Complex.re_sum]
  apply Finset.sum_le_sum; intro x _
  have h0 : 0 ≤ (Y x x).re := (Complex.nonneg_iff.1 (hY.diag_nonneg)).1
  split_ifs <;> simp [h0]

lemma psd_trace_re_nonneg {ι : Type} [Fintype ι] (Y : Matrix ι ι ℂ) (hY : Y.PosSemidef) :
    0 ≤ Y.trace.re := (Complex.nonneg_iff.1 hY.trace_nonneg).1

end E1

section E1run
variable {n d : ℕ} {Ls : LearningSequence n} (run : Run d n Ls) (p : Fin Ls.L → ℕ)
  (Λ : Fin Ls.L → ℕ) (hrun : run.IsValid p Λ)
include hrun

lemma U_unit (i : Fin Ls.L) (hc : p i < (Mset Ls run.R i).card) :
    (embedOp (Mset Ls run.R i) (run.U i))ᴴ * embedOp (Mset Ls run.R i) (run.U i) = 1 := by
  rw [embed_conjTranspose, ← embed_mul, (hrun.2.1 i hc).2.2.2.1, embed_one]

lemma K_contr (t : ℕ) (v : (Fin n → Fin d) → ℂ) : NN (run.Kupto p t *ᵥ v) ≤ NN v := by
  induction t with
  | zero => rw [Kupto_zero, one_mulVec]
  | succ t ih =>
    by_cases ht : t < Ls.L
    · have hs := Kupto_step run p ⟨t, ht⟩
      simp only at hs
      rw [hs]; split_ifs with hc
      · rw [← mulVec_mulVec, ← mulVec_mulVec]
        refine (NN_zero_le _ _).trans ?_
        rw [NN_unitary _ (U_unit run p Λ hrun ⟨t, ht⟩ hc)]; exact ih
      · exact ih
    · rw [Kupto_big run p t (not_lt.1 ht)]; exact ih

lemma K_psd (t : ℕ) (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hρ : ρ.PosSemidef) :
    (run.Kupto p t * ρ * (run.Kupto p t)ᴴ).PosSemidef :=
  hρ.mul_mul_conjTranspose_same _

lemma K_trace (t : ℕ) (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hρ : ρ.PosSemidef) :
    (run.Kupto p t * ρ * (run.Kupto p t)ᴴ).trace.re ≤ ρ.trace.re := by
  induction t with
  | zero => rw [Kupto_zero]; simp
  | succ t ih =>
    by_cases ht : t < Ls.L
    · have hs := Kupto_step run p ⟨t, ht⟩
      simp only at hs
      rw [hs]; split_ifs with hc
      · set E := embedOp (Mset Ls run.R ⟨t, ht⟩) (run.U ⟨t, ht⟩)
        set Z := zeroProj (d := d) (Mset Ls run.R ⟨t, ht⟩ \ run.R ⟨t, ht⟩)
        set K := run.Kupto p t
        have e1 : Z * E * K * ρ * (Z * E * K)ᴴ = Z * (E * (K * ρ * Kᴴ) * Eᴴ) * Zᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
        rw [e1]
        refine (trace_zero_le _ _ ((K_psd run p Λ hrun t ρ hρ).mul_mul_conjTranspose_same E)).trans ?_
        rw [trace_unitary _ _ (U_unit run p Λ hrun ⟨t, ht⟩ hc)]; exact ih
      · exact ih
    · rw [Kupto_big run p t (not_lt.1 ht)]; exact ih

lemma Uup_unit (t : ℕ) : (Uupto run p t)ᴴ * Uupto run p t = 1 := by
  induction t with
  | zero => unfold Uupto; rw [foldl_filter_zero]; simp
  | succ t ih =>
    by_cases ht : t < Ls.L
    · have hs := Uupto_step run p ⟨t, ht⟩
      simp only at hs
      rw [hs]; split_ifs with hc
      · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (embedOp _ _),
          U_unit run p Λ hrun ⟨t, ht⟩ hc, Matrix.one_mul, ih]
      · exact ih
    · rw [Uupto_big run p t (not_lt.1 ht)]; exact ih

end E1run

section restrict
variable {n d : ℕ} (R : Finset (Fin n)) (z0 : Fin d)

def pc (a : ↥R → Fin d) : Fin n → Fin d := fun i => if h : i ∈ R then a ⟨i, h⟩ else z0

def ZeroOff (x : Fin n → Fin d) : Prop := ∀ i, i ∉ R → x i = z0

lemma pc_inj : Function.Injective (pc R z0) := by
  intro a b h; funext i
  have := congrFun h i.1
  simpa [pc, i.2] using this

lemma pc_restrict (x : Fin n → Fin d) (hx : ZeroOff R z0 x) : pc R z0 (fun a => x a.1) = x := by
  funext i; unfold pc; split_ifs with h
  · rfl
  · exact (hx i h).symm

lemma pc_zero (a : ↥R → Fin d) : ZeroOff R z0 (pc R z0 a) := by
  intro i hi; simp [pc, hi]

lemma sum_restrict (g : (Fin n → Fin d) → ℂ) (hg : ∀ x, ¬ ZeroOff R z0 x → g x = 0) :
    ∑ x, g x = ∑ a, g (pc R z0 a) := by
  classical
  rw [← Finset.sum_image (fun a _ b _ h => pc_inj R z0 h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  apply hg; intro hz
  apply hx; rw [Finset.mem_image]
  exact ⟨fun a => x a.1, Finset.mem_univ _, pc_restrict R z0 x hz⟩

lemma expVal_restrict (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (v : (Fin n → Fin d) → ℂ)
    (hM : ∀ x y, M x y ≠ 0 → ZeroOff R z0 x ∧ ZeroOff R z0 y) :
    expVal M v = expVal (M.submatrix (pc R z0) (pc R z0)) (v ∘ pc R z0) := by
  unfold expVal; congr 1
  simp only [dotProduct, mulVec, Pi.star_apply, submatrix_apply, Function.comp_apply]
  rw [sum_restrict R z0]
  · refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [sum_restrict R z0]
    intro y hy
    by_cases h : M (pc R z0 a) y = 0
    · rw [h, zero_mul]
    · exact absurd (hM _ _ h).2 hy
  · intro x hx
    have : ∑ y, M x y * v y = 0 := by
      apply Finset.sum_eq_zero; intro y _
      by_cases h : M x y = 0
      · rw [h, zero_mul]
      · exact absurd (hM _ _ h).1 hx
    rw [this, mul_zero]

end restrict
end AgnosticTNS.P35

open Matrix
open scoped ComplexOrder Kronecker

namespace AgnosticTNS.P35

lemma arith (r α : ℝ) (hr : 1 ≤ r) (hα : 0 < α) :
    2 * Real.sqrt (r * (1 / ((⌈64 * r / α ^ 2⌉₊ : ℕ) + 1 : ℝ) + 2 * (α ^ 2 / (128 * r)))) ≤ α := by
  have hr0 : 0 < r := by linarith
  have hΛ : 64 * r / α ^ 2 ≤ ((⌈64 * r / α ^ 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = ((⌈64 * r / α ^ 2⌉₊ : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hΛdef] at hΛ ⊢
  have hα2 : 0 < α ^ 2 := by positivity
  have hΛpos : 0 < Λ + 1 := by
    have : 0 ≤ 64 * r / α ^ 2 := by positivity
    linarith
  have h1 : 1 / (Λ + 1) ≤ α ^ 2 / (64 * r) := by
    rw [div_le_div_iff₀ hΛpos (by positivity)]
    have : 64 * r ≤ α ^ 2 * Λ := by
      rw [div_le_iff₀ hα2] at hΛ; linarith
    nlinarith
  have h2 : r * (1 / (Λ + 1) + 2 * (α ^ 2 / (128 * r))) ≤ (α / 2) ^ 2 := by
    have e : 2 * (α ^ 2 / (128 * r)) = α ^ 2 / (64 * r) := by field_simp; ring
    rw [e]
    calc r * (1 / (Λ + 1) + α ^ 2 / (64 * r)) ≤ r * (α ^ 2 / (64 * r) + α ^ 2 / (64 * r)) := by
          apply mul_le_mul_of_nonneg_left _ hr0.le; linarith
      _ = α ^ 2 / 32 := by field_simp; ring
      _ ≤ (α / 2) ^ 2 := by nlinarith
  calc 2 * Real.sqrt (r * (1 / (Λ + 1) + 2 * (α ^ 2 / (128 * r))))
      ≤ 2 * Real.sqrt ((α / 2) ^ 2) := by gcongr
    _ = α := by rw [Real.sqrt_sq (by linarith)]; ring

section step
variable {n d : ℕ} {Ls : LearningSequence n}

set_option maxHeartbeats 800000 in
lemma step_bound (hn : 1 ≤ n) (hd : 2 ≤ d) (G : SimpleGraph (Fin n)) (χ : ℕ)
    (hχ : 1 ≤ χ) (ε ϑ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (run : Run d n Ls) (hrun : run.IsValid (pP d G χ Ls ε ϑ) (LambdaP G χ Ls ε ϑ))
    (hacc : run.IsAccurate (pP d G χ Ls ε ϑ) ρ (gammaP G χ Ls ε ϑ) (ε / 8))
    (φ : (Fin n → Fin d) → ℂ) (hφ : φ ∈ TNSchi d G χ) (hφn : NN φ = 1)
    (i : Fin Ls.L) (hc : pP d G χ Ls ε ϑ i < (Mset Ls run.R i).card) :
    expVal (run.Kupto (pP d G χ Ls ε ϑ) i.val * ρ * (run.Kupto (pP d G χ Ls ε ϑ) i.val)ᴴ)
        (run.Kupto (pP d G χ Ls ε ϑ) i.val *ᵥ φ) - alphaP Ls ε ϑ ≤
      expVal (run.Kupto (pP d G χ Ls ε ϑ) (i.val + 1) * ρ *
        (run.Kupto (pP d G χ Ls ε ϑ) (i.val + 1))ᴴ)
        (run.Kupto (pP d G χ Ls ε ϑ) (i.val + 1) *ᵥ φ) := by
  set p := pP d G χ Ls ε ϑ with hp
  set K := run.Kupto p i.val with hKdef
  set M := Mset Ls run.R i with hM
  set U := run.U i with hU
  set E := embedOp M U with hE
  set Z := zeroProj (d := d) (M \ run.R i) with hZ
  have hK' : run.Kupto p (i.val + 1) = Z * E * K := by
    rw [Kupto_step, if_pos hc]
  obtain ⟨hRsub, hcard, hσpsd, hUU, W, hW, hvan⟩ := hrun.2.1 i hc
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hUU
  set Pz : Matrix (↥M → Fin d) (↥M → Fin d) ℂ := Matrix.diagonal fun y : ↥M → Fin d =>
    if ∀ q : ↥M, q.1 ∉ run.R i → (y q : ℕ) = 0 then (1 : ℂ) else 0 with hPz
  have hPzZ : embedOp M Pz = Z := embed_zero_eq M (run.R i)
  have hPzh : Pzᴴ = Pz := by
    rw [hPz, diagonal_conjTranspose]; congr 1; funext y
    by_cases h : ∀ q : ↥M, q.1 ∉ run.R i → (y q : ℕ) = 0 <;> simp [h]
  have hPzz : Pz * Pz = Pz := by
    rw [hPz, diagonal_mul_diagonal]; congr 1; funext y
    by_cases h : ∀ q : ↥M, q.1 ∉ run.R i → (y q : ℕ) = 0 <;> simp [h]
  set P := Uᴴ * Pz * U with hPdef
  have hPP : P * P = P := by
    calc P * P = Uᴴ * Pz * (U * Uᴴ) * Pz * U := by simp only [hPdef, Matrix.mul_assoc]
      _ = P := by rw [hUU', Matrix.mul_one, Matrix.mul_assoc Uᴴ Pz Pz, hPzz]
  have hPh : Pᴴ = P := by
    rw [hPdef, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hPzh,
      Matrix.mul_assoc]
  have hWP : W ≤ LinearMap.range P.mulVecLin := by
    intro v hv
    refine ⟨v, ?_⟩
    show P *ᵥ v = v
    have h1 : Pz *ᵥ (U *ᵥ v) = U *ᵥ v := by
      funext y
      rw [hPz, mulVec_diagonal]
      split_ifs with h
      · rw [one_mul]
      · rw [zero_mul]; symm
        apply hvan v hv y
        push Not at h
        obtain ⟨q, hq1, hq2⟩ := h
        exact ⟨q, hq1, hq2⟩
    rw [hPdef, ← mulVec_mulVec, ← mulVec_mulVec, h1, mulVec_mulVec, hUU, one_mulVec]
  have hPi : (Z * E)ᴴ * (Z * E) = embedOp M P := by
    rw [hPdef, embed_mul, embed_mul, ← embed_conjTranspose, hPzZ, conjTranspose_mul, zeroProj_herm]
    have hZZ : Z * Z = Z := zeroProj_idem _
    calc Eᴴ * Z * (Z * E) = Eᴴ * (Z * Z) * E := by simp only [Matrix.mul_assoc]
      _ = (embedOp M U)ᴴ * Z * embedOp M U := by rw [hZZ]
  set X := K * ρ * Kᴴ with hX
  set w := K *ᵥ φ with hw
  have hB' : expVal (run.Kupto p (i.val + 1) * ρ * (run.Kupto p (i.val + 1))ᴴ)
      (run.Kupto p (i.val + 1) *ᵥ φ) = expVal (embedOp M P * X * embedOp M P) w := by
    rw [hK', ← mulVec_mulVec, expVal_mulVec, ← hPi]
    simp only [hX, conjTranspose_mul, Matrix.mul_assoc]
    rfl
  set e := ex d M
  have hXpsd : X.PosSemidef := hρ.1.mul_mul_conjTranspose_same K
  have hρ' : (X.submatrix e.symm e.symm).PosSemidef := hXpsd.submatrix _
  have htr' : (X.submatrix e.symm e.symm).trace.re ≤ 1 := by
    rw [trace_reindex]
    have := K_trace run p (LambdaP G χ Ls ε ϑ) hrun i.val ρ hρ.1
    rw [hρ.2] at this; simpa using this
  have hφ' : ∑ x, ‖(w ∘ e.symm) x‖ ^ 2 ≤ 1 := by
    have := K_contr run p (LambdaP G χ Ls ε ϑ) hrun i.val φ
    rw [hφn] at this
    show NN (w ∘ e.symm) ≤ 1
    rw [NN_reindex]; exact this
  have hr : (Matrix.of fun a b => (w ∘ e.symm) (a, b)).rank ≤ rr G χ Ls i := by
    have := lemma_3_4 hn hd G χ hχ Ls ε ϑ hε hε1 hϑ hϑ1 φ hφ run hrun i
    unfold schmidtRank at this
    exact this
  have hγ' : WildeQIT.traceNorm (WildeQIT.partialTraceRight (X.submatrix e.symm e.symm) -
      run.σhat i) ≤ gammaP G χ Ls ε ϑ i := by
    rw [← ptrace_eq]; exact hacc.1 i hc
  have hrr : 1 ≤ rr G χ Ls i := Nat.one_le_pow _ _ hχ
  have hα : 0 < alphaP Ls ε ϑ := by
    unfold alphaP; have := Ls.L_pos
    apply div_pos (lt_min hε hϑ); positivity
  have hΛ1 : 1 ≤ LambdaP G χ Ls ε ϑ i := by
    unfold LambdaP
    apply Nat.one_le_iff_ne_zero.2
    apply Nat.pos_iff_ne_zero.1
    apply Nat.ceil_pos.2
    have : (0:ℝ) < rr G χ Ls i := by exact_mod_cast hrr
    positivity
  have hΛD : LambdaP G χ Ls ε ϑ i ≤ Fintype.card (↥M → Fin d) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    calc LambdaP G χ Ls ε ϑ i ≤ d ^ Nat.clog d (LambdaP G χ Ls ε ϑ i) := Nat.le_pow_clog (by omega) _
      _ ≤ d ^ p i := Nat.pow_le_pow_right (by omega) (by rw [hp]; unfold pP; exact le_max_right _ _)
      _ ≤ d ^ M.card := Nat.pow_le_pow_right (by omega) hc.le
  have hcor := corollary_3_3 (X.submatrix e.symm e.symm) hρ' htr' (w ∘ e.symm) hφ'
    (rr G χ Ls i) hr (run.σhat i) hσpsd (gammaP G χ Ls ε ϑ i) hγ' (LambdaP G χ Ls ε ϑ i) hΛ1 hΛD
    W hW P hPP hPh hWP
  have hk := embed_sub (d := d) M P
  have hsub : (embedOp M P * X * embedOp M P).submatrix e.symm e.symm =
      Matrix.kronecker P 1 * X.submatrix e.symm e.symm * Matrix.kronecker P 1 := by
    rw [show Matrix.kronecker P 1 = _ from hk.symm, submatrix_mul_equiv, submatrix_mul_equiv]
  have hlhs : expVal (embedOp M P * X * embedOp M P) w =
      expVal (Matrix.kronecker P 1 * X.submatrix e.symm e.symm * Matrix.kronecker P 1)
        (w ∘ e.symm) := by
    rw [← hsub, expVal_reindex]
  have hrhs : expVal X w = expVal (X.submatrix e.symm e.symm) (w ∘ e.symm) :=
    (expVal_reindex e X w).symm
  have harith := arith (rr G χ Ls i : ℝ) (alphaP Ls ε ϑ) (by exact_mod_cast hrr) hα
  have hbound : 2 * Real.sqrt ((rr G χ Ls i : ℝ) * (1 / ((LambdaP G χ Ls ε ϑ i : ℝ) + 1) +
      2 * gammaP G χ Ls ε ϑ i)) ≤ alphaP Ls ε ϑ := by
    unfold LambdaP gammaP; exact harith
  rw [hB', hlhs]
  rw [← hrhs] at hcor
  have := (abs_le.1 (hcor.trans hbound)).1
  linarith

end step
end AgnosticTNS.P35

open Matrix
open scoped ComplexOrder

namespace AgnosticTNS.P35

section final
variable {n d : ℕ}

lemma zp_iff (R : Finset (Fin n)) (z0 : Fin d) (hz0 : (z0 : ℕ) = 0) (x : Fin n → Fin d) :
    (∀ q ∈ Finset.univ \ R, (x q : ℕ) = 0) ↔ ZeroOff R z0 x := by
  constructor
  · intro h i hi; apply Fin.ext; rw [hz0]; exact h i (by simp [hi])
  · intro h q hq; rw [h q (Finset.mem_sdiff.1 hq).2, hz0]

lemma ZYZ_apply (R : Finset (Fin n)) (Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (x y : Fin n → Fin d) :
    ((zeroProj (Finset.univ \ R) * Y * zeroProj (Finset.univ \ R) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) x y =
      (if ∀ q ∈ Finset.univ \ R, (x q : ℕ) = 0 then 1 else 0) * Y x y *
        (if ∀ q ∈ Finset.univ \ R, (y q : ℕ) = 0 then 1 else 0) := by
  unfold zeroProj; rw [mul_diagonal, diagonal_mul]

lemma ZYZ_vanish (R : Finset (Fin n)) (z0 : Fin d) (hz0 : (z0 : ℕ) = 0)
    (Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (x y : Fin n → Fin d)
    (h : ((zeroProj (Finset.univ \ R) * Y * zeroProj (Finset.univ \ R) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) x y ≠ 0) :
    ZeroOff R z0 x ∧ ZeroOff R z0 y := by
  rw [ZYZ_apply] at h
  constructor
  · rw [← zp_iff R z0 hz0]; by_contra hc; rw [if_neg hc] at h; simp at h
  · rw [← zp_iff R z0 hz0]; by_contra hc; rw [if_neg hc] at h; simp at h

lemma ZYZ_sub (R : Finset (Fin n)) (z0 : Fin d) (hz0 : (z0 : ℕ) = 0)
    (Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    (zeroProj (d := d) (Finset.univ \ R) * Y * zeroProj (Finset.univ \ R)).submatrix (pc R z0) (pc R z0) =
      Y.submatrix (pc R z0) (pc R z0) := by
  ext a b
  rw [submatrix_apply, ZYZ_apply, if_pos ((zp_iff R z0 hz0 _).2 (pc_zero R z0 a)),
    if_pos ((zp_iff R z0 hz0 _).2 (pc_zero R z0 b))]
  simp

lemma pc_restr (R : Finset (Fin n)) (z0 : Fin d) (a : ↥R → Fin d) :
    (fun i : ↥R => pc R z0 a i.1) = a := by
  funext i; simp [pc, i.2]

lemma ptrace_ZYZ (R : Finset (Fin n)) (z0 : Fin d) (hz0 : (z0 : ℕ) = 0)
    (Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    ptrace R (zeroProj (d := d) (Finset.univ \ R) * Y * zeroProj (Finset.univ \ R)) =
      Y.submatrix (pc R z0) (pc R z0) := by
  ext a b
  simp only [ptrace, of_apply, submatrix_apply]
  rw [sum_restrict R z0]
  · rw [Finset.sum_eq_single a]
    · rw [sum_restrict R z0]
      · rw [Finset.sum_eq_single b]
        · rw [if_pos ⟨fun i => by simp [pc, i.2], fun i => by simp [pc, i.2],
            fun i hi => by rw [pc_zero R z0 a i hi, pc_zero R z0 b i hi]⟩]
          have := congrFun (congrFun (ZYZ_sub R z0 hz0 Y) a) b
          simpa using this
        · intro b' _ hb'; rw [if_neg]; intro h; apply hb'
          funext i; have := h.2.1 i; simpa [pc, i.2] using this
        · simp
      · intro y hy; rw [if_neg]; intro h
        exact hy (fun i hi => (h.2.2 i hi).symm.trans (pc_zero R z0 a i hi))
    · intro a' _ ha'; apply Finset.sum_eq_zero; intro y _; rw [if_neg]; intro h; apply ha'
      funext i; have := h.1 i; simpa [pc, i.2] using this
    · simp
  · intro x hx; apply Finset.sum_eq_zero; intro y _
    split_ifs with h
    · by_contra hne; exact hx (ZYZ_vanish R z0 hz0 Y x y hne).1
    · rfl

lemma NN_comp_pc_le (R : Finset (Fin n)) (z0 : Fin d) (u : (Fin n → Fin d) → ℂ) :
    NN (u ∘ pc R z0) ≤ NN u := by
  classical
  unfold NN
  simp only [Function.comp_apply]
  rw [← Finset.sum_image (f := fun x => ‖u x‖ ^ 2) (fun a _ b _ h => pc_inj R z0 h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)

end final
end AgnosticTNS.P35

open AgnosticTNS AgnosticTNS.P35 in
theorem solution {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (G : SimpleGraph (Fin n)) (χ : ℕ)
    (hχ : 1 ≤ χ) (Ls : LearningSequence n) (ε ϑ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hϑ : 0 < ϑ)
    (hϑ1 : ϑ ≤ 1) (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (hopt : ϑ ≤ OPT d G χ ρ) (run : Run d n Ls)
    (hrun : run.IsValid (pP d G χ Ls ε ϑ) (LambdaP G χ Ls ε ϑ))
    (hacc : run.IsAccurate (pP d G χ Ls ε ϑ) ρ (gammaP G χ Ls ε ϑ) (ε / 8)) :
    OPT d G χ ρ - ε ≤ expVal ρ (run.psiHat (pP d G χ Ls ε ϑ)) ∧
      (∀ i, pP d G χ Ls ε ϑ i < (Mset Ls run.R i).card →
        ϑ / 2 ≤ (run.Kupto (pP d G χ Ls ε ϑ) i.val * ρ *
          (run.Kupto (pP d G χ Ls ε ϑ) i.val)ᴴ).trace.re) ∧
      ϑ / 2 ≤ (run.Kupto (pP d G χ Ls ε ϑ) Ls.L * ρ * (run.Kupto (pP d G χ Ls ε ϑ) Ls.L)ᴴ).trace.re := by
  set p := pP d G χ Ls ε ϑ with hp
  set α := alphaP Ls ε ϑ with hαdef
  have hL : (0 : ℝ) < Ls.L := by exact_mod_cast Ls.L_pos
  have hL0 : (Ls.L : ℝ) ≠ 0 := hL.ne'
  have hα : 0 < α := by
    rw [hαdef]; unfold alphaP; apply div_pos (lt_min hε hϑ); positivity
  have hαL : α * Ls.L = min ε ϑ / 4 := by
    rw [hαdef]; unfold alphaP; field_simp
  set β := min ε ϑ / 4 with hβ
  have hβε : β ≤ ε / 4 := by rw [hβ]; have := min_le_left ε ϑ; linarith
  have hβϑ : β ≤ ϑ / 4 := by rw [hβ]; have := min_le_right ε ϑ; linarith
  have hβpos : 0 < β := by rw [hβ]; have := lt_min hε hϑ; linarith
  obtain ⟨φ, hφ, hφopt⟩ : ∃ φ ∈ TNSchi d G χ, OPT d G χ ρ - β < expVal ρ φ := by
    have hpos : 0 < OPT d G χ ρ := lt_of_lt_of_le hϑ hopt
    have hne : (expVal ρ '' TNSchi d G χ).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have : OPT d G χ ρ = 0 := by unfold OPT; rw [h, Real.sSup_empty]
      linarith
    have hlt : OPT d G χ ρ - β < sSup (expVal ρ '' TNSchi d G χ) := by
      show OPT d G χ ρ - β < OPT d G χ ρ
      linarith
    obtain ⟨s, ⟨φ, hφ, rfl⟩, hs⟩ := exists_lt_of_lt_csSup hne hlt
    exact ⟨φ, hφ, hs⟩
  have hφn : NN φ = 1 := by
    simp only [TNSchi, TNS, Set.mem_iUnion, Set.mem_setOf_eq] at hφ
    obtain ⟨w, _, _, hw⟩ := hφ
    exact hw
  have hR : ∀ i, run.R i ⊆ Mset Ls run.R i := by
    intro i
    by_cases hc : p i < (Mset Ls run.R i).card
    · exact (hrun.2.1 i hc).1
    · exact le_of_eq (hrun.1 i (not_lt.1 hc))
  set B : ℕ → ℝ := fun t => expVal (run.Kupto p t * ρ * (run.Kupto p t)ᴴ) (run.Kupto p t *ᵥ φ)
    with hBdef
  have hBt : ∀ t, t ≤ Ls.L → expVal ρ φ - α * t ≤ B t := by
    intro t
    induction t with
    | zero => intro _; simp [hBdef, Kupto_zero]
    | succ t ih =>
      intro ht
      have ht' : t < Ls.L := by omega
      have ih := ih (by omega)
      by_cases hc : p ⟨t, ht'⟩ < (Mset Ls run.R ⟨t, ht'⟩).card
      · have := step_bound hn hd G χ hχ ε ϑ hε hε1 hϑ hϑ1 ρ hρ run hrun hacc φ hφ hφn ⟨t, ht'⟩ hc
        rw [← hp, ← hαdef] at this
        simp only at this
        simp only [hBdef] at ih ⊢
        push_cast
        linarith
      · have hs := Kupto_step run p ⟨t, ht'⟩
        rw [if_neg hc] at hs
        simp only at hs
        simp only [hBdef] at ih ⊢
        rw [hs]; push_cast; linarith
  have hBtr : ∀ t, B t ≤ (run.Kupto p t * ρ * (run.Kupto p t)ᴴ).trace.re := by
    intro t
    have h1 := psd_quad_le _ (K_psd run p _ hrun t ρ hρ.1) (run.Kupto p t *ᵥ φ)
    have h2 := K_contr run p _ hrun t φ
    have h3 := psd_trace_re_nonneg _ (K_psd run p _ hrun t ρ hρ.1)
    rw [hφn] at h2
    have h4 := NN_nonneg (run.Kupto p t *ᵥ φ)
    simp only [hBdef]
    nlinarith
  have hsucc : ∀ t, t ≤ Ls.L → ϑ / 2 ≤ (run.Kupto p t * ρ * (run.Kupto p t)ᴴ).trace.re := by
    intro t ht
    have h1 := hBt t ht
    have h2 := hBtr t
    have h3 : α * t ≤ α * Ls.L := mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hα.le
    linarith
  refine ⟨?_, fun i _ => hsucc i.val (le_of_lt i.2), hsucc Ls.L le_rfl⟩
  have hval : ∀ i, (Mset Ls run.R i).card ≤ p i → run.R i = Mset Ls run.R i := hrun.1
  obtain ⟨V, hV⟩ : ∃ V, V = run.Ucomp p := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ,
      Z = zeroProj (Finset.univ \ run.R Ls.root) := ⟨_, rfl⟩
  have hK : run.Kupto p Ls.L = Z * V := by
    rw [hZ, hV, K_eq run p hR Ls.L, Qset_L run p hR hval, Uupto_L]
  have hVV : Vᴴ * V = 1 := by
    have := Uup_unit run p _ hrun Ls.L; rwa [Uupto_L, ← hV] at this
  have hZZ : Z * Z = Z := by rw [hZ]; exact zeroProj_idem _
  have hZh : Zᴴ = Z := by rw [hZ]; exact zeroProj_herm _
  obtain ⟨z0, hz0⟩ : ∃ z0 : Fin d, (z0 : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = V * ρ * Vᴴ := ⟨_, rfl⟩
  have hYpsd : Y.PosSemidef := by rw [hY]; exact hρ.1.mul_mul_conjTranspose_same V
  have hX : run.Kupto p Ls.L * ρ * (run.Kupto p Ls.L)ᴴ = Z * Y * Z := by
    rw [hK, conjTranspose_mul, hZh, hY]; simp only [Matrix.mul_assoc]
  have hvan := ZYZ_vanish (run.R Ls.root) z0 hz0 Y
  rw [← hZ] at hvan
  have hsub := ZYZ_sub (run.R Ls.root) z0 hz0 Y
  rw [← hZ] at hsub
  have hpt := ptrace_ZYZ (run.R Ls.root) z0 hz0 Y
  rw [← hZ] at hpt
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Y.submatrix (pc (run.R Ls.root) z0) (pc (run.R Ls.root) z0) :=
    ⟨_, rfl⟩
  have hτpsd : τ.PosSemidef := by rw [hτ]; exact hYpsd.submatrix _
  have hτeq : ptrace (run.R Ls.root) (run.Kupto p Ls.L * ρ * (run.Kupto p Ls.L)ᴴ) = τ := by
    rw [hX, hpt, hτ]
  obtain ⟨padφ, hpad⟩ : ∃ f : (Fin n → Fin d) → ℂ, f = fun x =>
      if ∀ i, i ∉ run.R Ls.root → (x i : ℕ) = 0 then run.φhat (fun a => x a.1) else 0 :=
    ⟨_, rfl⟩
  have hZpad : Z *ᵥ padφ = padφ := by
    funext x
    rw [hZ]; unfold zeroProj; rw [mulVec_diagonal]
    simp only [hpad]
    by_cases h : ∀ i, i ∉ run.R Ls.root → (x i : ℕ) = 0
    · rw [if_pos (fun q hq => h q (Finset.mem_sdiff.1 hq).2), one_mul]
    · rw [if_neg (fun hq => h fun i hi => hq i (by simp [hi])), zero_mul, if_neg h]
  have h2 : padφ ∘ pc (run.R Ls.root) z0 = run.φhat := by
    funext a
    simp only [Function.comp_apply, hpad]
    rw [if_pos (fun i hi => (congrArg Fin.val (pc_zero _ z0 a i hi)).trans hz0), pc_restr]
  have hout : expVal ρ (run.psiHat p) = expVal τ run.φhat := by
    have h1 : run.psiHat p = Vᴴ *ᵥ padφ := by rw [hV, hpad]; rfl
    rw [h1, expVal_mulVec, conjTranspose_conjTranspose, ← hY, ← hZpad, expVal_mulVec, hZh,
      expVal_restrict (run.R Ls.root) z0 _ _ hvan, hsub, ← hτ, h2]
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = (V *ᵥ φ) ∘ pc (run.R Ls.root) z0 := ⟨_, rfl⟩
  have hξn : NN ξ ≤ 1 := by
    have h1 := NN_comp_pc_le (run.R Ls.root) z0 (V *ᵥ φ)
    rw [NN_unitary V hVV, hφn] at h1; rw [hξ]; exact h1
  have hBL : B Ls.L = expVal τ ξ := by
    simp only [hBdef]
    rw [hX, hK, ← mulVec_mulVec, expVal_mulVec, hZh]
    have h3 : Z * (Z * Y * Z) * Z = Z * Y * Z := by
      calc Z * (Z * Y * Z) * Z = (Z * Z) * Y * (Z * Z) := by simp only [Matrix.mul_assoc]
        _ = Z * Y * Z := by rw [hZZ]
    rw [h3, expVal_restrict (run.R Ls.root) z0 _ _ hvan, hsub, ← hτ, ← hξ]
  obtain ⟨hτhpsd, hφhn, μ, hμ, hμmax⟩ := hrun.2.2
  have hφhN : NN run.φhat = 1 := hφhn
  have hμval : expVal run.τhat run.φhat = μ := by
    unfold expVal; rw [hμ, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have := NN_eq run.φhat; unfold expVal at this; rw [one_mulVec] at this
    rw [← this, hφhN, mul_one]
  have hD : (τ - run.τhat).IsHermitian := hτpsd.1.sub hτhpsd.1
  have htn : WildeQIT.traceNorm (τ - run.τhat) ≤ ε / 8 := by rw [← hτeq]; exact hacc.2
  have hφD := herm_abs_le _ hD run.φhat
  have hξD := herm_abs_le _ hD ξ
  rw [hφhN, mul_one] at hφD
  have htn0 : 0 ≤ WildeQIT.traceNorm (τ - run.τhat) := (abs_nonneg _).trans hφD
  rw [expVal_sub] at hφD hξD
  have hξmax : expVal run.τhat ξ ≤ μ * NN ξ := hμmax ξ
  have hξ0 := NN_nonneg ξ
  have h1 := (abs_le.1 hφD).1
  have h2' := (abs_le.1 hξD).2
  have h3 : WildeQIT.traceNorm (τ - run.τhat) * NN ξ ≤ ε / 8 := by nlinarith
  have hμ0 : 0 ≤ μ := by
    rw [← hμval]; unfold expVal
    exact (Complex.nonneg_iff.1 (hτhpsd.dotProduct_mulVec_nonneg run.φhat)).1
  have h4 : μ * NN ξ ≤ μ := by nlinarith
  have hBLb := hBt Ls.L le_rfl
  rw [hBL] at hBLb
  rw [hout]
  linarith
