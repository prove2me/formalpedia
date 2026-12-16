-- Prove2me | solution 1 for BenyOreshkov.AQEC.uhlmann
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T18:39:52.855869+00:00
-- url     : https://prove2.me/submissions/d70e7224-93f2-40b6-bfb6-7ba25b9c92d4

import Mathlib
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace UHL

open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate

/-- **The trace of a functional calculus**, via eigenvalues. -/
theorem trace_cfc_eq {i2 : Type} [Fintype i2] [DecidableEq i2] (f : ℝ → ℝ)
    {A : Matrix i2 i2 ℂ} (hA : A.IsHermitian) :
    (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul]
  simp [Matrix.trace_diagonal]

/-- The real form: `traceNorm`-style sums of a real function of the eigenvalues. -/
theorem trace_cfc_re {i2 : Type} [Fintype i2] [DecidableEq i2] (f : ℝ → ℝ)
    {A : Matrix i2 i2 ℂ} (hA : A.IsHermitian) :
    (cfc f A).trace.re = ∑ i, f (hA.eigenvalues i) := by
  rw [trace_cfc_eq f hA, Complex.re_sum]
  simp

/-- The characteristic polynomial of a Hermitian matrix, as a product of linear factors. -/
theorem charpoly_eq_prod {i2 : Type} [Fintype i2] [DecidableEq i2]
    {A : Matrix i2 i2 ℂ} (hA : A.IsHermitian) :
    A.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ)) := by
  have h := Matrix.IsHermitian.charpoly_cfc_eq hA (f := id)
  rw [cfc_id ℝ A] at h
  simpa using h

/-- The eigenvalue multiset of a Hermitian matrix is the root multiset of its charpoly. -/
theorem roots_charpoly_eq {i2 : Type} [Fintype i2] [DecidableEq i2]
    {A : Matrix i2 i2 ℂ} (hA : A.IsHermitian) :
    A.charpoly.roots
      = (Finset.univ : Finset i2).val.map (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) := by
  classical
  rw [charpoly_eq_prod hA, Finset.prod_eq_multiset_prod]
  rw [show (Finset.univ : Finset i2).val.map
        (fun i => Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ))
      = Multiset.map (fun a : ℂ => Polynomial.X - Polynomial.C a)
        ((Finset.univ : Finset i2).val.map (fun i => ((hA.eigenvalues i : ℝ) : ℂ))) from by
      rw [Multiset.map_map]; rfl]
  exact Polynomial.roots_multiset_prod_X_sub_C _

/-- **The spectral core.**  If two Hermitian matrices have characteristic polynomials that agree
up to powers of `X`, then every `g` with `g 0 = 0` has the same sum over their eigenvalues. -/
theorem sum_eigen_of_charpoly_pow_eq {al be : Type} [Fintype al] [DecidableEq al]
    [Fintype be] [DecidableEq be] {A : Matrix al al ℂ} {B : Matrix be be ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (a b : ℕ)
    (h : (Polynomial.X : Polynomial ℂ) ^ a * A.charpoly
      = (Polynomial.X : Polynomial ℂ) ^ b * B.charpoly)
    (g : ℝ → ℝ) (hg : g 0 = 0) :
    ∑ i, g (hA.eigenvalues i) = ∑ i, g (hB.eigenvalues i) := by
  classical
  set phi : ℂ → ℝ := fun z => g z.re with hphi
  have hzero : phi 0 = 0 := by rw [hphi]; simpa using hg
  have hne1 : ((Polynomial.X : Polynomial ℂ) ^ a * A.charpoly) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
  have hne2 : ((Polynomial.X : Polynomial ℂ) ^ b * B.charpoly) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
  have hroots : a • ({0} : Multiset ℂ) + A.charpoly.roots
      = b • ({0} : Multiset ℂ) + B.charpoly.roots := by
    have e1 := Polynomial.roots_mul hne1
    have e2 := Polynomial.roots_mul hne2
    rw [Polynomial.roots_pow, Polynomial.roots_X] at e1 e2
    rw [← e1, ← e2, h]
  have hz : ∀ k : ℕ, (((k • ({0} : Multiset ℂ)).map phi).sum) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ j ih => rw [succ_nsmul, Multiset.map_add, Multiset.sum_add, ih]; simp [hzero]
  have hsum := congrArg (fun t : Multiset ℂ => (t.map phi).sum) hroots
  simp only [Multiset.map_add, Multiset.sum_add, hz, zero_add] at hsum
  rw [roots_charpoly_eq hA, roots_charpoly_eq hB] at hsum
  simp only [Multiset.map_map, Function.comp] at hsum
  have hL : ∀ (i3 : Type) [Fintype i3] (e : i3 → ℝ),
      (((Finset.univ : Finset i3).val.map (fun i => phi (((e i : ℝ) : ℂ)))).sum)
        = ∑ i, g (e i) := by
    intro i3 _ e
    rw [← Finset.sum_eq_multiset_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [hphi]; simp)
  rw [hL al hA.eigenvalues, hL be hB.eigenvalues] at hsum
  exact hsum

/-- **Sylvester's identity, spectral form.**  `Yᴴ * Y` and `Y * Yᴴ` have the same nonzero
spectrum, so any `g` with `g 0 = 0` sums to the same value over the eigenvalues of each. -/
theorem sum_eigen_comm {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Y : Matrix m n ℂ) (g : ℝ → ℝ) (hg : g 0 = 0)
    (h1 : (Yᴴ * Y).IsHermitian) (h2 : (Y * Yᴴ).IsHermitian) :
    ∑ i, g (h1.eigenvalues i) = ∑ i, g (h2.eigenvalues i) :=
  sum_eigen_of_charpoly_pow_eq h1 h2 (Fintype.card m) (Fintype.card n)
    (Matrix.charpoly_mul_comm' Yᴴ Y) g hg

/-- **Padding with a zero block does not change the spectrum away from zero.** -/
theorem sum_eigen_fromBlocks {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {B : Matrix q q ℂ} (hB : B.IsHermitian)
    (hP : (Matrix.fromBlocks (0 : Matrix p p ℂ) 0 0 B).IsHermitian)
    (g : ℝ → ℝ) (hg : g 0 = 0) :
    ∑ i, g (hP.eigenvalues i) = ∑ i, g (hB.eigenvalues i) := by
  classical
  refine sum_eigen_of_charpoly_pow_eq hP hB 0 (Fintype.card p) ?_ g hg
  rw [pow_zero, one_mul, Matrix.charpoly_fromBlocks_zero₁₂]
  congr 1
  have : (0 : Matrix p p ℂ).charpoly = (Polynomial.X : Polynomial ℂ) ^ Fintype.card p := by
    rw [Matrix.charpoly, Matrix.charmatrix]
    simp [Matrix.det_diagonal]
  rw [this]

/-- **Fact (A).**  `tr √(Yᴴ Y) = tr √(Y Yᴴ)` for rectangular `Y`: the two have the same nonzero
singular values.  This is the form the fidelity identity needs, with both sides square but on
different index types. -/
theorem trace_cfc_sqrt_comm {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Y : Matrix m n ℂ) :
    (cfc Real.sqrt (Yᴴ * Y)).trace.re = (cfc Real.sqrt (Y * Yᴴ)).trace.re := by
  classical
  have h1 : (Yᴴ * Y).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Y
  have h2 : (Y * Yᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self Y
  rw [trace_cfc_re Real.sqrt h1, trace_cfc_re Real.sqrt h2]
  exact sum_eigen_comm Y Real.sqrt Real.sqrt_zero h1 h2

/-- The square corollary: the trace norm is invariant under the adjoint. -/
theorem traceNorm_conjTranspose {i2 : Type} [Fintype i2] [DecidableEq i2] (Y : Matrix i2 i2 ℂ) :
    QAlgorithms.traceNorm Yᴴ = QAlgorithms.traceNorm Y := by
  rw [QAlgorithms.traceNorm, QAlgorithms.traceNorm, Matrix.conjTranspose_conjTranspose]
  exact (trace_cfc_sqrt_comm Y).symm

/-- `tr √` of a matrix padded by a zero block is unchanged. -/
theorem trace_cfc_sqrt_fromBlocks {p q : Type} [Fintype p] [DecidableEq p] [Fintype q]
    [DecidableEq q] {B : Matrix q q ℂ} (hB : B.IsHermitian) :
    (cfc Real.sqrt (Matrix.fromBlocks (0 : Matrix p p ℂ) 0 0 B)).trace.re
      = (cfc Real.sqrt B).trace.re := by
  classical
  have hP : (Matrix.fromBlocks (0 : Matrix p p ℂ) 0 0 B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hB.eq]
    simp
  rw [trace_cfc_re Real.sqrt hP, trace_cfc_re Real.sqrt hB]
  exact sum_eigen_fromBlocks hB hP Real.sqrt Real.sqrt_zero

/-- Transposition does not change the spectrum. -/
theorem trace_cfc_sqrt_transpose {i2 : Type} [Fintype i2] [DecidableEq i2] {A : Matrix i2 i2 ℂ}
    (hA : A.IsHermitian) : (cfc Real.sqrt Aᵀ).trace.re = (cfc Real.sqrt A).trace.re := by
  classical
  have hT : (Aᵀ).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [← Matrix.conjTranspose_apply, hA.eq]
  rw [trace_cfc_re Real.sqrt hT, trace_cfc_re Real.sqrt hA]
  refine sum_eigen_of_charpoly_pow_eq hT hA 0 0 ?_ Real.sqrt Real.sqrt_zero
  rw [pow_zero, one_mul, one_mul, Matrix.charpoly_transpose]

/-- `star v ⬝ᵥ v` as a sum of squared moduli. -/
theorem dot_star_self {p : Type} [Fintype p] (v : p → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Pi.star_apply, RCLike.star_def, RCLike.conj_mul]

/-- **Contractions, in a usable form.** -/
theorem contraction_iff {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℂ) :
    Aᴴ * A ≤ 1 ↔ ∀ x : q → ℂ, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ∑ j, ‖x j‖ ^ 2 := by
  classical
  have hq : ∀ x : q → ℂ, star x ⬝ᵥ ((1 - Aᴴ * A) *ᵥ x)
      = ((((∑ j, ‖x j‖ ^ 2) - (∑ i, ‖(A *ᵥ x) i‖ ^ 2) : ℝ)) : ℂ) := by
    intro x
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, dot_star_self]
    have h2 : star x ⬝ᵥ ((Aᴴ * A) *ᵥ x) = ((∑ i, ‖(A *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
        dot_star_self]
    rw [h2, ← Complex.ofReal_sub]
  rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef]
  constructor
  · intro h x
    have hx := h.dotProduct_mulVec_nonneg x
    rw [hq x] at hx
    have := (Complex.le_def.mp hx).1
    simp only [Complex.zero_re, Complex.ofReal_re] at this
    linarith
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      simp
    · rw [hq x, Complex.le_def]
      refine ⟨?_, by simp only [Complex.zero_im, Complex.ofReal_im]⟩
      simp only [Complex.zero_re, Complex.ofReal_re]
      linarith [h x]

/-! ### Bridge to `WildeQIT.traceNorm` -/

theorem cfc_sqrt_eq_CFC_sqrt {i2 : Type} [Fintype i2] [DecidableEq i2] (X : Matrix i2 i2 ℂ)
    (hX : (0 : Matrix i2 i2 ℂ) ≤ X) :
    cfc Real.sqrt X = CFC.sqrt X := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real NNReal.sqrt X hX]
  refine cfc_congr ?_
  intro x hx
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hX hx
  simp only []
  rw [Real.coe_sqrt, Real.coe_toNNReal x hx0]

/-- The library's trace norm and `WildeQIT`'s are the same function. -/
theorem traceNorm_eq_wilde {i2 : Type} [Fintype i2] [DecidableEq i2] (M : Matrix i2 i2 ℂ) :
    QAlgorithms.traceNorm M = WildeQIT.traceNorm M := by
  rw [QAlgorithms.traceNorm, WildeQIT.traceNorm,
    cfc_sqrt_eq_CFC_sqrt _ (Matrix.posSemidef_conjTranspose_mul_self M).nonneg]

section RectDual

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem trace_fromBlocks (P : Matrix b b ℂ) (Q : Matrix b a ℂ) (R : Matrix a b ℂ)
    (T : Matrix a a ℂ) : (Matrix.fromBlocks P Q R T).trace = P.trace + T.trace := by
  rw [Matrix.trace, Matrix.trace, Matrix.trace, Fintype.sum_sum_type]
  simp [Matrix.diag_apply]

/-- `M` padded into a square matrix on `b ⊕ a`, with `Mᵀ` in the off-diagonal block. -/
def pad (M : Matrix a b ℂ) : Matrix (b ⊕ a) (b ⊕ a) ℂ :=
  Matrix.fromBlocks 0 Mᵀ 0 0

/-- A contraction `C : a → b` padded into a contraction on `b ⊕ a`. -/
def padC (C : Matrix a b ℂ) : Matrix (b ⊕ a) (b ⊕ a) ℂ :=
  Matrix.fromBlocks 0 0 C 0

theorem pad_mul_trace (M : Matrix a b ℂ) (V11 : Matrix b b ℂ) (V12 : Matrix b a ℂ)
    (V21 : Matrix a b ℂ) (V22 : Matrix a a ℂ) :
    (pad M * Matrix.fromBlocks V11 V12 V21 V22).trace = (Mᵀ * V21).trace := by
  rw [pad, Matrix.fromBlocks_multiply, trace_fromBlocks]
  simp

theorem overlap_eq (M : Matrix a b ℂ) (C : Matrix a b ℂ) :
    (Mᵀ * C).trace = ∑ i, ∑ j, C i j * M i j := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => mul_comm _ _))

theorem traceNorm_pad (M : Matrix a b ℂ) :
    QAlgorithms.traceNorm (pad M) = (cfc Real.sqrt (Mᴴ * M)).trace.re := by
  classical
  have hblk : (pad M)ᴴ * pad M
      = Matrix.fromBlocks (0 : Matrix b b ℂ) 0 0 ((Mᵀ)ᴴ * Mᵀ) := by
    rw [pad, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp
  have hT : (Mᵀ)ᴴ * Mᵀ = (M * Mᴴ)ᵀ := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      RCLike.star_def]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hherm : (M * Mᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
  rw [QAlgorithms.traceNorm, hblk, trace_cfc_sqrt_fromBlocks
    (by rw [hT]; exact (by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      rw [← Matrix.conjTranspose_apply, hherm.eq] : ((M * Mᴴ)ᵀ).IsHermitian)),
    hT, trace_cfc_sqrt_transpose hherm]
  exact (trace_cfc_sqrt_comm M).symm

theorem traceNorm_pad_wilde (M : Matrix a b ℂ) :
    WildeQIT.traceNorm (pad M) = (cfc Real.sqrt (Mᴴ * M)).trace.re := by
  rw [← traceNorm_eq_wilde, traceNorm_pad]

theorem padC_contraction {C : Matrix a b ℂ} (hC : Cᴴ * C ≤ 1) :
    (padC C)ᴴ * padC C ≤ 1 := by
  classical
  rw [contraction_iff]
  intro x
  have hx : x = Sum.elim (fun i => x (Sum.inl i)) (fun j => x (Sum.inr j)) := by
    funext s; cases s <;> rfl
  rw [hx, padC, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ j, ‖(C *ᵥ (fun i => x (Sum.inl i))) j‖ ^ 2 ≤ ∑ i, ‖x (Sum.inl i)‖ ^ 2 := by
    simpa using (contraction_iff C).mp hC (fun i => x (Sum.inl i))
  have h2 : (0 : ℝ) ≤ ∑ j, ‖x (Sum.inr j)‖ ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add]
  linarith

theorem unitary_block_contraction
    (U : Matrix (b ⊕ a) (b ⊕ a) ℂ) (hU : Uᴴ * U = 1) :
    (U.toBlocks₂₁)ᴴ * U.toBlocks₂₁ ≤ 1 := by
  classical
  have hUb : U = Matrix.fromBlocks U.toBlocks₁₁ U.toBlocks₁₂ U.toBlocks₂₁ U.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks U).symm
  rw [hUb, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one] at hU
  have h11 := (Matrix.fromBlocks_inj.mp hU).1
  rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef]
  have hsub : (1 : Matrix b b ℂ) - (U.toBlocks₂₁)ᴴ * U.toBlocks₂₁
      = (U.toBlocks₁₁)ᴴ * U.toBlocks₁₁ := by
    rw [← h11]; abel
  rw [hsub]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- **Fact (B): trace-norm duality for rectangular matrices, in bilinear form.**  The largest
value of `|Σ_{ij} C_{ij} M_{ij}|` over contractions `C` of the same shape as `M` is
`tr √(Mᴴ M)`, and it is attained. -/
theorem rect_dual (M : Matrix a b ℂ) :
    IsGreatest {t : ℝ | ∃ C : Matrix a b ℂ, Cᴴ * C ≤ 1 ∧ t = ‖∑ i, ∑ j, C i j * M i j‖}
      ((cfc Real.sqrt (Mᴴ * M)).trace.re) := by
  classical
  obtain ⟨⟨⟨U, hUmem, hUval⟩, -⟩, hub⟩ := BenyOreshkov.AQEC.traceNorm_dual (pad M)
  have hUU : Uᴴ * U = 1 := by
    have := hUmem
    rw [Matrix.mem_unitaryGroup_iff'] at this
    rwa [Matrix.star_eq_conjTranspose] at this
  constructor
  · refine ⟨U.toBlocks₂₁, unitary_block_contraction U hUU, ?_⟩
    have hb : (pad M * U).trace = (Mᵀ * U.toBlocks₂₁).trace := by
      conv_lhs => rw [show U = Matrix.fromBlocks U.toBlocks₁₁ U.toBlocks₁₂ U.toBlocks₂₁
        U.toBlocks₂₂ from (Matrix.fromBlocks_toBlocks U).symm]
      exact pad_mul_trace M _ _ _ _
    rw [← traceNorm_pad_wilde M, hUval, hb, overlap_eq M U.toBlocks₂₁]
  · rintro t ⟨C, hC, rfl⟩
    have hb : (pad M * padC C).trace = (Mᵀ * C).trace := by
      rw [padC]; exact pad_mul_trace M 0 0 C 0
    rw [← overlap_eq M C, ← hb, ← traceNorm_pad_wilde M]
    exact hub (padC C) (padC_contraction hC)

end RectDual

section Uhlmann

variable {X Y Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y']

/-- The amplitude matrix of a bipartite vector. -/
def amp (psi : X × Y → ℂ) : Matrix X Y ℂ := Matrix.of fun x y => psi (x, y)

/-- The reduced operator of a (possibly unnormalised) pure state is `Ψ Ψᴴ`. -/
theorem partialTraceRight_vecMulVec (psi : X × Y → ℂ) :
    WildeQIT.partialTraceRight (Matrix.vecMulVec psi (star psi)) = amp psi * (amp psi)ᴴ := by
  ext x x'
  rw [WildeQIT.partialTraceRight, Matrix.mul_apply]
  simp [Matrix.vecMulVec_apply, amp, Matrix.conjTranspose_apply, Pi.star_apply, RCLike.star_def]

/-- `cfc √` of a positive semidefinite matrix is positive semidefinite. -/
theorem cfc_sqrt_posSemidef {i2 : Type} [Fintype i2] [DecidableEq i2] {R : Matrix i2 i2 ℂ}
    (hR : R.PosSemidef) : (cfc Real.sqrt R).PosSemidef := by
  rw [cfc_sqrt_eq_CFC_sqrt R hR.nonneg]
  exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)

/-- `√R · √R = R`. -/
theorem cfc_sqrt_mul_self {i2 : Type} [Fintype i2] [DecidableEq i2] {R : Matrix i2 i2 ℂ}
    (hR : R.PosSemidef) : cfc Real.sqrt R * cfc Real.sqrt R = R := by
  rw [← cfc_mul Real.sqrt Real.sqrt R (by fun_prop) (by fun_prop)]
  rw [show cfc (fun x : ℝ => Real.sqrt x * Real.sqrt x) R = cfc (id : ℝ → ℝ) R from by
    refine cfc_congr ?_
    intro x hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hR.nonneg hx
    simp only [id]
    exact Real.mul_self_sqrt hx0]
  exact cfc_id ℝ R

/-- **The fidelity identity.**  `√F(ΨΨᴴ, ΦΦᴴ) = tr √(MᴴM)` for `M = Ψᴴ Φ`. -/
theorem rootFidelity_eq (Psi : Matrix X Y ℂ) (Phi : Matrix X Y' ℂ) :
    QAlgorithms.rootFidelity (Psi * Psiᴴ) (Phi * Phiᴴ)
      = (cfc Real.sqrt ((Psiᴴ * Phi)ᴴ * (Psiᴴ * Phi))).trace.re := by
  classical
  have hrho : (Psi * Psiᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Psi
  set S : Matrix X X ℂ := cfc Real.sqrt (Psi * Psiᴴ) with hSdef
  have hS : Sᴴ = S := (cfc_sqrt_posSemidef hrho).1.eq
  have hSS : S * S = Psi * Psiᴴ := cfc_sqrt_mul_self hrho
  have h1 : (S * Phi)ᴴ * (S * Phi) = (Psiᴴ * Phi)ᴴ * (Psiᴴ * Phi) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS,
      Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S S Phi, hSS]
    simp only [← Matrix.mul_assoc]
  have h2 : (S * Phi) * (S * Phi)ᴴ = S * (Phi * Phiᴴ) * S := by
    rw [Matrix.conjTranspose_mul, hS]
    simp only [← Matrix.mul_assoc]
  rw [QAlgorithms.rootFidelity, ← hSdef, ← h2, ← h1]
  exact (trace_cfc_sqrt_comm (S * Phi)).symm

/-- **Uhlmann's theorem, contraction form.** -/
theorem uhlmann_main (psi : X × Y → ℂ) (phi : X × Y' → ℂ) :
    IsGreatest
      {t : ℝ | ∃ C : Matrix Y Y' ℂ, Cᴴ * C ≤ 1 ∧
        t = ‖∑ x, ∑ y, ∑ y', star (psi (x, y)) * C y y' * phi (x, y')‖}
      (QAlgorithms.rootFidelity (WildeQIT.partialTraceRight (Matrix.vecMulVec psi (star psi)))
        (WildeQIT.partialTraceRight (Matrix.vecMulVec phi (star phi)))) := by
  classical
  rw [partialTraceRight_vecMulVec, partialTraceRight_vecMulVec, rootFidelity_eq]
  have hov : ∀ C : Matrix Y Y' ℂ,
      (∑ x, ∑ y, ∑ y', star (psi (x, y)) * C y y' * phi (x, y'))
        = ∑ y, ∑ y', C y y' * ((amp psi)ᴴ * amp phi) y y' := by
    intro C
    have hterm : ∀ (y : Y) (y' : Y'), C y y' * ((amp psi)ᴴ * amp phi) y y'
        = ∑ x, star (psi (x, y)) * C y y' * phi (x, y') := by
      intro y y'
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [amp, Matrix.of_apply, Matrix.conjTranspose_apply, RCLike.star_def]
      ring
    rw [Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ => hterm y y'))]
    have hL : (∑ x, ∑ y, ∑ y', star (psi (x, y)) * C y y' * phi (x, y'))
        = ∑ x, ∑ q : Y × Y', star (psi (x, q.1)) * C q.1 q.2 * phi (x, q.2) := by
      simp [Fintype.sum_prod_type]
    have hR : (∑ y, ∑ y', ∑ x, star (psi (x, y)) * C y y' * phi (x, y'))
        = ∑ q : Y × Y', ∑ x, star (psi (x, q.1)) * C q.1 q.2 * phi (x, q.2) := by
      simp [Fintype.sum_prod_type]
    rw [hL, hR, Finset.sum_comm]
  have hset : {t : ℝ | ∃ C : Matrix Y Y' ℂ, Cᴴ * C ≤ 1 ∧
        t = ‖∑ x, ∑ y, ∑ y', star (psi (x, y)) * C y y' * phi (x, y')‖}
      = {t : ℝ | ∃ C : Matrix Y Y' ℂ, Cᴴ * C ≤ 1 ∧
        t = ‖∑ y, ∑ y', C y y' * ((amp psi)ᴴ * amp phi) y y'‖} := by
    ext t
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨C, hC, rfl⟩; exact ⟨C, hC, by rw [hov C]⟩
    · rintro ⟨C, hC, rfl⟩; exact ⟨C, hC, by rw [hov C]⟩
  rw [hset]
  exact rect_dual ((amp psi)ᴴ * amp phi)

end Uhlmann

end UHL

end

-- ===== the target theorem, at top level =====

noncomputable section

open Matrix QAlgorithms WildeQIT

open scoped MatrixOrder

/-- Uhlmann's theorem, contraction form: the root fidelity of the reduced operators of two
purifications is the largest overlap over contractions between the purifying systems. -/
theorem solution {X Y Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Y'] [DecidableEq Y'] (ψ : X × Y → ℂ) (φ : X × Y' → ℂ) :
    IsGreatest
      {t : ℝ | ∃ C : Matrix Y Y' ℂ, Cᴴ * C ≤ 1 ∧
        t = ‖∑ x, ∑ y, ∑ y', star (ψ (x, y)) * C y y' * φ (x, y')‖}
      (rootFidelity (partialTraceRight (vecMulVec ψ (star ψ)))
        (partialTraceRight (vecMulVec φ (star φ)))) :=
  UHL.uhlmann_main ψ φ

end
