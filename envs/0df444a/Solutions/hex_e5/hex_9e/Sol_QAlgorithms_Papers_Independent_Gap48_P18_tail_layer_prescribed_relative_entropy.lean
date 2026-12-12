-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P18.tail_layer_prescribed_relative_entropy
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:14:06.069849+00:00
-- url     : https://prove2.me/submissions/7ac8bcbf-0530-4b26-b707-5de2f027ebf1

import Definitions.hex_7a.hex_57.Def_QAlgorithms_Papers_Independent_Gap48_P18

noncomputable section

open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator ComplexOrder
open Matrix Finset
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity IsTraceClass NuclearExpansion)
open QAlgorithms.Papers.Independent.Frontier18.P07
  (finiteEntropy finiteRelativeEntropy extendedEntropyNats extendedRelativeEntropyNats)
open QAlgorithms.Papers.Independent.Gap48.P18
  (Diagonal layer tailLayer stateEntropyNats stateRelativeEntropyNats)

namespace TailLayerProof

attribute [local instance] Classical.propDecidable Classical.decEq

set_option backward.isDefEq.respectTransparency false

private def diagonalReal {ι : Type*} [DecidableEq ι] (p : ι → ℝ) : Matrix ι ι ℂ :=
  diagonal fun i => (p i : ℂ)

private theorem hermitian_diagonalReal {ι : Type*} [DecidableEq ι] (p : ι → ℝ) :
    (diagonalReal p).IsHermitian := by
  rw [IsHermitian, diagonalReal, diagonal_conjTranspose]
  congr 1
  funext i
  simp

private theorem interpolate_finite (f : ℝ → ℝ) {S : Set ℝ} (hS : S.Finite) :
    ∃ q : Polynomial ℝ, Set.EqOn q.eval f S := by
  refine ⟨Lagrange.interpolate hS.toFinset id f, fun x hx => ?_⟩
  exact Lagrange.eval_interpolate_at_node f (fun _ _ _ _ e => e) (hS.mem_toFinset.mpr hx)

private theorem cfc_diagonalReal {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ) (p : ι → ℝ) :
    cfc f (diagonalReal p) = diagonalReal fun i => f (p i) := by
  let φ : (ι → ℝ) →ₐ[ℝ] Matrix ι ι ℂ :=
    (diagonalAlgHom ℝ).comp
      (AlgHom.pi fun i : ι => (Algebra.ofId ℝ ℂ).comp (Pi.evalAlgHom ℝ (fun _ : ι => ℝ) i))
  obtain ⟨q, hq⟩ := interpolate_finite f ((diagonalReal p).finite_real_spectrum.union (Set.finite_range p))
  have hc : cfc f (diagonalReal p) = q.aeval (diagonalReal p) :=
    (cfc_congr fun x hx => (hq (Or.inl hx)).symm).trans
      (cfc_polynomial q _ (hermitian_diagonalReal p).isSelfAdjoint)
  rw [hc]
  change q.aeval (φ p) = φ (fun i => f (p i))
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_pi_apply]
  congr with i
  rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
  exact hq (Or.inr ⟨i, rfl⟩)

private theorem cfc_xlogx {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    cfc (fun x : ℝ => x * Real.log x) A = A * cfc Real.log A := by
  calc
    _ = cfc (id : ℝ → ℝ) A * cfc Real.log A :=
      cfc_mul id Real.log A continuousOn_id (A.finite_real_spectrum.continuousOn Real.log)
    _ = _ := congrArg (fun B => B * cfc Real.log A) (cfc_id ℝ A hA.isSelfAdjoint)

private theorem trace_diagonalReal_re {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    (diagonalReal p).trace.re = ∑ i, p i := by
  simp [diagonalReal, Complex.re_sum]

private theorem diagonal_coe_state (sigma : State ℕ) (hdiag : Diagonal sigma) :
    sigma.coefficients = diagonalReal fun i => (sigma.coefficients i i).re := by
  ext i j
  by_cases hij : i = j
  · subst j
    have hi := (sigma.density.2.1 {i} (fun _ => 1)).1
    simpa [diagonalReal, Complex.ext_iff] using hi
  · simp [diagonalReal, hij, hdiag i j hij]

private theorem diagonal_prob (sigma : State ℕ) (i : ℕ) :
    0 ≤ (sigma.coefficients i i).re := by
  simpa using (sigma.density.2.1 {i} (fun _ => 1)).2

private def compress (A : Matrix ℕ ℕ ℂ) (s : Finset ℕ) : Matrix s s ℂ :=
  A.submatrix Subtype.val Subtype.val

private theorem compress_diagonalReal (p : ℕ → ℝ) (s : Finset ℕ) :
    compress (diagonalReal p) s = diagonalReal fun i : s => p i := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [compress, diagonalReal]
  · have h' : (i : ℕ) ≠ (j : ℕ) := fun eq => h (Subtype.ext eq)
    simp [compress, diagonalReal, h, h']

private theorem finite_entropy_diagonal {ι : Type} [Fintype ι] [d₀ : DecidableEq ι]
    (d : DecidableEq ι) (p : ι → ℝ) :
    @finiteEntropy ι _ d (@diagonalReal ι d₀ p) = ENNReal.ofReal
      ((∑ i, p i) * Real.log (∑ i, p i) + ∑ i, Real.negMulLog (p i)) := by
  have hd : d = d₀ := Subsingleton.elim _ _
  rw [hd]
  clear hd d
  unfold finiteEntropy
  rw [← cfc_xlogx _ (hermitian_diagonalReal p), cfc_diagonalReal]
  simp [trace_diagonalReal_re, Real.negMulLog_eq_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem exists_large_tail (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (hnorm : ∑' i, p i = 1) (hinf : extendedEntropyNats (diagonalReal p) = ⊤)
    (n : ℕ) (c : ℝ≥0) :
    ∃ b : Finset ℕ, (∀ i ∈ b, n ≤ i + 1) ∧
      (c : ℝ) + 1 < ∑ i ∈ b, Real.negMulLog (p i) := by
  have hm (s : Finset ℕ) : ∑ i ∈ s, p i ≤ 1 :=
    hnorm ▸ Summable.sum_le_tsum s (fun i _ => hp i) hs
  have he (i : ℕ) : 0 ≤ Real.negMulLog (p i) :=
    Real.negMulLog_nonneg (hp i) (by simpa using hm {i})
  let head := ∑ i ∈ range n, Real.negMulLog (p i)
  let bound : ℝ := (c : ℝ) + 1 + head
  have hx : ENNReal.ofReal bound < extendedEntropyNats (diagonalReal p) := by
    rw [hinf]
    exact ENNReal.ofReal_lt_top
  unfold extendedEntropyNats at hx
  obtain ⟨s, hslt⟩ := lt_iSup_iff.mp hx
  change ENNReal.ofReal bound < @finiteEntropy _ _
    (@Subtype.instDecidableEq ℕ (fun i => i ∈ s) (Classical.decEq ℕ))
      (compress (diagonalReal p) s) at hslt
  rw [compress_diagonalReal, finite_entropy_diagonal,
    ENNReal.ofReal_lt_ofReal_iff'] at hslt
  have hgt := hslt.1
  have hmass : (∑ i : s, p i) = ∑ i ∈ s, p i := sum_coe_sort s p
  have hlog : (∑ i : s, Real.negMulLog (p i)) = ∑ i ∈ s, Real.negMulLog (p i) :=
    sum_coe_sort s (fun i => Real.negMulLog (p i))
  rw [hmass, hlog] at hgt
  have hh : (∑ i ∈ s.filter (fun i => i + 1 < n), Real.negMulLog (p i)) ≤ head :=
    sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_range.mpr (by have := (mem_filter.mp hi).2; omega))
      (fun i _ _ => he i)
  have hsplit := sum_filter_add_sum_filter_not s (fun i => i + 1 < n)
    (fun i => Real.negMulLog (p i))
  have hz := Real.mul_log_nonpos (sum_nonneg fun i _ => hp i) (hm s)
  refine ⟨s.filter (fun i => ¬ i + 1 < n), fun i hi => le_of_not_gt (mem_filter.mp hi).2, ?_⟩
  linarith only [hgt, hh, hsplit, hz, show bound = (c : ℝ) + 1 + head from rfl]

private def blockWeight (p : ℕ → ℝ) (b : Finset ℕ) (i : ℕ) : ℝ :=
  if i ∈ b then p i else 0

private def activeVector (p : ℕ → ℝ) (b : Finset ℕ) (t : ℝ) (i : ℕ) : ℂ :=
  (Real.sqrt (t * blockWeight p b i) : ℂ)

private def diagWeight (p : ℕ → ℝ) (b : Finset ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  p i - t * blockWeight p b i

private def coherent (p : ℕ → ℝ) (b : Finset ℕ) (t : ℝ) : Matrix ℕ ℕ ℂ :=
  vecMulVec (activeVector p b t) (star (activeVector p b t)) + diagonalReal (diagWeight p b t)

private theorem active_zero {p : ℕ → ℝ} {b : Finset ℕ} (t : ℝ) {i : ℕ} (hi : i ∉ b) :
    activeVector p b t i = 0 := by
  simp [activeVector, blockWeight, hi]

private theorem coherent_zero (p : ℕ → ℝ) (b : Finset ℕ) : coherent p b 0 = diagonalReal p := by
  ext i j
  simp [coherent, vecMulVec_apply, activeVector, diagonalReal, diagWeight]

private theorem coherent_offdiag (p : ℕ → ℝ) (b : Finset ℕ) (t : ℝ) {i j : ℕ}
    (hij : i ≠ j) (hout : i ∉ b ∨ j ∉ b) : coherent p b t i j = 0 := by
  rcases hout with hi | hj
  · simp [coherent, vecMulVec_apply, active_zero t hi, diagonalReal, hij]
  · simp [coherent, vecMulVec_apply, active_zero t hj, diagonalReal, hij, Pi.star_apply]

private theorem blockWeight_nonneg {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (b : Finset ℕ) (i : ℕ) :
    0 ≤ blockWeight p b i := by
  unfold blockWeight
  split <;> simp [hp]

private theorem diagWeight_bounds {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (b : Finset ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) : 0 ≤ diagWeight p b t i ∧ diagWeight p b t i ≤ p i := by
  refine ⟨?_, sub_le_self _ (mul_nonneg ht.1 (blockWeight_nonneg hp b i))⟩
  by_cases hi : i ∈ b
  · simpa [diagWeight, blockWeight, hi, sub_nonneg] using mul_le_of_le_one_left (hp i) ht.2
  · simpa [diagWeight, blockWeight, hi] using hp i

private theorem coherent_diag {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (b : Finset ℕ) {t : ℝ}
    (ht : 0 ≤ t) (i : ℕ) : coherent p b t i i = (p i : ℂ) := by
  simp only [coherent, Matrix.add_apply, vecMulVec_apply, activeVector, Pi.star_apply,
    Complex.star_def, Complex.conj_ofReal, diagonalReal, diagonal_apply_eq, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (mul_nonneg ht (blockWeight_nonneg hp b i)), ← Complex.ofReal_add]
  congr 1
  unfold diagWeight
  ring

private theorem compress_pos (p : ℕ → ℝ) (b s : Finset ℕ) (hp : ∀ i, 0 ≤ p i)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : (compress (coherent p b t) s).PosSemidef := by
  have eq : compress (coherent p b t) s =
      vecMulVec (fun i : s => activeVector p b t i) (star (fun i : s => activeVector p b t i)) +
      diagonalReal (fun i : s => diagWeight p b t i) := by
    simp only [compress, coherent, Matrix.submatrix_add]
    change _ + compress (diagonalReal (diagWeight p b t)) s = _
    rw [compress_diagonalReal]
    rfl
  rw [eq]
  refine (posSemidef_vecMulVec_self_star _).add (posSemidef_diagonal_iff.mpr fun i => ?_)
  exact_mod_cast (diagWeight_bounds hp b ht i).1

private def nuclearVector (p : ℕ → ℝ) (b : Finset ℕ) (t : ℝ) : ℕ → Hilbert ℕ
  | 0 => ∑ i ∈ b, lp.single 2 i (activeVector p b t i)
  | k + 1 => lp.single 2 k (Real.sqrt (diagWeight p b t k) : ℂ)

private theorem nuclearVector_zero (p : ℕ → ℝ) (b : Finset ℕ) (t : ℝ) (j : ℕ) :
    nuclearVector p b t 0 j = activeVector p b t j := by
  rw [nuclearVector, lp.coeFn_sum]
  by_cases h : j ∈ b
  · simp [Finset.sum_apply, lp.single_apply, Pi.single_apply, h]
  · simp [Finset.sum_apply, lp.single_apply, Pi.single_apply, h, active_zero t h]

private theorem traceClass_coherent (p : ℕ → ℝ) (b : Finset ℕ) (hp : ∀ i, 0 ≤ p i)
    (hs : Summable p) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsTraceClass (coherent p b t) := by
  let v := nuclearVector p b t
  have hsD : Summable (diagWeight p b t) :=
    hs.of_nonneg_of_le (fun i => (diagWeight_bounds hp b ht i).1)
      (fun i => (diagWeight_bounds hp b ht i).2)
  have hv : Summable (fun k => ‖v k‖ * ‖v k‖) := by
    rw [← summable_nat_add_iff 1]
    suffices (fun k => ‖v (k + 1)‖ * ‖v (k + 1)‖) = diagWeight p b t by simpa only [this] using hsD
    funext k
    simp [v, nuclearVector, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.mul_self_sqrt (diagWeight_bounds hp b ht k).1]
  refine ⟨⟨v, v, hv, fun i j => ?_⟩⟩
  have htj : (∑' k : ℕ, v (k + 1) i * star (v (k + 1) j)) = diagonalReal (diagWeight p b t) i j := by
    rw [tsum_eq_single i]
    · by_cases h : j = i
      · subst j
        simp [v, nuclearVector, diagonalReal,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (diagWeight_bounds hp b ht i).1]
      · simp [v, nuclearVector, lp.single_apply, h, diagonalReal, Ne.symm h]
    · intro k hk
      rw [show v (k + 1) i = 0 from lp.single_apply_ne 2 k _ (Ne.symm hk), zero_mul]
  have hf (k : ℕ) : ‖v k i * star (v k j)‖ ≤ ‖v k‖ * ‖v k‖ := by
    rw [norm_mul, norm_star]
    exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) _ _) (lp.norm_apply_le_norm (by norm_num) _ _)
      (norm_nonneg _) (norm_nonneg _)
  have hsC : Summable (fun k => v k i * star (v k j)) := hv.of_norm_bounded hf
  rw [← hsC.sum_add_tsum_nat_add 1, sum_range_one, htj]
  simp [coherent, vecMulVec_apply, Pi.star_apply, v, nuclearVector_zero]

private def coherentState (p : ℕ → ℝ) (b : Finset ℕ) (hp : ∀ i, 0 ≤ p i)
    (hs : Summable p) (hnorm : ∑' i, p i = 1) (t : Set.Icc (0 : ℝ) 1) : State ℕ := by
  refine ⟨coherent p b t, traceClass_coherent p b hp hs t.2, ?_, ?_, ?_⟩
  · intro s z
    have h := (posSemidef_iff_dotProduct_mulVec.mp (compress_pos p b s hp t.2)).2 (fun i : s => z i)
    have he : (star (fun i : s => z i) ⬝ᵥ compress (coherent p b t) s *ᵥ (fun i : s => z i)) =
        ∑ i ∈ s, ∑ j ∈ s, star (z i) * coherent p b t i j * z j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← mul_assoc, Pi.star_apply,
        compress, submatrix_apply, ← sum_coe_sort s]
    rw [he, Complex.nonneg_iff] at h
    exact ⟨h.2.symm, h.1⟩
  · simpa only [coherent_diag hp b t.2.1, Complex.ofReal_re] using hs
  · simpa only [coherent_diag hp b t.2.1, Complex.ofReal_re] using hnorm

/-- On the fixed-diagonal layer the relative entropy of a finite compression is
its trace of `x log x` minus the diagonal trace of `x log x`. -/
private def defect {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  (cfc (fun x : ℝ => x * Real.log x) A).trace.re -
    ∑ i, (A i i).re * Real.log (A i i).re

private theorem defect_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    defect (diagonalReal p) = 0 := by
  unfold defect
  rw [cfc_diagonalReal, trace_diagonalReal_re]
  simp [diagonalReal]

private theorem finite_relative_defect {ι : Type} [Fintype ι] [d₀ : DecidableEq ι] (A : Matrix ι ι ℂ) (p : ι → ℝ)
    (hA : A.IsHermitian) (hdiag : ∀ i, A i i = (p i : ℂ))
    (hcol : ∀ j, p j = 0 → ∀ i, A i j = 0) :
    finiteRelativeEntropy A (diagonalReal p) = ENNReal.ofReal (defect A) := by
  have hker : LinearMap.ker (diagonalReal p).mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    funext i
    simp only [mulVec, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : p j = 0
    · simp [hcol j h i]
    · have hj := congrFun hv j
      rw [diagonalReal, mulVec_diagonal, Pi.zero_apply] at hj
      have hc : (p j : ℂ) ≠ 0 := by exact_mod_cast h
      rw [(mul_eq_zero.mp hj).resolve_left hc, mul_zero]
  have htr : (diagonalReal p).trace.re = A.trace.re := by
    rw [trace_diagonalReal_re]
    simp [Matrix.trace, diag_apply, Complex.re_sum, hdiag]
  have hlog : (A * cfc Real.log (diagonalReal p)).trace.re =
      ∑ i, (A i i).re * Real.log (A i i).re := by
    rw [cfc_diagonalReal]
    simp [diagonalReal, Matrix.trace, diag_apply, Complex.re_sum,
      mul_diagonal, hdiag, ← Complex.ofReal_mul]
  simp only [finiteRelativeEntropy, if_pos hker, defect]
  rw [cfc_xlogx _ hA]
  congr 1
  simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re, hlog, htr]
  ring

private def blockHom {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    (Matrix ι ι ℂ × Matrix κ κ ℂ) →ₐ[ℝ] Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ where
  toFun x := fromBlocks x.1 0 0 x.2
  map_zero' := by ext i j; cases i <;> cases j <;> rfl
  map_one' := fromBlocks_one
  map_add' x y := by simp [fromBlocks_add]
  map_mul' x y := by simp [fromBlocks_multiply]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_one, Prod.snd_one]
    simpa only [smul_zero, fromBlocks_one] using
      (fromBlocks_smul r (1 : Matrix ι ι ℂ) (0 : Matrix ι κ ℂ) (0 : Matrix κ ι ℂ) 1).symm

private theorem cfc_blocks {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (f : ℝ → ℝ) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    cfc f (fromBlocks A 0 0 B) = fromBlocks (cfc f A) 0 0 (cfc f B) := by
  let φ := blockHom (ι := ι) (κ := κ)
  let C := fromBlocks A 0 0 B
  have hC : C.IsHermitian := by
    simp [C, IsHermitian, fromBlocks_conjTranspose, hA.eq, hB.eq]
  obtain ⟨q, hq⟩ := interpolate_finite f
    ((A.finite_real_spectrum.union B.finite_real_spectrum).union C.finite_real_spectrum)
  have ha : cfc f A = q.aeval A :=
    (cfc_congr fun x hx => (hq (Or.inl (Or.inl hx))).symm).trans (cfc_polynomial q A hA)
  have hb : cfc f B = q.aeval B :=
    (cfc_congr fun x hx => (hq (Or.inl (Or.inr hx))).symm).trans (cfc_polynomial q B hB)
  have hc : cfc f C = q.aeval C :=
    (cfc_congr fun x hx => (hq (Or.inr hx)).symm).trans (cfc_polynomial q C hC)
  change cfc f C = φ (cfc f A, cfc f B)
  rw [ha, hb, hc]
  change q.aeval (φ (A, B)) = φ (q.aeval A, q.aeval B)
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_prod_apply]

private theorem defect_blocks {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    defect (fromBlocks A 0 0 B) = defect A + defect B := by
  simp only [defect, cfc_blocks _ hA hB, Matrix.trace, diag_apply, Fintype.sum_sum_type,
    fromBlocks_apply₁₁, fromBlocks_apply₂₂, Complex.add_re]
  ring

private theorem defect_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    defect (reindex e e A) = defect A := by
  let φ : Matrix ι ι ℂ →⋆ₐ[ℝ] Matrix κ κ ℂ :=
    { (reindexAlgEquiv ℝ ℂ e).toAlgHom with
      map_star' := fun M => (conjTranspose_reindex e e M).symm }
  change defect (φ A) = defect A
  unfold defect
  rw [← φ.map_cfc _ A (A.finite_real_spectrum.continuousOn _)
    φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional hA (hA.isSelfAdjoint.map φ)]
  simp only [Matrix.trace, diag_apply]
  change ((∑ i : κ, cfc (fun x : ℝ => x * Real.log x) A (e.symm i) (e.symm i)) : ℂ).re -
    (∑ i : κ, (A (e.symm i) (e.symm i)).re * Real.log (A (e.symm i) (e.symm i)).re) = _
  have ht := e.symm.sum_comp (fun i => cfc (fun x : ℝ => x * Real.log x) A i i)
  have hd := e.symm.sum_comp (fun i => (A i i).re * Real.log (A i i).re)
  exact congrArg₂ (fun (a : ℂ) (b : ℝ) => a.re - b) ht hd

private theorem coherent_zero_column (p : ℕ → ℝ) (b : Finset ℕ) (t : ℝ) {j : ℕ}
    (hj : p j = 0) (i : ℕ) : coherent p b t i j = 0 := by
  have hweight : blockWeight p b j = 0 := by simp [blockWeight, hj]
  have hdiag : diagWeight p b t j = 0 := by simp [diagWeight, hj, hweight]
  have hvec : activeVector p b t j = 0 := by simp [activeVector, hweight]
  by_cases h : i = j
  · subst i
    simp [coherent, vecMulVec_apply, Pi.star_apply, hvec, diagonalReal, hdiag]
  · simp [coherent, vecMulVec_apply, Pi.star_apply, hvec, diagonalReal, h]

private theorem relative_coherent (p : ℕ → ℝ) (b s : Finset ℕ) (hp : ∀ i, 0 ≤ p i)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (d : DecidableEq ↥s) :
    @finiteRelativeEntropy _ _ d (compress (coherent p b t) s) (compress (diagonalReal p) s) =
      ENNReal.ofReal (@defect _ _ (@Subtype.instDecidableEq ℕ (fun i => i ∈ s) instDecidableEqNat)
        (compress (coherent p b t) s)) := by
  have hd : d = @Subtype.instDecidableEq ℕ (fun i => i ∈ s) instDecidableEqNat := Subsingleton.elim _ _
  rw [hd]
  clear hd d
  rw [compress_diagonalReal]
  exact finite_relative_defect _ _ (compress_pos p b s hp ht).isHermitian
    (fun i => coherent_diag hp b ht.1 i) (fun j hj i => coherent_zero_column p b t hj i)

/-- The coordinates outside the perturbed block contribute a diagonal summand,
whose entropy defect is zero. -/
private theorem defect_intersection (p : ℕ → ℝ) (b s : Finset ℕ) (hp : ∀ i, 0 ≤ p i)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    defect (compress (coherent p b t) s) =
      defect (compress (coherent p b t) (s.filter fun i => i ∈ b)) := by
  let r := s.filter fun i => i ∈ b
  let q := {i : s // (i : ℕ) ∉ b}
  let e₁ : (↥r) ≃ {i : s // (i : ℕ) ∈ b} :=
    { toFun i := ⟨⟨i, (mem_filter.mp i.2).1⟩, (mem_filter.mp i.2).2⟩
      invFun i := ⟨i.1, mem_filter.mpr ⟨i.1.2, i.2⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let e : (↥r ⊕ q) ≃ ↥s := (Equiv.sumCongr e₁ (Equiv.refl q)).trans
    (Equiv.sumCompl fun i : s => (i : ℕ) ∈ b)
  let A := compress (coherent p b t) r
  let B := diagonalReal fun i : q => p i.1
  have he : reindex e.symm e.symm (compress (coherent p b t) s) = fromBlocks A 0 0 B := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j =>
        exact coherent_offdiag p b t (fun h => j.2 (h ▸ (mem_filter.mp i.2).2)) (Or.inr j.2)
    | inr i =>
      cases j with
      | inl j =>
        exact coherent_offdiag p b t (fun h => i.2 (h.symm ▸ (mem_filter.mp j.2).2)) (Or.inl i.2)
      | inr j =>
        change coherent p b t i.1 j.1 = B i j
        by_cases h : i = j
        · subst j
          simpa [B, diagonalReal] using coherent_diag hp b ht.1 i.1
        · have h' : (i.1 : ℕ) ≠ (j.1 : ℕ) := fun hh => h (Subtype.ext (Subtype.ext hh))
          simp [B, diagonalReal, h, coherent_offdiag p b t h' (Or.inl i.2)]
  rw [← defect_reindex e.symm (compress_pos p b s hp ht).isHermitian, he,
    defect_blocks (compress_pos p b r hp ht).isHermitian (hermitian_diagonalReal _), defect_diagonal,
    add_zero]

private theorem defect_pure_block (p : ℕ → ℝ) (b : Finset ℕ) (hp : ∀ i, 0 ≤ p i) :
    defect (compress (coherent p b 1) b) =
      (∑ i ∈ b, p i) * Real.log (∑ i ∈ b, p i) + ∑ i ∈ b, Real.negMulLog (p i) := by
  let u : b → ℂ := fun i => Real.sqrt (p i)
  let A := vecMulVec u (star u)
  let mass := ∑ i ∈ b, p i
  have hA : A.IsHermitian := (posSemidef_vecMulVec_self_star u).isHermitian
  have heq : compress (coherent p b 1) b = A := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [compress, coherent, vecMulVec_apply, A, u, activeVector, blockWeight,
        diagWeight, diagonalReal, i.2]
    · have h' : (i : ℕ) ≠ (j : ℕ) := fun hh => h (Subtype.ext hh)
      simp [compress, coherent, vecMulVec_apply, A, u, activeVector, blockWeight,
        diagWeight, diagonalReal, i.2, j.2, h']
  have hdot : star u ⬝ᵥ u = (mass : ℂ) := by
    simp only [dotProduct, Pi.star_apply, u, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, fun i : b => Real.mul_self_sqrt (hp i), mass, Complex.ofReal_sum]
    exact sum_coe_sort b (fun i => (p i : ℂ))
  have hsquare : A ^ 2 = mass • A := by
    rw [pow_two, show A = vecMulVec u (star u) from rfl, vecMulVec_mul_vecMulVec, hdot]
    ext i j
    simp [vecMulVec_apply, Complex.real_smul, mul_left_comm]
  have hcSq : cfc (fun x : ℝ => x ^ (2 : ℕ)) A = cfc (fun x : ℝ => mass * x) A :=
    (cfc_pow_id A 2 hA.isSelfAdjoint).trans
      (hsquare.trans (cfc_const_mul_id mass A hA.isSelfAdjoint).symm)
  have hs := eqOn_of_cfc_eq_cfc hcSq (by fun_prop) (by fun_prop) hA.isSelfAdjoint
  have hcalc : cfc (fun x : ℝ => x * Real.log x) A = Real.log mass • A := by
    rw [← cfc_const_mul_id (Real.log mass) A hA]
    apply cfc_congr
    intro x hx
    have hxs : x ^ 2 = mass * x := hs hx
    have h : x * (x - mass) = 0 := by
      calc
        x * (x - mass) = x ^ 2 - mass * x := by ring
        _ = 0 := by rw [hxs, sub_self]
    rcases mul_eq_zero.mp h with hz | hm
    · simp [hz]
    · simp [sub_eq_zero.mp hm, mul_comm]
  have htr : A.trace.re = mass := by
    simp only [← heq, trace, diag_apply, compress, submatrix_apply,
      coherent_diag hp b zero_le_one, Complex.re_sum, Complex.ofReal_re, mass, sum_coe_sort b]
  unfold defect
  rw [heq, hcalc, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.ofReal_re, htr]
  have hlog : (∑ i : b, p i * Real.log (p i)) = ∑ i ∈ b, p i * Real.log (p i) :=
    sum_coe_sort b (fun i => p i * Real.log (p i))
  simp only [← heq, compress, submatrix_apply, coherent_diag hp b zero_le_one,
    Complex.ofReal_re, Real.negMulLog_eq_neg, Finset.sum_neg_distrib, hlog, mul_comm (Real.log mass) mass,
    mass, sub_eq_add_neg]

private theorem continuous_coherent_defect (p : ℕ → ℝ) (b s : Finset ℕ) (hp : ∀ i, 0 ≤ p i) :
    ContinuousOn (fun t => ENNReal.ofReal (defect (compress (coherent p b t) s)))
      (Set.Icc (0 : ℝ) 1) := by
  have hA : Continuous (fun t : ℝ => compress (coherent p b t) s) := by
    apply continuous_matrix
    intro i j
    simp only [compress, submatrix_apply, coherent, Matrix.add_apply, vecMulVec_apply,
      Pi.star_apply, activeVector, diagWeight, diagonalReal, diagonal_apply]
    split <;> fun_prop
  have hC := hA.continuousOn.cfc_of_mem_nhdsSet (s := Set.univ)
    (fun x : ℝ => x * Real.log x) (by simp)
    (fun _ ht => (compress_pos p b s hp ht).isHermitian.isSelfAdjoint)
    Real.continuous_mul_log.continuousOn
  have htrace : Continuous (fun A : Matrix s s ℂ => A.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  apply ENNReal.continuous_ofReal.comp_continuousOn
  refine ((htrace.comp_continuousOn hC).sub
    (continuousOn_const (c := ∑ i : s, p i * Real.log (p i)))).congr ?_
  intro t ht
  simp [defect, compress, coherent_diag hp b ht.1]

private def blockSup (p : ℕ → ℝ) (b : Finset ℕ) (t : ℝ) : ℝ≥0∞ :=
  b.powerset.sup fun s => ENNReal.ofReal (defect (compress (coherent p b t) s))

private theorem extended_relative_coherent (p : ℕ → ℝ) (b : Finset ℕ) (hp : ∀ i, 0 ≤ p i)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    extendedRelativeEntropyNats (coherent p b t) (diagonalReal p) = blockSup p b t := by
  unfold extendedRelativeEntropyNats blockSup
  apply le_antisymm
  · refine iSup_le fun s => ?_
    change @finiteRelativeEntropy _ _ (@Subtype.instDecidableEq ℕ (fun i => i ∈ s) (Classical.decEq ℕ)) (compress (coherent p b t) s)
      (compress (diagonalReal p) s) ≤ _
    rw [relative_coherent p b s hp ht]
    have h := congrArg ENNReal.ofReal (defect_intersection p b s hp ht)
    exact h.le.trans <| le_sup (f := fun s => ENNReal.ofReal (defect (compress (coherent p b t) s)))
      (mem_powerset.mpr fun _ hi => (mem_filter.mp hi).2)
  · refine Finset.sup_le fun s hs => ?_
    refine le_trans ?_ (le_iSup _ s)
    change ENNReal.ofReal (defect (compress (coherent p b t) s)) ≤
      @finiteRelativeEntropy _ _ (@Subtype.instDecidableEq ℕ (fun i => i ∈ s) (Classical.decEq ℕ)) (compress (coherent p b t) s) (compress (diagonalReal p) s)
    exact (relative_coherent p b s hp ht
      (@Subtype.instDecidableEq ℕ (fun i => i ∈ s) (Classical.decEq ℕ))).symm.le

end TailLayerProof

open TailLayerProof

/-- Lemma 6 of Shirokov, arXiv:quant-ph/0510073v2. -/
theorem solution (sigma : State ℕ)
    (hdiag : Diagonal sigma) (hinfinite : stateEntropyNats sigma = ⊤)
    (c : ℝ≥0) (n : ℕ) (_hn : 1 ≤ n) :
    ∃ (m : ℕ) (rho : State ℕ), rho ∈ tailLayer sigma n ∧
      stateRelativeEntropyNats rho sigma = (c : ℝ≥0∞) ∧
      ∀ i j, i ≠ j → (m < i + 1 ∨ m < j + 1) → rho.coefficients i j = 0 := by
  let p := fun i => (sigma.coefficients i i).re
  have hsig : sigma.coefficients = diagonalReal p := diagonal_coe_state sigma hdiag
  have hp : ∀ i, 0 ≤ p i := diagonal_prob sigma
  have hsum : Summable p := sigma.density.2.2.1
  have hnorm : ∑' i, p i = 1 := sigma.density.2.2.2
  have hinf : extendedEntropyNats (diagonalReal p) = ⊤ := by
    rw [← hsig]
    exact hinfinite
  obtain ⟨b, hb, hlarge⟩ := exists_large_tail p hp hsum hnorm hinf n c
  have hcont : ContinuousOn (blockSup p b) (Set.Icc 0 1) := by
    exact ContinuousOn.finset_sup_apply fun s _ => continuous_coherent_defect p b s hp
  have hzero : blockSup p b 0 = 0 := by
    simp [blockSup, coherent_zero, compress_diagonalReal, defect_diagonal]
  have hone : (c : ℝ≥0∞) ≤ blockSup p b 1 := by
    have hmass : 0 ≤ ∑ i ∈ b, p i := sum_nonneg (fun i _ => hp i)
    have hlo := Real.negMulLog_le_one_sub_self hmass
    have hlt : (c : ℝ) < defect (compress (coherent p b 1) b) := by
      rw [defect_pure_block p b hp]
      rw [Real.negMulLog_eq_neg] at hlo
      linarith
    rw [← ENNReal.ofReal_coe_nnreal]
    refine (ENNReal.ofReal_le_ofReal hlt.le).trans ?_
    exact le_sup (f := fun s => ENNReal.ofReal (defect (compress (coherent p b 1) s)))
      (mem_powerset.mpr (fun _ hi => hi))
  obtain ⟨t, ht, htc⟩ := intermediate_value_Icc zero_le_one hcont
    (show (c : ℝ≥0∞) ∈ Set.Icc (blockSup p b 0) (blockSup p b 1) from
      ⟨by rw [hzero]; exact bot_le, hone⟩)
  let rho := coherentState p b hp hsum hnorm ⟨t, ht⟩
  have hentry (i j : ℕ) : rho.coefficients i j = coherent p b t i j := rfl
  refine ⟨b.sup (fun i => i + 1), rho, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    rw [hentry, hsig, coherent_diag hp b ht.1, diagonalReal, diagonal_apply_eq]
  · intro i j hij hbelow
    rw [hentry]
    apply coherent_offdiag p b t hij
    exact hbelow.imp (fun h hi => (not_lt_of_ge (hb i hi)) h)
      (fun h hj => (not_lt_of_ge (hb j hj)) h)
  · change extendedRelativeEntropyNats (coherent p b t) sigma.coefficients = _
    rw [hsig, extended_relative_coherent p b hp ht, htc]
  · intro i j hij habove
    rw [hentry]
    apply coherent_offdiag p b t hij
    exact habove.imp (fun h hi => (not_lt_of_ge (Finset.le_sup (f := fun i => i + 1) hi)) h)
      (fun h hj => (not_lt_of_ge (Finset.le_sup (f := fun i => i + 1) hj)) h)

