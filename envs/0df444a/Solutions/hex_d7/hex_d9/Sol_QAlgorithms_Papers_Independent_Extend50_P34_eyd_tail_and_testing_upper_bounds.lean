-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P34.eyd_tail_and_testing_upper_bounds
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:31:40.710767+00:00
-- url     : https://prove2.me/submissions/d4a39234-938e-4d6c-bf61-34bcf504ba4d

import Definitions.hex_0f.hex_a7.Def_QAlgorithms_Papers_Independent_Extend50_P34
import Theorems.hex_22.hex_2f.Thm_KWSpectrum_Estimator_dim_bound
import Theorems.hex_65.hex_75.Thm_KWSpectrum_Estimator_eq_17
import Theorems.hex_7b.hex_32.Thm_KWSpectrum_Estimator_eq_21
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections
import Theorems.hex_98.hex_f2.Thm_SinkhornHall_lemma_1_1

noncomputable section

open scoped Matrix BigOperators ComplexOrder
open QAlgorithms QAlgorithms.Schur
open QAlgorithms.Papers.Independent.Extend50.P34
open QAlgorithms.Papers.Independent.Support50.P38 (tv)

namespace EYDTail

attribute [local instance] Classical.propDecidable

private def youngFreq {d n : ℕ} (Y : Partition d n) (i : Fin d) : ℝ :=
  (Y.val.rowLen i : ℝ) / n

private theorem row_sum {d n : ℕ} (Y : Partition d n) :
    ∑ i : Fin d, Y.val.rowLen i = n := by
  rw [Fin.sum_univ_eq_sum_range]
  refine Eq.trans ?_ Y.property.1
  change ∑ i ∈ Finset.range d, Y.val.rowLen i = Y.val.cells.card
  symm
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range d)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Y.val.rowLen_eq_card]
    rfl
  · intro c hc
    apply Finset.mem_range.mpr
    exact (YoungDiagram.mem_iff_lt_colLen.mp
      (Y.val.up_left_mem le_rfl (Nat.zero_le _) hc)).trans_le Y.property.2

private theorem freq_nonneg {d n : ℕ} (Y : Partition d n) (i : Fin d) :
    0 ≤ youngFreq Y i := by
  unfold youngFreq
  positivity

private theorem freq_sum {d n : ℕ} (Y : Partition d n) (hn : 0 < n) :
    ∑ i, youngFreq Y i = 1 := by
  have hc : (∑ i : Fin d, (Y.val.rowLen i : ℝ)) = n := by exact_mod_cast row_sum Y
  simp only [youngFreq, ← Finset.sum_div, hc]
  exact div_self (by exact_mod_cast hn.ne')

private theorem freq_antitone {d n : ℕ} (Y : Partition d n) : Antitone (youngFreq Y) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast Y.val.rowLen_anti i j hij) (by positivity)

private theorem partition_count (d n : ℕ) : Fintype.card (Partition d n) ≤ (n + 1) ^ d := by
  let encode (Y : Partition d n) (i : Fin d) : Fin (n+1) :=
    ⟨Y.val.rowLen i, by
      by_contra! h
      exact (Nat.lt_irrefl n) (partition_cell_bound Y (YoungDiagram.mem_iff_lt_rowLen.mpr h)).2
    ⟩
  have hinj : Function.Injective encode := by
    intro Y Z h
    apply Subtype.ext
    apply YoungDiagram.ext
    ext ⟨i, j⟩
    change (i, j) ∈ Y.val ↔ (i, j) ∈ Z.val
    have inside {W : Partition d n} (hw : (i, j) ∈ W.val) : i < d :=
      (YoungDiagram.mem_iff_lt_colLen.mp
        (W.val.up_left_mem le_rfl (Nat.zero_le _) hw)).trans_le W.property.2
    by_cases hi : i < d
    · have hr : Y.val.rowLen i = Z.val.rowLen i :=
        congrArg Fin.val (congrFun h ⟨i, hi⟩)
      simp only [YoungDiagram.mem_iff_lt_rowLen, hr]
    · exact ⟨fun hy => (hi (inside hy)).elim, fun hz => (hi (inside hz)).elim⟩
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective encode hinj

private theorem spectrum_eq_sorted {d : ℕ} {rho : Matrix (Fin d) (Fin d) ℂ}
    (hh : rho.IsHermitian) (i : Fin d) :
    decreasingSpectrum rho i = hh.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm i) := by
  simp only [decreasingSpectrum, ascEigenvalues, dif_pos hh, Fin.cast_rev, Fin.rev_rev]

private theorem spectrum_data {d : ℕ} {rho : Matrix (Fin d) (Fin d) ℂ}
    (hrho : IsDensityMatrix rho) :
    Antitone (decreasingSpectrum rho) ∧ (∀ i, 0 ≤ decreasingSpectrum rho i) ∧
    (∑ i, decreasingSpectrum rho i = 1) ∧
    ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      rho = U * Matrix.diagonal (fun i => (decreasingSpectrum rho i : ℂ)) * star U := by
  let hh := hrho.1.isHermitian
  let e : Fin d ≃ Fin d := (finCongr (Fintype.card_fin d).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))
  have he (i : Fin d) : decreasingSpectrum rho i = hh.eigenvalues (e i) := by
    rw [spectrum_eq_sorted hh]
    simp [e, Matrix.IsHermitian.eigenvalues, finCongr]
  refine ⟨?_, fun i => he i ▸ hrho.1.eigenvalues_nonneg (e i), ?_, ?_⟩
  · intro i j hij
    simp only [spectrum_eq_sorted hh]
    exact hh.eigenvalues₀_antitone ((Fin.cast_le_cast _).2 hij)
  · have htrace := congrArg Complex.re (hrho.2.symm.trans hh.trace_eq_sum_eigenvalues)
    simpa [he, Complex.re_sum, e.sum_comp] using htrace.symm
  · let V : Matrix (Fin d) (Fin d) ℂ := hh.eigenvectorUnitary
    let U := V.submatrix (Equiv.refl _) e
    have hstar : star U = (star V).submatrix e (Equiv.refl _) := rfl
    have hv : star V * V = 1 := Unitary.coe_star_mul_self hh.eigenvectorUnitary
    have hu : star U * U = 1 := by
      rw [hstar]
      dsimp only [U]
      rw [Matrix.submatrix_mul_equiv, hv, Matrix.submatrix_one_equiv]
    refine ⟨U, Matrix.mem_unitaryGroup_iff'.mpr hu, ?_⟩
    have hdiag : Matrix.diagonal (fun i => (decreasingSpectrum rho i : ℂ)) =
        (Matrix.diagonal fun i => (hh.eigenvalues i : ℂ)).submatrix e e := by
      rw [Matrix.submatrix_diagonal_equiv]
      congr 1
      funext i
      simp [he]
    rw [hdiag, hstar]
    dsimp only [U]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    simpa [V, Unitary.conjStarAlgAut_apply, Function.comp_def] using hh.spectral_theorem

private theorem tensor_mul {d : ℕ} (n : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    piKron n A * piKron n B = piKron n (A * B) := by
  ext x y
  simp only [piKron, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  simp

private theorem tensor_adjoint {d : ℕ} (n : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (piKron n A)ᴴ = piKron n Aᴴ := by
  ext x y
  simp only [piKron, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

private theorem tensor_trace {d : ℕ} (n : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (piKron n A).trace = A.trace ^ n := by
  simpa [piKron, Matrix.trace] using (Fintype.sum_pow (fun i => A i i) n).symm

private theorem tensor_psd {d : ℕ} (n : ℕ) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) : (piKron n A).PosSemidef := by
  open scoped MatrixOrder in
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.star_eq_conjTranspose, ← tensor_mul, ← tensor_adjoint]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem projection_psd {d n : ℕ} (Y : Partition d n) :
    (isotypicProjector Y).PosSemidef := by
  have h := KWSpectrum.Estimator.eq_2_4_projections Y
  simpa only [h.2.1, h.2.2.1] using Matrix.posSemidef_conjTranspose_mul_self (isotypicProjector Y)

private theorem sw_nonneg {d n : ℕ} {rho : Matrix (Fin d) (Fin d) ℂ}
    (hrho : IsDensityMatrix rho) (Y : Partition d n) : 0 ≤ sw rho Y := by
  have h := KWSpectrum.Estimator.eq_2_4_projections Y
  have hp := (tensor_psd n hrho.1).conjTranspose_mul_mul_same (isotypicProjector Y)
  have ht := (Complex.nonneg_iff.mp hp.trace_nonneg).1
  rwa [h.2.1, Matrix.trace_mul_comm (_ * _) _, ← mul_assoc, h.2.2.1] at ht

private theorem sum_effectProb {I J : Type*} [Fintype J]
    (s : Finset I) (M : I → Matrix J J ℂ) (rho : Matrix J J ℂ) :
    effectProb (∑ i ∈ s, M i) rho = ∑ i ∈ s, effectProb (M i) rho := by
  simp only [effectProb, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

private theorem sw_sum {d n : ℕ} {rho : Matrix (Fin d) (Fin d) ℂ}
    (hrho : IsDensityMatrix rho) (Y : Nonempty (Partition d n)) :
    ∑ Z : Partition d n, sw rho Z = 1 := by
  obtain ⟨Y⟩ := Y
  unfold sw
  rw [← sum_effectProb, (KWSpectrum.Estimator.eq_2_4_projections Y).2.2.2.2.1]
  simp [effectProb, tensor_trace, hrho.2]

private theorem diag_density {d : ℕ} (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) : IsDensityMatrix (Matrix.diagonal fun i => (p i : ℂ)) := by
  refine ⟨Matrix.PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨hp i, by simp⟩), ?_⟩
  rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hs, Complex.ofReal_one]

private theorem mass_comparison {d n : ℕ} (Y : Partition d n)
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (hsort : Antitone p) :
    let m := sw (U * Matrix.diagonal (fun i => (p i : ℂ)) * star U) Y
    let w := ∏ i : Fin d, p i ^ Y.val.rowLen i
    w * (Module.finrank ℂ (spechtSpace Y) : ℝ) ≤ m ∧
      m ≤ (n+1 : ℝ) ^ (d * (d-1) / 2) *
        (w * (Module.finrank ℂ (spechtSpace Y) : ℝ)) := by
  dsimp only
  have hchar := KWSpectrum.Estimator.eq_21 Y U hU p hsort hp
  dsimp only at hchar
  rw [sw, effectProb, Matrix.trace_mul_comm, KWSpectrum.Estimator.eq_17, Complex.mul_re]
  simp only [Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
  refine ⟨mul_le_mul_of_nonneg_right hchar.2.1 (by positivity), ?_⟩
  have hd : (Module.finrank ℂ (schurModule Y) : ℝ) ≤ (n+1 : ℝ) ^ (d * (d-1) / 2) := by
    exact_mod_cast KWSpectrum.Estimator.dim_bound Y
  calc
    _ ≤ ((Module.finrank ℂ (schurModule Y) : ℝ) * ∏ i, p i ^ Y.val.rowLen i) * _ :=
      mul_le_mul_of_nonneg_right hchar.2.2 (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hd (mul_nonneg
        (Finset.prod_nonneg fun i _ => pow_nonneg (hp i) _) (by positivity))

private theorem own_type_bound {d n : ℕ} (Y : Partition d n) (hn : 0 < n) :
    (∏ i : Fin d, youngFreq Y i ^ Y.val.rowLen i) *
      (Module.finrank ℂ (spechtSpace Y) : ℝ) ≤ 1 := by
  let rho : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => (youngFreq Y i : ℂ)
  have hρ : IsDensityMatrix rho := diag_density _ (freq_nonneg Y) (freq_sum Y hn)
  have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by simp)
  have hb := (mass_comparison Y 1 h1 _ (freq_nonneg Y) (freq_antitone Y)).1
  simp only [one_mul, star_one, mul_one] at hb
  refine hb.trans ?_
  rw [← sw_sum hρ ⟨Y⟩]
  exact Finset.single_le_sum (fun Z _ => sw_nonneg hρ Z) (Finset.mem_univ Y)

private theorem type_likelihood {d n : ℕ} (Y : Partition d n) (hn : 0 < n)
    (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsupp : ¬ ∃ i, p i = 0 ∧ 0 < youngFreq Y i) :
    ∏ i : Fin d, p i ^ Y.val.rowLen i =
      (∏ i : Fin d, youngFreq Y i ^ Y.val.rowLen i) *
        Real.exp (-(n : ℝ) * (∑ i, youngFreq Y i * Real.log (youngFreq Y i / p i))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hrow : Y.val.rowLen i = 0
  · simp [youngFreq, hrow]
  have hy : 0 < youngFreq Y i := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hrow) hnR
  have hpi : 0 < p i := lt_of_le_of_ne (hp i) (fun h => hsupp ⟨i, h.symm, hy⟩)
  have he : -(n : ℝ) * (youngFreq Y i * Real.log (youngFreq Y i / p i)) =
      (Y.val.rowLen i : ℝ) * Real.log (p i / youngFreq Y i) := by
    rw [Real.log_div hy.ne' hpi.ne', Real.log_div hpi.ne' hy.ne']
    unfold youngFreq
    field_simp
    ring
  rw [he, ← Real.log_pow, Real.exp_log (pow_pos (div_pos hpi hy) _), div_pow]
  rw [mul_div_left_comm, div_self (pow_ne_zero _ hy.ne'), mul_one]

private theorem shape_bound {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
    (rho : Matrix (Fin d) (Fin d) ℂ) (hrho : IsDensityMatrix rho)
    (Y : Partition d n) (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hbad : epsilon < eydError n (decreasingSpectrum rho) Y.val) :
    sw rho Y ≤ (n+1 : ℝ) ^ (d * (d-1) / 2) * Real.exp (-2*n*epsilon^2) := by
  let p := decreasingSpectrum rho
  obtain ⟨hanti, hp, hpsum, U, hU, hdiag⟩ := spectrum_data hrho
  have hm : sw rho Y ≤ (n+1 : ℝ) ^ (d * (d-1) / 2) *
      ((∏ i : Fin d, p i ^ Y.val.rowLen i) * (Module.finrank ℂ (spechtSpace Y) : ℝ)) := by
    conv_lhs => rw [hdiag]
    exact (mass_comparison Y U hU p hp hanti).2
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  by_cases hsupp : ∃ i, p i = 0 ∧ 0 < youngFreq Y i
  · obtain ⟨i, hi, hfi⟩ := hsupp
    have hrow : Y.val.rowLen i ≠ 0 := by
      intro h
      simp [youngFreq, h] at hfi
    have hz : p i ^ Y.val.rowLen i = 0 := by rw [hi, zero_pow hrow]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_mul]
    positivity
  have : NeZero d := ⟨by omega⟩
  have hy := freq_sum Y hn
  have hPinsker := SinkhornHall.lemma_1_1 (youngFreq Y) p (freq_nonneg Y) hp
    (hy.trans hpsum.symm)
  rw [SinkhornHall.klDiv, if_neg hsupp, EReal.coe_le_coe_iff, hy] at hPinsker
  have htv : epsilon < (∑ i, |youngFreq Y i - p i|) / 2 := hbad
  have hkl : 2 * epsilon ^ 2 ≤ ∑ i, youngFreq Y i * Real.log (youngFreq Y i / p i) := by
    norm_num at hPinsker
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt htv))
      (show 0 ≤ (∑ i, |youngFreq Y i - p i|) / 2 + epsilon by linarith)]
  have hexp : Real.exp (-(n : ℝ) * (∑ i, youngFreq Y i * Real.log (youngFreq Y i / p i))) ≤
      Real.exp (-2*n*epsilon^2) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ -(n : ℝ) * (2 * epsilon^2) := mul_le_mul_of_nonpos_left hkl (neg_nonpos.mpr (Nat.cast_nonneg n))
      _ = _ := by ring
  rw [type_likelihood Y hn p hp hsupp, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (own_type_bound Y hn) (Real.exp_pos _).le).trans
    (by simpa only [one_mul] using hexp)

private theorem exponent_add (d : ℕ) (hd : 2 ≤ d) :
    d + d * (d - 1) / 2 = d * (d + 1) / 2 := by
  have he : d * (d + 1) = d * (d - 1) + d * 2 := by
    rw [← Nat.mul_add]
    congr 1
    omega
  rw [he, Nat.add_mul_div_right _ _ (by decide), add_comm]

private theorem tail (d n : ℕ) (hd : 2 ≤ d) (hn : 0 < n)
    (rho : Matrix (Fin d) (Fin d) ℂ) (hrho : IsDensityMatrix rho)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    (∑ Y : Partition d n, sw rho Y *
      (if epsilon < eydError n (decreasingSpectrum rho) Y.val then 1 else 0)) ≤
    (n+1 : ℝ)^(d*(d+1)/2) * Real.exp (-2*n*epsilon^2) := by
  let c := (n+1 : ℝ)^(d*(d-1)/2) * Real.exp (-2*n*epsilon^2)
  calc
    _ ≤ ∑ _ : Partition d n, c := by
      apply Finset.sum_le_sum
      intro Y _
      split_ifs with h
      · simpa only [mul_one] using shape_bound hd hn rho hrho Y epsilon hepsilon h
      · simp only [mul_zero]
        exact mul_nonneg (by positivity) (Real.exp_pos _).le
    _ = (Fintype.card (Partition d n) : ℝ) * c := by simp
    _ ≤ (n+1 : ℝ)^d * c := by
      apply mul_le_mul_of_nonneg_right _ (by dsimp [c]; positivity)
      exact_mod_cast partition_count d n
    _ = _ := by
      dsimp only [c]
      rw [← mul_assoc, ← pow_add, exponent_add d hd]


-- The tangent bound for log at (d/epsilon)^2 absorbs the dependence on n.
private theorem sample_count (d : ℕ) (hd : 2 ≤ d) (epsilon delta : ℝ)
    (he : 0 < epsilon) (he1 : epsilon < 1) (hδ : 0 < delta) (hδ3 : delta ≤ 1/3) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ 5 * d^2 / epsilon^2 * Real.log (d/epsilon) * Real.log (1/delta) ∧
      (n+1 : ℝ)^(d*(d+1)/2) * Real.exp (-2*n*epsilon^2) ≤ delta := by
  let x := (d : ℝ) / epsilon
  let L := Real.log x
  let M := Real.log (1/delta)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hx2 : 2 ≤ x := by
    apply (le_div_iff₀ he).2
    linarith
  have hx : 0 < x := by linarith
  have hL : 1/2 ≤ L := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx2
    linarith [Real.log_two_gt_d9]
  have hM : 1 ≤ M := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3)
      ((le_div_iff₀ hδ).2 (by linarith : 3*delta ≤ 1))
    linarith [Real.log_three_gt_d9]
  have hxSq : 4 ≤ x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (show 0 ≤ x+2 by linarith)]
  have hL0 : 0 ≤ L := by linarith
  have hSum : 0 < 2*L+M := by linarith
  let t := x^2 * (2*L+M)
  let n := ⌈t⌉₊
  have ht : 0 < t := mul_pos (pow_pos hx _) hSum
  have hn0 : 0 < n := Nat.ceil_pos.mpr ht
  have hn1 : t ≤ (n : ℝ) := Nat.le_ceil _
  have hn2 : (n : ℝ) < t + 1 := Nat.ceil_lt_add_one ht.le
  have hscale : x^2 = (d : ℝ)^2 / epsilon^2 := by simp [x, div_pow]
  have hscaleMul : x^2 * epsilon^2 = (d : ℝ)^2 := (eq_div_iff (pow_ne_zero _ he.ne')).mp hscale
  refine ⟨n, hn0, ?_, ?_⟩
  · change (n : ℝ) ≤ 5 * d^2 / epsilon^2 * L * M
    have hSumBound : 2*L+M ≤ 4*L*M := by
      nlinarith [mul_nonneg hL0 (sub_nonneg.mpr hM),
        mul_nonneg (show 0 ≤ 2*L-1 by linarith) (show 0 ≤ M by linarith)]
    have hRounding : 1 ≤ x^2 * L * M := by
      calc
        1 ≤ x^2 * L := by nlinarith [mul_nonneg (sub_nonneg.mpr hxSq) hL0]
        _ ≤ x^2 * L * M := le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) hL0) hM
    have hT : t ≤ x^2 * (4*L*M) := mul_le_mul_of_nonneg_left hSumBound (sq_nonneg _)
    calc
      (n : ℝ) ≤ t + 1 := hn2.le
      _ ≤ x^2 * (4*L*M) + x^2 * L * M := add_le_add hT hRounding
      _ = _ := by rw [hscale]; ring
  · let k := d*(d+1)/2
    have hk : (k : ℝ) ≤ (d : ℝ)^2 := by
      have hkNat : k ≤ d^2 := by
        apply Nat.div_le_of_le_mul
        have h := Nat.mul_le_mul_left d (show d+1 ≤ 2*d by omega)
        calc
          d*(d+1) ≤ d*(2*d) := h
          _ = 2*d^2 := by ring
      exact_mod_cast hkNat
    have hnpos : 0 < (n+1 : ℝ) := by positivity
    have hnlog : 0 ≤ Real.log (n+1 : ℝ) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hlog : Real.log (n+1 : ℝ) ≤ 2*L + ((n+1 : ℝ)/x^2 - 1) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hnpos (pow_pos hx 2))
      rw [Real.log_div hnpos.ne' (pow_ne_zero _ hx.ne'), Real.log_pow] at h
      norm_num at h
      linarith
    have ht' : (d : ℝ)^2 * (2*L+M) ≤ n*epsilon^2 := by
      have hh := mul_le_mul_of_nonneg_right hn1 (sq_nonneg epsilon)
      calc
        _ = t * epsilon^2 := by rw [show t = x^2 * (2*L+M) from rfl, mul_right_comm, hscaleMul]
        _ ≤ _ := hh
    have hquad : (d : ℝ)^2 * ((n+1 : ℝ)/x^2) = (n+1 : ℝ) * epsilon^2 := by
      rw [← hscaleMul]
      field_simp
    have hMs : M ≤ (d : ℝ)^2 * M := by
      exact le_mul_of_one_le_left (by linarith) (by nlinarith)
    have heSq : epsilon^2 ≤ (d : ℝ)^2 := by
      apply pow_le_pow_left₀ he.le (by linarith) 2
    have hFinal : (k : ℝ) * Real.log (n+1 : ℝ) - 2*n*epsilon^2 ≤ -M := by
      calc
        _ ≤ (d : ℝ)^2 * Real.log (n+1 : ℝ) - 2*n*epsilon^2 := by
          gcongr
        _ ≤ (d : ℝ)^2 * (2*L + ((n+1 : ℝ)/x^2 - 1)) - 2*n*epsilon^2 := by
          gcongr
        _ = (d : ℝ)^2 * (2*L) - n*epsilon^2 + (epsilon^2 - (d : ℝ)^2) := by
          rw [mul_add, mul_sub, hquad]
          ring
        _ ≤ -M := by linarith
    change (n+1 : ℝ)^k * Real.exp (-2*n*epsilon^2) ≤ delta
    conv_rhs => rw [← Real.exp_log hδ]
    rw [← Real.exp_log (pow_pos hnpos k), Real.log_pow, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hMlog : -M = Real.log delta := by simp [M, one_div, Real.log_inv]
    rw [← hMlog]
    linarith only [hFinal]

private theorem partition_nonempty {d : ℕ} (hd : 0 < d) (n : ℕ) : Nonempty (Partition d n) := by
  let L := YoungDiagram.ofRowLens [n] ((List.pairwise_singleton (· ≥ ·) n).sortedGE)
  have hmem (i j : ℕ) : (i, j) ∈ L ↔ i = 0 ∧ j < n := by
    rw [YoungDiagram.mem_ofRowLens]
    constructor
    · rintro ⟨hi, hj⟩
      have h : i = 0 := by simpa using hi
      subst i
      exact ⟨rfl, hj⟩
    · rintro ⟨rfl, hj⟩
      exact ⟨by simp, hj⟩
  refine ⟨⟨L, ?_, ?_⟩⟩
  · change L.cells.card = n
    rw [← Finset.card_range n]
    refine Finset.card_bij (fun c _ => c.2) ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_range.mpr ((hmem c.1 c.2).mp hc).2
    · intro c hc c' hc' h
      exact Prod.ext (((hmem c.1 c.2).mp hc).1.trans ((hmem c'.1 c'.2).mp hc').1.symm) h
    · intro j hj
      exact ⟨(0, j), (hmem 0 j).mpr ⟨rfl, Finset.mem_range.mp hj⟩, rfl⟩
  · by_contra! h
    have hb : (d, 0) ∈ L := YoungDiagram.mem_iff_lt_colLen.mpr h
    exact hd.ne' ((hmem d 0).mp hb).1

private theorem tv_symm {d : ℕ} (x y : Fin d → ℝ) : tv x y = tv y x := by
  simp only [tv, abs_sub_comm]

private theorem tv_triangle {d : ℕ} (x y z : Fin d → ℝ) : tv x z ≤ tv x y + tv y z := by
  unfold tv
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum fun i _ => abs_sub_le (x i) (y i) (z i)

-- The effect accepts exactly the shapes that lie within radius epsilon/3 of the property.
private theorem test_from_tail {d n : ℕ} (hd : 0 < d) (epsilon : ℝ) (he : 0 < epsilon)
    (P : Set (Fin d → ℝ))
    (htail : ∀ rho : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix rho →
      (∑ Y : Partition d n, sw rho Y *
        (if epsilon/3 < eydError n (decreasingSpectrum rho) Y.val then 1 else 0)) ≤ 1/3) :
    QuantumTestable d n P epsilon := by
  obtain ⟨Y₀⟩ := partition_nonempty hd n
  let accept : Partition d n → Prop := fun Y => ∃ p ∈ P, tv (youngFreq Y) p ≤ epsilon/3
  let yes : Finset (Partition d n) := Finset.univ.filter accept
  let no : Finset (Partition d n) := Finset.univ.filter fun Y => ¬ accept Y
  let M := ∑ Y ∈ yes, isotypicProjector Y
  have hproj := (KWSpectrum.Estimator.eq_2_4_projections Y₀).2.2.2.2.1
  have hcomp : 1 - M = ∑ Y ∈ no, isotypicProjector Y := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ accept
      (fun Y => isotypicProjector Y)
    change M + (∑ Y ∈ no, isotypicProjector Y) = _ at h
    rw [hproj] at h
    rw [← h, add_sub_cancel_left]
  have hEffect : IsEffect M := by
    refine ⟨Matrix.posSemidef_sum yes (fun Y _ => projection_psd Y), ?_⟩
    rw [hcomp]
    exact Matrix.posSemidef_sum no (fun Y _ => projection_psd Y)
  refine ⟨M, hEffect, ?_⟩
  intro rho hρ
  let r := decreasingSpectrum rho
  let bad : Partition d n → Prop := fun Y => epsilon/3 < tv (youngFreq Y) r
  have hbad : ∑ Y ∈ Finset.univ.filter bad, sw rho Y ≤ 1/3 := by
    apply le_trans (le_of_eq ?_) (htail rho hρ)
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro Y _
    by_cases hY : epsilon/3 < tv (youngFreq Y) r
    · have hY' : epsilon/3 < eydError n (decreasingSpectrum rho) Y.val := hY
      simp only [if_pos hY, if_pos hY', mul_one]
    · have hY' : ¬ epsilon/3 < eydError n (decreasingSpectrum rho) Y.val := hY
      simp only [if_neg hY, if_neg hY', mul_zero]
  have hprob : effectProb M (piKron n rho) = ∑ Y ∈ yes, sw rho Y :=
    sum_effectProb yes _ _
  have htotal : (∑ Y ∈ yes, sw rho Y) + ∑ Y ∈ no, sw rho Y = 1 :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ accept _).trans (sw_sum hρ ⟨Y₀⟩)
  refine ⟨fun hyes => ?_, fun hfar => ?_⟩
  · have hsub : no ⊆ Finset.univ.filter bad := by
      intro Y hY
      have hY' := (Finset.mem_filter.mp hY).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact lt_of_not_ge (fun h => hY' ⟨r, hyes, h⟩)
    have hno := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun Y _ _ => sw_nonneg hρ Y)).trans hbad
    change 2/3 ≤ effectProb M (piKron n rho)
    rw [hprob]
    linarith
  · have hsub : yes ⊆ Finset.univ.filter bad := by
      intro Y hY
      obtain ⟨p, hp, hdist⟩ := (Finset.mem_filter.mp hY).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change epsilon/3 < tv (youngFreq Y) r
      have hfar' : epsilon ≤ tv r p := hfar p hp
      have htri := tv_triangle r (youngFreq Y) p
      rw [tv_symm r (youngFreq Y)] at htri
      linarith
    rw [hprob]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun Y _ _ => sw_nonneg hρ Y)).trans hbad

end EYDTail

open EYDTail

attribute [local instance] Classical.propDecidable

theorem solution : (∀ d n : ℕ, 2 ≤ d → 0 < n →
        ∀ rho : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix rho →
        ∀ epsilon : ℝ, 0 < epsilon → epsilon < 1 →
          (∑ lambda : Schur.Partition d n, sw rho lambda *
            (if epsilon < eydError n (decreasingSpectrum rho) lambda.val then 1 else 0)) ≤
          (n+1 : ℝ)^(d*(d+1)/2) * Real.exp (-2*n*epsilon^2)) ∧
      (∃ A : ℝ, 0 < A ∧ ∀ d : ℕ, 2 ≤ d →
        ∀ epsilon delta : ℝ, 0 < epsilon → epsilon < 1 → 0 < delta → delta ≤ 1/3 →
          ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤
            A*d^2/epsilon^2 * Real.log (d/epsilon) * Real.log (1/delta) ∧
            ∀ rho : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix rho →
              (∑ lambda : Schur.Partition d n, sw rho lambda *
                (if epsilon < eydError n (decreasingSpectrum rho) lambda.val then 1 else 0)) ≤ delta) ∧
      (∃ A : ℝ, 0 < A ∧ ∀ d : ℕ, 2 ≤ d →
        ∀ epsilon : ℝ, 0 < epsilon → epsilon < 1 →
          ∀ P : Set (Fin d → ℝ), IsSpectralProperty P →
            ∃ n : ℕ, (n : ℝ) ≤ A*d^2/epsilon^2 * Real.log (d/epsilon) ∧
              QuantumTestable d n P epsilon) := by
  refine ⟨fun d n hd hn rho hρ e he _ => tail d n hd hn rho hρ e he, ?_, ?_⟩
  · refine ⟨5, by norm_num, ?_⟩
    intro d hd e δ he he1 hδ hδ3
    obtain ⟨n, hn, hnA, hδA⟩ := sample_count d hd e δ he he1 hδ hδ3
    exact ⟨n, hn, hnA, fun rho hρ => (tail d n hd hn rho hρ e he).trans hδA⟩
  · refine ⟨135 * Real.log 3, by positivity, ?_⟩
    intro d hd e he he1 P _
    have hsmall : 0 < e/3 := by positivity
    obtain ⟨n, hn, hnA, hδA⟩ := sample_count d hd (e/3) (1/3) hsmall (by linarith)
      (by norm_num) le_rfl
    have hx : 2 ≤ (d : ℝ)/e := by
      have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
      apply (le_div_iff₀ he).2
      linarith
    have hlog : Real.log ((d : ℝ)/(e/3)) ≤ 3 * Real.log (d/e) := by
      have hx' : 0 < (d : ℝ)/e := by linarith
      have h3 := Real.log_le_log (by norm_num : (0 : ℝ) < 3)
        (show 3 ≤ ((d : ℝ)/e)^2 by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hx'.le])
      rw [Real.log_pow] at h3
      rw [show (d : ℝ)/(e/3) = (d/e)*3 by ring, Real.log_mul hx'.ne' (by norm_num)]
      norm_num at h3
      linarith
    refine ⟨n, ?_, test_from_tail (by omega) e he P ?_⟩
    · calc
        _ ≤ 5 * (d : ℝ)^2/(e/3)^2 * Real.log (d/(e/3)) * Real.log (1/(1/3)) := hnA
        _ ≤ 5 * (d : ℝ)^2/(e/3)^2 * (3 * Real.log (d/e)) * Real.log (1/(1/3)) := by
          gcongr
        _ = _ := by norm_num; ring
    · exact fun rho hρ => (tail d n hd hn rho hρ _ hsmall).trans hδA
