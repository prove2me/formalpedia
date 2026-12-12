-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P04.weighted_testing_inequality
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:47:22.684363+00:00
-- url     : https://prove2.me/submissions/5d65a592-ae38-42b4-96c4-447053904c6d

import Definitions.hex_1e.hex_79.Def_QAlgorithms_Papers_Independent_Intakethird100_P04

noncomputable section

open scoped ENNReal NNReal BigOperators ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P13
  (State operatorTrace NuclearRepresentation IsPositive)
open QAlgorithms.Papers.Independent.Support50.P20 (Effect traceAcceptance)
open QAlgorithms.Papers.Independent.Intakethird100.P04

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem basis_abs_inner_product {I : Type*} (b : HilbertBasis I ℂ H) (u v : H) :
    (Summable fun i => ‖inner ℂ (b i) u * inner ℂ v (b i)‖) ∧
      (∑' i, ‖inner ℂ (b i) u * inner ℂ v (b i)‖) ≤ ‖u‖ * ‖v‖ := by
  have h := lp.tsum_mul_le_mul_norm (by simpa using Real.HolderConjugate.two_two)
    (b.repr u) (b.repr v)
  simp only [HilbertBasis.repr_apply_apply, LinearIsometryEquiv.norm_map] at h
  have heq (i : I) : ‖inner ℂ (b i) u * inner ℂ v (b i)‖ =
      ‖inner ℂ (b i) u‖ * ‖inner ℂ (b i) v‖ := by
    rw [norm_mul, ← inner_conj_symm (𝕜 := ℂ) v (b i), Complex.norm_conj]
  simpa only [heq] using h

/-- The nuclear representation gives an absolutely summable trace in every basis. -/
private theorem hasSum_nuclear_trace {I : Type*} (b : HilbertBasis I ℂ H)
    {R : H →L[ℂ] H} {u v : ℕ → H} (hR : NuclearRepresentation R u v)
    (A : H →L[ℂ] H) :
    HasSum (fun i => inner ℂ (b i) (A (R (b i))))
      (∑' n, inner ℂ (v n) (A (u n))) := by
  let f : ℕ × I → ℂ := fun w => inner ℂ (b w.2) (A (u w.1)) * inner ℂ (v w.1) (b w.2)
  have habs : Summable fun w => ‖f w‖ := by
    refine (summable_prod_of_nonneg (fun w => norm_nonneg (f w))).2 ⟨?_, ?_⟩
    · intro n
      exact (basis_abs_inner_product b (A (u n)) (v n)).1
    · refine (hR.1.mul_left ‖A‖).of_nonneg_of_le (fun n => tsum_nonneg fun _ => norm_nonneg _) ?_
      intro n
      calc
        (∑' i, ‖f (n, i)‖) ≤ ‖A (u n)‖ * ‖v n‖ :=
          (basis_abs_inner_product b (A (u n)) (v n)).2
        _ ≤ (‖A‖ * ‖u n‖) * ‖v n‖ :=
          mul_le_mul_of_nonneg_right (A.le_opNorm (u n)) (norm_nonneg _)
        _ = ‖A‖ * (‖u n‖ * ‖v n‖) := mul_assoc _ _ _
  have hf : Summable f := habs.of_norm
  have hrow (n : ℕ) : (∑' i, f (n, i)) = inner ℂ (v n) (A (u n)) := by
    simpa only [f, mul_comm] using b.tsum_inner_mul_inner (v n) (A (u n))
  have hcol (i : I) : (∑' n, f (n, i)) = inner ℂ (b i) (A (R (b i))) := by
    have hvec : Summable fun n => (inner ℂ (v n) (b i)) • u n := by
      refine (hR.1.mul_right ‖b i‖).of_norm_bounded ?_
      intro n
      rw [norm_smul]
      calc
        ‖inner ℂ (v n) (b i)‖ * ‖u n‖ ≤ (‖v n‖ * ‖b i‖) * ‖u n‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
        _ = ‖u n‖ * ‖v n‖ * ‖b i‖ := by ring
    have hj := hvec.hasSum.mapL ((innerSL ℂ (b i)).comp A)
    rw [← hR.2 (b i)] at hj
    simpa only [f, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      map_smul, inner_smul_right, smul_eq_mul, mul_comm] using hj.tsum_eq
  have hswap : (∑' i, ∑' n, f (n, i)) = ∑' n, inner ℂ (v n) (A (u n)) := by
    have h := Summable.tsum_comm (f := fun n i => f (n, i)) hf
    simpa only [hrow] using h
  have hprod : HasSum (fun i => ∑' n, f (n, i)) (∑' i, ∑' n, f (n, i)) :=
    hf.prod_symm.prod.hasSum
  rw [hswap] at hprod
  simpa only [hcol] using hprod

private theorem hasSum_spectral_trace {I J : Type*} {b : HilbertBasis I ℂ H}
    {rho : State b} (x : DensitySpectrum rho J) (A : H →L[ℂ] H) :
    HasSum (fun j => (x.eigenvalue j : ℂ) * inner ℂ (x.basis j) (A (x.basis j)))
      (operatorTrace b (A.comp rho.val.val)) := by
  obtain ⟨u, v, huv⟩ := rho.val.property
  have hb := hasSum_nuclear_trace b huv A
  have hx := hasSum_nuclear_trace x.basis huv A
  rw [operatorTrace, show (∑' i, inner ℂ (b i) ((A.comp rho.val.val) (b i))) = _ from hb.tsum_eq]
  simpa only [x.eigenvector, map_smul, inner_smul_right] using hx

private theorem ofReal_trace_eq {I J : Type*} {b : HilbertBasis I ℂ H} {rho : State b}
    (x : DensitySpectrum rho J) {A : H →L[ℂ] H} (hA : IsPositive A) :
    ENNReal.ofReal (traceAcceptance b A rho.val.val) =
      ∑' j, (x.eigenvalue j : ℝ≥0∞) * ENNReal.ofReal (inner ℂ (x.basis j) (A (x.basis j))).re := by
  have h := (hasSum_spectral_trace x A).mapL Complex.reCLM
  have h' : HasSum (fun j => (x.eigenvalue j : ℝ) * (inner ℂ (x.basis j) (A (x.basis j))).re)
      (traceAcceptance b A rho.val.val) := by
    simpa only [traceAcceptance, Complex.reCLM_apply, Complex.re_ofReal_mul] using h
  rw [← h'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg (x.eigenvalue j).coe_nonneg (hA.2 _)) h'.summable]
  simp_rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

private theorem rejection_eq_trace {I J : Type*} {b : HilbertBasis I ℂ H} {rho : State b}
    (x : DensitySpectrum rho J) (A : H →L[ℂ] H) :
    1 - traceAcceptance b A rho.val.val = traceAcceptance b (1 - A) rho.val.val := by
  have h₁ := hasSum_spectral_trace x 1
  have hid : (1 : H →L[ℂ] H).comp rho.val.val = rho.val.val := one_mul _
  rw [hid, rho.property.2] at h₁
  have hA := hasSum_spectral_trace x A
  have h := (hasSum_spectral_trace x (1 - A)).tsum_eq
  have hsub : (∑' j, ((x.eigenvalue j : ℂ) * inner ℂ (x.basis j) (x.basis j) -
        (x.eigenvalue j : ℂ) * inner ℂ (x.basis j) (A (x.basis j)))) =
      1 - operatorTrace b (A.comp rho.val.val) := by
    simpa only [one_apply_eq_self]
      using (h₁.sub hA).tsum_eq
  simp only [sub_apply, one_apply_eq_self,
    inner_sub_right, mul_sub] at h
  change 1 - (operatorTrace b (A.comp rho.val.val)).re = _
  rw [traceAcceptance, ← h, hsub, Complex.sub_re, Complex.one_re]

omit [CompleteSpace H] in
/-- Parseval for squared complex overlaps, including arbitrary index types. -/
private theorem tsum_basis_normSq {I : Type*} (b : HilbertBasis I ℂ H) (z : H) :
    (∑' i, ENNReal.ofReal (Complex.normSq (inner ℂ (b i) z))) = ENNReal.ofReal (‖z‖ ^ 2) := by
  have h := (b.hasSum_inner_mul_inner z z).mapL Complex.reCLM
  have hr : HasSum (fun i => Complex.normSq (inner ℂ (b i) z)) (‖z‖ ^ 2) := by
    convert h using 1
    · ext i
      rw [Complex.reCLM_apply, ← inner_conj_symm (𝕜 := ℂ) z (b i),
        ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    · exact (inner_self_eq_norm_sq (𝕜 := ℂ) z).symm
  rw [← hr.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => Complex.normSq_nonneg _) hr.summable]

private theorem normSq_inner_apply_comm {A : H →L[ℂ] H} (hA : IsPositive A) (u v : H) :
    Complex.normSq (inner ℂ u (A v)) = Complex.normSq (inner ℂ v (A u)) := by
  rw [← A.adjoint_inner_left, hA.1, ← inner_conj_symm (𝕜 := ℂ) (A u) v, Complex.normSq_conj]

private theorem positive_to_mathlib {A : H →L[ℂ] H} (hA : IsPositive A) : A.IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff' A).2 ⟨?_, ?_⟩
  · exact hA.1
  · intro z
    have heq : (starRingEnd ℂ) (inner ℂ (A z) z) = inner ℂ (A z) z := by
      rw [inner_conj_symm, ← A.adjoint_inner_left, hA.1]
    have hreal : (inner ℂ (A z) z).re = (inner ℂ z (A z)).re := by
      rw [← inner_conj_symm (𝕜 := ℂ) z (A z), Complex.conj_re]
    refine Complex.nonneg_iff.2 ⟨hreal.symm ▸ hA.2 z, ?_⟩
    have him := congrArg Complex.im heq
    rw [Complex.conj_im] at him
    linarith

private theorem norm_sq_le_positive_effect {A : H →L[ℂ] H}
    (ha : IsPositive A) (hc : IsPositive (1 - A)) (z : H) :
    ‖A z‖ ^ 2 ≤ (inner ℂ z (A z)).re := by
  have hnonneg : 0 ≤ A := (ContinuousLinearMap.nonneg_iff_isPositive A).2 (positive_to_mathlib ha)
  have hle : A ≤ 1 := (ContinuousLinearMap.le_def _ _).2 (positive_to_mathlib hc)
  have hsq : A ^ 2 ≤ A := by
    simpa only [pow_one] using CStarAlgebra.pow_antitone hnonneg hle (show 1 ≤ 2 by decide)
  have hquad := ((ContinuousLinearMap.le_def _ _).1 hsq).re_inner_nonneg_right z
  rw [A.apply_norm_sq_eq_inner_adjoint_right, ha.1]
  change 0 ≤ (inner ℂ z ((A - A ^ 2) z)).re at hquad
  change (inner ℂ z ((A * A) z)).re ≤ _
  simpa only [pow_two, sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg] using hquad

/-- Sum the squared matrix coefficients of a positive contraction, with the state weights
on the column index. -/
private theorem tsum_weighted_coeff_le {I J L : Type*} {b : HilbertBasis I ℂ H} {rho : State b}
    (x : DensitySpectrum rho J) (c : HilbertBasis L ℂ H) {A : H →L[ℂ] H}
    (ha : IsPositive A) (hc : IsPositive (1 - A)) :
    (∑' w : L × J, (x.eigenvalue w.2 : ℝ≥0∞) *
      ENNReal.ofReal (Complex.normSq (inner ℂ (c w.1) (A (x.basis w.2))))) ≤
      ENNReal.ofReal (traceAcceptance b A rho.val.val) := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm, ofReal_trace_eq x ha]
  simp_rw [ENNReal.tsum_mul_left, tsum_basis_normSq]
  exact ENNReal.tsum_le_tsum fun j => mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (norm_sq_le_positive_effect ha hc (x.basis j))) _

private theorem normSq_add_le_two (a b : ℂ) :
    (1 / 2 : ℝ) * Complex.normSq (a + b) ≤ Complex.normSq a + Complex.normSq b := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)]

private theorem weighted_normSq_le (a b : ℂ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (1 / 2 : ℝ) * (min (p * Complex.normSq (a + b)) (q * Complex.normSq (a + b))) ≤
      p * Complex.normSq a + q * Complex.normSq b := by
  have h := mul_le_mul_of_nonneg_right (normSq_add_le_two a b) (le_min hp hq)
  calc
    _ = (1 / 2 : ℝ) * Complex.normSq (a + b) * min p q := by
      rw [← min_mul_of_nonneg _ _ (Complex.normSq_nonneg (a + b))]
      ring
    _ ≤ (Complex.normSq a + Complex.normSq b) * min p q := h
    _ ≤ p * Complex.normSq a + q * Complex.normSq b := by
      rw [add_mul, mul_comm p, mul_comm q]
      exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (Complex.normSq_nonneg _))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (Complex.normSq_nonneg _))

private theorem lower_add_mul_upper {Ω : Type*} (p q : Ω → ℝ≥0∞) (d : ℝ≥0∞) :
    lowerMass p q d + d * upperMass p q d = ∑' w, min (p w) (d * q w) := by
  classical
  rw [lowerMass, upperMass, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  apply tsum_congr
  intro w
  by_cases h : p w ≤ d * q w
  · simp [h, not_lt_of_ge h]
  · have h' := lt_of_not_ge h
    simp [h, h', min_eq_right h'.le]

theorem solution {I J L : Type*} (b : HilbertBasis I ℂ H)
    (rho sigma : State b) (x : DensitySpectrum rho J) (y : DensitySpectrum sigma L)
    (T : Effect H) (delta : ℝ) (hdelta : 0 < delta) :
    (1 / 2 : ℝ≥0∞) *
        (lowerMass (spectralP x y) (spectralQ x y) (ENNReal.ofReal delta) +
          ENNReal.ofReal delta *
            upperMass (spectralP x y) (spectralQ x y) (ENNReal.ofReal delta)) ≤
      ENNReal.ofReal (1 - traceAcceptance b T.val rho.val.val) +
        ENNReal.ofReal delta * ENNReal.ofReal (traceAcceptance b T.val sigma.val.val) := by
  classical
  let R : H →L[ℂ] H := 1 - T.val
  have hT : IsPositive T.val := T.property.1
  have hR : IsPositive R := T.property.2
  have hRc : IsPositive (1 - R) := by simpa [R] using hT
  let a (w : J × L) := inner ℂ (x.basis w.1) (R (y.basis w.2))
  let c (w : J × L) := inner ℂ (x.basis w.1) (T.val (y.basis w.2))
  let pr (w : J × L) : ℝ≥0∞ := ↑(x.eigenvalue w.1) * ENNReal.ofReal (Complex.normSq (a w))
  let qa (w : J × L) : ℝ≥0∞ := ↑(y.eigenvalue w.2) * ENNReal.ofReal (Complex.normSq (c w))
  have hpr : (∑' w, pr w) ≤ ENNReal.ofReal (traceAcceptance b R rho.val.val) := by
    rw [← (Equiv.prodComm L J).tsum_eq pr]
    simpa only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, pr, a,
      normSq_inner_apply_comm hR (x.basis _) (y.basis _)]
      using tsum_weighted_coeff_le x y.basis hR hRc
  have hqa : (∑' w, qa w) ≤ ENNReal.ofReal (traceAcceptance b T.val sigma.val.val) :=
    tsum_weighted_coeff_le y x.basis hT T.property.2
  rw [lower_add_mul_upper, ← ENNReal.tsum_mul_left, rejection_eq_trace x]
  calc
    _ ≤ (∑' w, (pr w + ENNReal.ofReal delta * qa w)) := by
      apply ENNReal.tsum_le_tsum
      intro w
      have hsum : a w + c w = inner ℂ (x.basis w.1) (y.basis w.2) := by
        simp only [a, c, R, sub_apply, one_apply_eq_self, inner_sub_right, sub_add_cancel]
      have h := ENNReal.ofReal_le_ofReal (weighted_normSq_le (a w) (c w)
        (x.eigenvalue w.1).coe_nonneg (mul_nonneg hdelta.le (y.eigenvalue w.2).coe_nonneg))
      rw [hsum] at h
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
        simp [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [ENNReal.ofReal_add
        (mul_nonneg (x.eigenvalue w.1).coe_nonneg (Complex.normSq_nonneg (a w)))
        (mul_nonneg (mul_nonneg hdelta.le (y.eigenvalue w.2).coe_nonneg)
          (Complex.normSq_nonneg (c w)))] at h
      simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), hhalf,
        ENNReal.ofReal_min, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_mul hdelta.le,
        ENNReal.ofReal_mul (mul_nonneg hdelta.le (NNReal.coe_nonneg _)), ENNReal.ofReal_coe_nnreal,
        mul_assoc, spectralP, spectralQ, pr, qa] using h
    _ = (∑' w, pr w) + ENNReal.ofReal delta * ∑' w, qa w := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ ≤ _ := add_le_add hpr (mul_le_mul_right hqa _)
