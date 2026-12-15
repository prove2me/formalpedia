-- Prove2me | solution 1 for LindenReversibility.eq_13
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:11:45.594228+00:00
-- url     : https://prove2.me/submissions/370a4bee-3f4d-4d84-937f-cb4a9cdaacf9

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_da.hex_b1.Def_QAlgorithms_Papers_Independent_Information100_P56
import Definitions.hex_bd.hex_00.Def_LindenReversibility_relEntropy
import Definitions.hex_c8.hex_88.Def_LindenReversibility_liftA
import Definitions.hex_db.hex_0a.Def_LindenReversibility_IsKrausFamily
import Definitions.hex_ac.hex_f4.Def_LindenReversibility_erBC

open QAlgorithms (act traceLeft traceRight pureDensity IsDensityMatrix)
open QAlgorithms.Papers.Independent.Information100.P56 (entropy)
open scoped Matrix ENNReal ComplexOrder

noncomputable section

namespace LREnt

lemma uL {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : Uᴴ * U = 1 := by
  have := Matrix.mem_unitaryGroup_iff'.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

lemma uR {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : U * Uᴴ = 1 := by
  have := Matrix.mem_unitaryGroup_iff.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

lemma trace_cfc_herm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (φ : ℝ → ℝ) :
    ((cfc φ A).trace).re = ∑ i, φ (hA.eigenvalues i) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp [Matrix.trace_diagonal]

lemma entropy_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (hX : X.IsHermitian) : entropy X = ∑ i, Real.negMulLog (hX.eigenvalues i) := by
  unfold entropy
  rw [trace_cfc_herm X hX, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.negMulLog]

lemma spec' {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [← Matrix.star_eq_conjTranspose]
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl

lemma mono {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ)
    (hB : B ∈ doublyStochastic ℝ ι)
    (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∑ i, Real.negMulLog (x i) ≤ ∑ i, Real.negMulLog (B.mulVec x i) := by
  have hrow : ∀ i, ∑ j, B i j • Real.negMulLog (x j) ≤ Real.negMulLog (B.mulVec x i) := by
    intro i
    have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := fun j => B i j)
      (p := x) (fun j _ => nonneg_of_mem_doublyStochastic hB)
      (sum_row_of_mem_doublyStochastic hB i) (fun j _ => Set.mem_Ici.2 (hx j))
    simpa [Matrix.mulVec, dotProduct] using this
  calc ∑ j, Real.negMulLog (x j) = ∑ i, ∑ j, B i j • Real.negMulLog (x j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hB j, one_smul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hrow i

lemma ds_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ)
    (hG : G ∈ Matrix.unitaryGroup ι ℂ) :
    (Matrix.of fun i j => Complex.normSq (G i j)) ∈ doublyStochastic ℝ ι := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => Complex.normSq_nonneg _, fun i => ?_, fun j => ?_⟩
  · have h := congrFun (congrFun (uR hG) i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have h2 := congrArg Complex.re h
    simp only [Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at h2
    rw [← h2]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]; rfl
  · have h := congrFun (congrFun (uL hG) j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have h2 := congrArg Complex.re h
    simp only [Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at h2
    rw [← h2]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]; rfl

lemma diag_conj_re {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) (d : ι → ℝ)
    (i : ι) :
    ((G * Matrix.diagonal (fun j => (d j : ℂ)) * Gᴴ) i i).re =
      ∑ j, Complex.normSq (G i j) * d j := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have : G i j * (d j : ℂ) * star (G i j) = ((Complex.normSq (G i j) * d j : ℝ) : ℂ) := by
    rw [mul_comm (G i j), mul_assoc, Complex.star_def, Complex.mul_conj]; push_cast; ring
  rw [this, Complex.ofReal_re]

lemma diag_ge {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (hX : X.PosSemidef)
    (V : Matrix ι ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ) :
    entropy X ≤ ∑ i, Real.negMulLog ((Vᴴ * X * V) i i).re := by
  have hH := hX.1
  set W : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hW : W ∈ Matrix.unitaryGroup ι ℂ := hH.eigenvectorUnitary.2
  set G := Vᴴ * W
  have hG : G ∈ Matrix.unitaryGroup ι ℂ := by
    have : Vᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      simpa [Matrix.star_eq_conjTranspose] using uL hV
    exact Submonoid.mul_mem _ this hW
  have hXe : Vᴴ * X * V = G * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Gᴴ := by
    conv_lhs => rw [spec' X hH]
    simp only [G, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rfl
  rw [entropy_eq X hH, hXe]
  have := mono _ (ds_of_unitary G hG) hH.eigenvalues (fun j => hX.eigenvalues_nonneg j)
  refine this.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_conj_re]; rfl

lemma concave_entropy {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (ρ : Fin n → Matrix ι ι ℂ) (hρ : ∀ k, (ρ k).PosSemidef) :
    ∑ k, p k * entropy (ρ k) ≤ entropy (∑ k, (p k : ℂ) • ρ k) := by
  set R := ∑ k, (p k : ℂ) • ρ k with hRdef
  have hR : R.PosSemidef := Matrix.posSemidef_sum _ fun k _ =>
    (hρ k).smul (by exact_mod_cast hp0 k)
  have hH := hR.1
  set V : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hV : V ∈ Matrix.unitaryGroup ι ℂ := hH.eigenvectorUnitary.2
  have e1 : Vᴴ * R * V = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
    conv_lhs => rw [spec' R hH]
    simp only [V, Matrix.mul_assoc, uR hV, Matrix.mul_one]
    rw [← Matrix.mul_assoc, uL hV, Matrix.one_mul, Matrix.mul_one]
  have hdiag : ∀ i, hH.eigenvalues i = ∑ k, p k * ((Vᴴ * ρ k * V) i i).re := by
    intro i
    have := congrArg Complex.re (congrFun (congrFun e1 i) i)
    rw [Matrix.diagonal_apply_eq, Complex.ofReal_re] at this
    rw [← this, hRdef, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.sum_apply]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
  have hd0 : ∀ k i, 0 ≤ ((Vᴴ * ρ k * V) i i).re := fun k i => by
    have := ((hρ k).conjTranspose_mul_mul_same V).diag_nonneg (i := i)
    exact (Complex.nonneg_iff.mp this).1
  rw [entropy_eq R hH]
  calc ∑ k, p k * entropy (ρ k)
      ≤ ∑ k, p k * ∑ i, Real.negMulLog ((Vᴴ * ρ k * V) i i).re :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (diag_ge (ρ k) (hρ k) V hV) (hp0 k)
    _ = ∑ i, ∑ k, p k * Real.negMulLog ((Vᴴ * ρ k * V) i i).re := by
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ i, Real.negMulLog (hH.eigenvalues i) := Finset.sum_le_sum fun i _ => by
        rw [hdiag i]
        have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := p)
          (p := fun k => ((Vᴴ * ρ k * V) i i).re) (fun k _ => hp0 k) hp1
          (fun k _ => Set.mem_Ici.2 (hd0 k i))
        simpa [smul_eq_mul] using this

lemma entropy_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (hX : X.PosSemidef) (htr : X.trace.re ≤ 1) : 0 ≤ entropy X := by
  rw [entropy_eq X hX.1]
  have hsum : ∑ i, hX.1.eigenvalues i = X.trace.re := by
    rw [hX.1.trace_eq_sum_eigenvalues]; simp
  refine Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (hX.eigenvalues_nonneg i) ?_
  calc hX.1.eigenvalues i ≤ ∑ j, hX.1.eigenvalues j :=
        Finset.single_le_sum (fun j _ => hX.eigenvalues_nonneg j) (Finset.mem_univ i)
    _ ≤ 1 := hsum ▸ htr

end LREnt

namespace LREnt

lemma cfc_eq_spec {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (g : ℝ → ℝ) :
    cfc g A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (g (hA.eigenvalues i) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    ← Matrix.star_eq_conjTranspose]
  rfl

lemma xlogx_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    cfc (fun x : ℝ => x * Real.log x) ρ = ρ * cfc Real.log ρ := by
  have hfin := Matrix.finite_real_spectrum (A := ρ)
  rw [cfc_mul (fun x : ℝ => x) Real.log ρ (hfin.continuousOn _) (hfin.continuousOn _)]
  by_cases h : IsSelfAdjoint ρ
  · rw [cfc_id' ℝ ρ]
  · rw [cfc_apply_of_not_predicate ρ h, cfc_apply_of_not_predicate ρ h]; simp

lemma tr_aux {ι : Type*} [Fintype ι] [DecidableEq ι] (U V : Matrix ι ι ℂ) (hU : Uᴴ * U = 1)
    (r t : ι → ℝ) :
    (U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ *
      (V * Matrix.diagonal (fun i => (t i : ℂ)) * Vᴴ)).trace.re =
      ∑ i, r i * ∑ j, Complex.normSq ((Uᴴ * V) i j) * t j := by
  have e : U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ *
      (V * Matrix.diagonal (fun i => (t i : ℂ)) * Vᴴ) =
      U * (Matrix.diagonal (fun i => (r i : ℂ)) * (Uᴴ * (V * (Matrix.diagonal (fun i => (t i : ℂ))
        * Vᴴ)))) := by
    simp only [Matrix.mul_assoc]
  have e' : Matrix.diagonal (fun i => (r i : ℂ)) * (Uᴴ * (V * (Matrix.diagonal (fun i => (t i : ℂ))
        * Vᴴ))) * U = Matrix.diagonal (fun i => (r i : ℂ)) *
      ((Uᴴ * V) * Matrix.diagonal (fun j => (t j : ℂ)) * (Uᴴ * V)ᴴ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, e', Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul, diag_conj_re]

lemma tr_mul_cfc {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ)
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (g : ℝ → ℝ) :
    (ρ * cfc g σ).trace.re = ∑ i, hρ.eigenvalues i *
      ∑ j, Complex.normSq (((hρ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
        (hσ.eigenvectorUnitary : Matrix ι ι ℂ)) i j) * g (hσ.eigenvalues j) := by
  have e1 := spec' ρ hρ
  have e2 := cfc_eq_spec σ hσ g
  calc (ρ * cfc g σ).trace.re = ((hρ.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
        (hρ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * ((hσ.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i => (g (hσ.eigenvalues i) : ℂ)) *
        (hσ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ)).trace.re := by
          rw [← e2]; exact congrArg (fun M => (M * cfc g σ).trace.re) e1
    _ = _ := tr_aux _ _ (uL hρ.eigenvectorUnitary.2) _ _

lemma col_aux {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℂ) (hV : Vᴴ * V = 1)
    (s : ι → ℝ) (j : ι) (hs : s j = 0) :
    (V * Matrix.diagonal (fun i => (s i : ℂ)) * Vᴴ) *ᵥ (V *ᵥ Pi.single j 1) = 0 := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single]
  simp [hs]

lemma klein {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (htr : ρ.trace = σ.trace)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    0 ≤ (cfc (fun x : ℝ => x * Real.log x) ρ - ρ * cfc Real.log σ).trace.re := by
  have hρH := hρ.1
  have hσH := hσ.1
  set U : Matrix ι ι ℂ := (hρH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set V : Matrix ι ι ℂ := (hσH.eigenvectorUnitary : Matrix ι ι ℂ) with hV
  have hUu : U ∈ Matrix.unitaryGroup ι ℂ := hρH.eigenvectorUnitary.2
  have hVu : V ∈ Matrix.unitaryGroup ι ℂ := hσH.eigenvectorUnitary.2
  set r := hρH.eigenvalues
  set s := hσH.eigenvalues
  set G := Uᴴ * V with hG
  have hGu : G ∈ Matrix.unitaryGroup ι ℂ := by
    have : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      simpa [Matrix.star_eq_conjTranspose] using uL hUu
    exact Submonoid.mul_mem _ this hVu
  set Bm : Matrix ι ι ℝ := Matrix.of fun i j => Complex.normSq (G i j) with hBm
  have hB := ds_of_unitary G hGu
  have hr0 : ∀ i, 0 ≤ r i := hρ.eigenvalues_nonneg
  have hs0 : ∀ j, 0 ≤ s j := hσ.eigenvalues_nonneg
  have h1 : (cfc (fun x : ℝ => x * Real.log x) ρ).trace.re = ∑ i, r i * Real.log (r i) :=
    trace_cfc_herm ρ hρH _
  have h2 : (ρ * cfc Real.log σ).trace.re = ∑ i, r i * ∑ j, Bm i j * Real.log (s j) :=
    tr_mul_cfc ρ σ hρH hσH Real.log
  have hsum : ∑ i, r i = ∑ j, s j := by
    have := congrArg Complex.re htr
    rw [hρH.trace_eq_sum_eigenvalues, hσH.trace_eq_sum_eigenvalues] at this
    simpa using this
  -- support
  have hsupp : ∀ i j, s j = 0 → r i * Bm i j = 0 := by
    intro i j hsj
    set e : ι → ℂ := Pi.single j 1
    have hσv : σ *ᵥ (V *ᵥ e) = 0 := by
      have hσeq : σ = V * Matrix.diagonal (fun i => (s i : ℂ)) * Vᴴ := spec' σ hσH
      rw [congrArg (· *ᵥ (V *ᵥ e)) hσeq]
      exact col_aux V (uL hVu) s j hsj
    have hρv : ρ *ᵥ (V *ᵥ e) = 0 := by
      have := hker (show V *ᵥ e ∈ LinearMap.ker σ.mulVecLin by simpa using hσv)
      simpa using this
    have hjj : (Vᴴ * ρ * V) j j = 0 := by
      have : (Vᴴ * ρ * V) *ᵥ e = 0 := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hρv, Matrix.mulVec_zero]
      have h' := congrFun this j
      rw [Matrix.mulVec_single_one] at h'
      simpa using h'
    have hconj : Vᴴ * ρ * V = Gᴴ * Matrix.diagonal (fun i => (r i : ℂ)) * Gᴴᴴ := by
      have hρeq : ρ = U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ := spec' ρ hρH
      rw [congrArg (fun M => Vᴴ * M * V) hρeq]
      simp only [hG, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    have hre := diag_conj_re Gᴴ r j
    rw [← hconj, hjj, Complex.zero_re] at hre
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (Complex.normSq_nonneg _) (hr0 i))).1 hre.symm i (Finset.mem_univ _)
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_conj] at hterm
    simp only [hBm, Matrix.of_apply]; linarith
  have hpt : ∀ i j, Bm i j * (r i - s j) ≤
      Bm i j * (r i * Real.log (r i) - r i * Real.log (s j)) := by
    intro i j
    have hb : 0 ≤ Bm i j := nonneg_of_mem_doublyStochastic hB
    rcases (hr0 i).eq_or_lt with hri | hri
    · rw [← hri]; simp only [zero_mul, sub_zero, zero_sub, mul_neg, mul_zero]
      exact neg_nonpos.mpr (mul_nonneg hb (hs0 j))
    rcases (hs0 j).eq_or_lt with hsj | hsj
    · have := hsupp i j hsj.symm
      have : Bm i j = 0 := by
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · exact h
      rw [this]; simp
    · apply mul_le_mul_of_nonneg_left _ hb
      have hl := Real.log_le_sub_one_of_pos (div_pos hsj hri)
      rw [Real.log_div hsj.ne' hri.ne'] at hl
      have : r i * (Real.log (s j) - Real.log (r i)) ≤ r i * (s j / r i - 1) :=
        mul_le_mul_of_nonneg_left hl hri.le
      have e3 : r i * (s j / r i - 1) = s j - r i := by field_simp
      rw [e3] at this
      linarith
  rw [Matrix.trace_sub, Complex.sub_re, h1, h2]
  have hrow : ∀ i, ∑ j, Bm i j = 1 := sum_row_of_mem_doublyStochastic hB
  have hcol : ∀ j, ∑ i, Bm i j = 1 := sum_col_of_mem_doublyStochastic hB
  have eA : ∑ i, r i * Real.log (r i) - ∑ i, r i * ∑ j, Bm i j * Real.log (s j) =
      ∑ i, ∑ j, Bm i j * (r i * Real.log (r i) - r i * Real.log (s j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [← Finset.sum_mul, hrow, one_mul]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  have eB : ∑ i, ∑ j, Bm i j * (r i - s j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => Bm i j * s j)]
    have : ∑ i, ∑ j, Bm i j * r i = ∑ i, r i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hrow, one_mul]
    have h2' : ∑ j, ∑ i, Bm i j * s j = ∑ j, s j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hcol, one_mul]
    rw [this, h2', hsum, sub_self]
  rw [eA, ← eB]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j

end LREnt

namespace LREnt

lemma ker_mix {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (ρk : Fin n → Matrix I I ℂ) (hρk : ∀ k, (ρk k).PosSemidef)
    (k : Fin n) (hk : p k ≠ 0) :
    LinearMap.ker (∑ k, (p k : ℂ) • ρk k).mulVecLin ≤ LinearMap.ker (ρk k).mulVecLin := by
  intro v hv
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  have h0 : star v ⬝ᵥ ((∑ k, (p k : ℂ) • ρk k) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
  rw [Matrix.sum_mulVec, dotProduct_sum] at h0
  have h0re := congrArg Complex.re h0
  rw [Complex.re_sum, Complex.zero_re] at h0re
  have hterm : ∀ j, (star v ⬝ᵥ (((p j : ℂ) • ρk j) *ᵥ v)).re =
      p j * (star v ⬝ᵥ (ρk j *ᵥ v)).re := by
    intro j
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp only [hterm] at h0re
  have hnn : ∀ j, 0 ≤ p j * (star v ⬝ᵥ (ρk j *ᵥ v)).re := fun j =>
    mul_nonneg (hp0 j) ((hρk j).re_dotProduct_nonneg v)
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).1 h0re k (Finset.mem_univ _)
  have hre : (star v ⬝ᵥ (ρk k *ᵥ v)).re = 0 := by
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hk
    · exact h
  have hnonneg := (hρk k).dotProduct_mulVec_nonneg v
  have him : (star v ⬝ᵥ (ρk k *ᵥ v)).im = 0 := ((Complex.nonneg_iff.mp hnonneg).2).symm
  have hz : star v ⬝ᵥ (ρk k *ᵥ v) = 0 := Complex.ext hre him
  exact ((hρk k).dotProduct_mulVec_zero_iff v).mp hz

end LREnt

open LREnt in
theorem donald_id {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (ρk : Fin n → Matrix I I ℂ)
    (hρk : ∀ k, IsDensityMatrix (ρk k)) (ρ : Matrix I I ℂ) (hρ : ρ = ∑ k, (p k : ℂ) • ρk k)
    (σ : Matrix I I ℂ) (hσ : IsDensityMatrix σ) :
    ∑ k, ENNReal.ofReal (p k) * LindenReversibility.relEntropy (ρk k) σ =
      ∑ k, ENNReal.ofReal (p k) * LindenReversibility.relEntropy (ρk k) ρ +
        LindenReversibility.relEntropy ρ σ := by
  have hpsd : ∀ k, (ρk k).PosSemidef := fun k => (hρk k).1
  have hρpsd : ρ.PosSemidef := by
    rw [hρ]; exact Matrix.posSemidef_sum _ fun k _ => (hpsd k).smul (by exact_mod_cast hp0 k)
  have hρtr : ρ.trace = 1 := by
    rw [hρ, Matrix.trace_sum]
    simp only [Matrix.trace_smul, (hρk _).2, smul_eq_mul, mul_one]
    exact_mod_cast hp1
  have hkerk : ∀ k, p k ≠ 0 → LinearMap.ker ρ.mulVecLin ≤ LinearMap.ker (ρk k).mulVecLin := by
    intro k hk; rw [hρ]; exact ker_mix p hp0 ρk hpsd k hk
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · set T : Matrix I I ℂ → Matrix I I ℂ → ℝ := fun X Y =>
      (cfc (fun x : ℝ => x * Real.log x) X - X * cfc Real.log Y).trace.re with hT
    have t1 : ∀ k, ENNReal.ofReal (p k) * LindenReversibility.relEntropy (ρk k) σ =
        ENNReal.ofReal (p k * T (ρk k) σ) := by
      intro k
      by_cases hk : p k = 0
      · simp [hk]
      · rw [LindenReversibility.relEntropy, if_pos (hker.trans (hkerk k hk)),
          ← ENNReal.ofReal_mul (hp0 k)]
    have t2 : ∀ k, ENNReal.ofReal (p k) * LindenReversibility.relEntropy (ρk k) ρ =
        ENNReal.ofReal (p k * T (ρk k) ρ) := by
      intro k
      by_cases hk : p k = 0
      · simp [hk]
      · rw [LindenReversibility.relEntropy, if_pos (hkerk k hk), ← ENNReal.ofReal_mul (hp0 k)]
    have t3 : LindenReversibility.relEntropy ρ σ = ENNReal.ofReal (T ρ σ) := by
      rw [LindenReversibility.relEntropy, if_pos hker]
    have n1 : ∀ k, 0 ≤ p k * T (ρk k) σ := by
      intro k
      by_cases hk : p k = 0
      · simp [hk]
      · exact mul_nonneg (hp0 k) (klein _ _ (hpsd k) hσ.1 (by rw [(hρk k).2, hσ.2])
          (hker.trans (hkerk k hk)))
    have n2 : ∀ k, 0 ≤ p k * T (ρk k) ρ := by
      intro k
      by_cases hk : p k = 0
      · simp [hk]
      · exact mul_nonneg (hp0 k) (klein _ _ (hpsd k) hρpsd (by rw [(hρk k).2, hρtr])
          (hkerk k hk))
    have n3 : 0 ≤ T ρ σ := klein _ _ hρpsd hσ.1 (by rw [hρtr, hσ.2]) hker
    simp only [t1, t2, t3]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => n1 k,
      ← ENNReal.ofReal_sum_of_nonneg fun k _ => n2 k,
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => n2 k) n3]
    congr 1
    have lin : ∀ M : Matrix I I ℂ, ∑ k, p k * (ρk k * M).trace.re = (ρ * M).trace.re := by
      intro M
      rw [hρ, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hl1 := lin (cfc Real.log σ)
    have hl2 := lin (cfc Real.log ρ)
    have hx : (cfc (fun x : ℝ => x * Real.log x) ρ).trace.re = (ρ * cfc Real.log ρ).trace.re := by
      rw [xlogx_eq]
    simp only [hT, Matrix.trace_sub, Complex.sub_re, mul_sub, Finset.sum_sub_distrib]
    linarith
  · obtain ⟨v, hv1, hv2⟩ := SetLike.not_le_iff_exists.mp hker
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv1 hv2
    have hsum : ∑ k, (p k : ℂ) • (ρk k *ᵥ v) ≠ 0 := by
      rw [hρ, Matrix.sum_mulVec] at hv2
      simpa [Matrix.smul_mulVec] using hv2
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hpk : p k ≠ 0 := by intro h; apply hk; simp [h]
    have hρkv : ρk k *ᵥ v ≠ 0 := by intro h; apply hk; simp [h]
    have htop : LindenReversibility.relEntropy (ρk k) σ = ⊤ := by
      rw [LindenReversibility.relEntropy, if_neg]
      intro hle
      have := hle (show v ∈ LinearMap.ker σ.mulVecLin by simpa using hv1)
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
      exact hρkv this
    have htop2 : LindenReversibility.relEntropy ρ σ = ⊤ := by
      rw [LindenReversibility.relEntropy, if_neg hker]
    rw [htop2, add_top, ENNReal.sum_eq_top]
    refine ⟨k, Finset.mem_univ _, ?_⟩
    rw [htop, ENNReal.mul_top]
    simpa using lt_of_le_of_ne (hp0 k) (Ne.symm hpk)

namespace LRRes

def resh {A D : Type*} (φ : EuclideanSpace ℂ (A × D)) : Matrix A D ℂ :=
  Matrix.of fun a d => φ (a, d)

lemma tr_pd {A D : Type*} [Fintype D] (φ : EuclideanSpace ℂ (A × D)) :
    traceRight (pureDensity φ) = resh φ * (resh φ)ᴴ := by
  ext a a'; simp [traceRight, pureDensity, resh, Matrix.mul_apply]

lemma resh_act {A D : Type*} [Fintype A] [DecidableEq A] [Fintype D] (X : Matrix D D ℂ)
    (φ : EuclideanSpace ℂ (A × D)) :
    resh (act (Matrix.kronecker (1 : Matrix A A ℂ) X) φ) = resh φ * Xᵀ := by
  ext a d
  simp [resh, act, Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Matrix.mul_apply, mul_comm]

lemma resh_smul {A D : Type*} (c : ℝ) (φ : EuclideanSpace ℂ (A × D)) :
    resh (c • φ) = (c : ℂ) • resh φ := by
  ext a d; simp [resh, Complex.real_smul]

lemma tr_pd_psd {A D : Type*} [Fintype A] [Fintype D] (φ : EuclideanSpace ℂ (A × D)) :
    (traceRight (pureDensity φ)).PosSemidef := by
  rw [tr_pd]; exact Matrix.posSemidef_self_mul_conjTranspose _

lemma tr_pd_trace {A D : Type*} [Fintype A] [Fintype D] (φ : EuclideanSpace ℂ (A × D)) :
    (traceRight (pureDensity φ)).trace.re = ‖φ‖ ^ 2 := by
  rw [tr_pd, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, resh,
    Matrix.of_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma tr_pd_smul {A D : Type*} [Fintype D] (c : ℝ) (φ : EuclideanSpace ℂ (A × D)) :
    traceRight (pureDensity (c • φ)) = ((c ^ 2 : ℝ) : ℂ) • traceRight (pureDensity φ) := by
  rw [tr_pd, tr_pd, resh_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  congr 1; simp [Complex.star_def, sq]

lemma sum_tr {A D : Type*} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] {n : ℕ}
    (X : Fin n → Matrix D D ℂ) (hX : ∑ k, (X k)ᴴ * X k = 1) (φ : EuclideanSpace ℂ (A × D)) :
    ∑ k, traceRight (pureDensity (act (Matrix.kronecker (1 : Matrix A A ℂ) (X k)) φ)) =
      traceRight (pureDensity φ) := by
  simp only [tr_pd, resh_act]
  have : ∀ k, resh φ * (X k)ᵀ * (resh φ * (X k)ᵀ)ᴴ =
      resh φ * ((X k)ᴴ * X k)ᵀ * (resh φ)ᴴ := by
    intro k
    rw [Matrix.conjTranspose_mul, Matrix.transpose_mul,
      Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]
    simp only [Matrix.mul_assoc]
  simp only [this]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.transpose_sum, hX, Matrix.transpose_one,
    Matrix.mul_one]

lemma kraus_kron_left {B C : Type*} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {n : ℕ} (K : Fin n → Matrix B B ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1) :
    ∑ k, (Matrix.kronecker (K k) (1 : Matrix C C ℂ))ᴴ * Matrix.kronecker (K k) 1 = 1 := by
  have e : ∀ k, (Matrix.kronecker (K k) (1 : Matrix C C ℂ))ᴴ * Matrix.kronecker (K k) 1 =
      Matrix.kronecker ((K k)ᴴ * K k) (1 : Matrix C C ℂ) := by
    intro k
    change (Matrix.kroneckerMap (· * ·) (K k) (1 : Matrix C C ℂ))ᴴ *
      Matrix.kroneckerMap (· * ·) (K k) 1 = Matrix.kroneckerMap (· * ·) ((K k)ᴴ * K k) 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]; simp
  simp only [e]
  change ∑ k, Matrix.kroneckerMap (· * ·) ((K k)ᴴ * K k) (1 : Matrix C C ℂ) = 1
  have : ∑ k, Matrix.kroneckerMap (· * ·) ((K k)ᴴ * K k) (1 : Matrix C C ℂ) =
      Matrix.kroneckerMap (· * ·) (∑ k, (K k)ᴴ * K k) (1 : Matrix C C ℂ) := by
    ext i j; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [this, hK]; exact Matrix.one_kronecker_one

lemma kraus_kron_right {B C : Type*} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {n : ℕ} (K : Fin n → Matrix C C ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1) :
    ∑ k, (Matrix.kronecker (1 : Matrix B B ℂ) (K k))ᴴ * Matrix.kronecker 1 (K k) = 1 := by
  have e : ∀ k, (Matrix.kronecker (1 : Matrix B B ℂ) (K k))ᴴ * Matrix.kronecker 1 (K k) =
      Matrix.kronecker (1 : Matrix B B ℂ) ((K k)ᴴ * K k) := by
    intro k
    change (Matrix.kroneckerMap (· * ·) (1 : Matrix B B ℂ) (K k))ᴴ *
      Matrix.kroneckerMap (· * ·) 1 (K k) = Matrix.kroneckerMap (· * ·) 1 ((K k)ᴴ * K k)
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]; simp
  simp only [e]
  change ∑ k, Matrix.kroneckerMap (· * ·) (1 : Matrix B B ℂ) ((K k)ᴴ * K k) = 1
  have : ∑ k, Matrix.kroneckerMap (· * ·) (1 : Matrix B B ℂ) ((K k)ᴴ * K k) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix B B ℂ) (∑ k, (K k)ᴴ * K k) := by
    ext i j; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  rw [this, hK]; exact Matrix.one_kronecker_one

end LRRes

namespace LRSwap

lemma cfc_eq_aeval {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (hX : X.IsHermitian) (f : ℝ → ℝ) (P : Polynomial ℝ)
    (hP : ∀ x ∈ spectrum ℝ X, P.eval x = f x) :
    cfc f X = Polynomial.aeval X P := by
  rw [← cfc_polynomial P X hX.isSelfAdjoint]
  exact cfc_congr fun x hx => (hP x hx).symm

lemma trace_aeval_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) (hXY : ∀ m, 1 ≤ m → (X ^ m).trace = (Y ^ m).trace)
    (P : Polynomial ℝ) (hP0 : P.coeff 0 = 0) :
    (Polynomial.aeval X P).trace = (Polynomial.aeval Y P).trace := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.trace_sum,
    Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi; simp [hP0]
  · rw [Matrix.trace_smul, Matrix.trace_smul, hXY i hi]

lemma trace_cfc_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hXY : ∀ m, 1 ≤ m → (X ^ m).trace = (Y ^ m).trace) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    (cfc f X).trace = (cfc f Y).trace := by
  classical
  have hfinX := Matrix.finite_real_spectrum (A := X)
  have hfinY := Matrix.finite_real_spectrum (A := Y)
  set S : Finset ℝ := hfinX.toFinset ∪ hfinY.toFinset ∪ {0}
  set P : Polynomial ℝ := Lagrange.interpolate S id f
  have hP : ∀ x ∈ S, P.eval x = f x := by
    intro x hx
    have := Lagrange.eval_interpolate_at_node (s := S) (v := id) f Function.injective_id.injOn hx
    simpa [P] using this
  have hP0 : P.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hP 0 (by simp [S]), hf0]
  rw [cfc_eq_aeval X hX f P fun x hx => hP x (by simp [S, hx]),
    cfc_eq_aeval Y hY f P fun x hx => hP x (by simp [S, hx])]
  exact trace_aeval_eq X Y hXY P hP0

lemma pow_MMh {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (k : ℕ) : (M * Mᴴ) ^ (k + 1) = M * (Mᴴ * M) ^ k * Mᴴ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]

lemma trace_pow_swap {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (k : ℕ) (hk : 1 ≤ k) : ((M * Mᴴ) ^ k).trace = ((Mᴴ * M) ^ k).trace := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_MMh, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

lemma tl_pd {A D : Type*} [Fintype A] (φ : EuclideanSpace ℂ (A × D)) :
    traceLeft (pureDensity φ) = (LRRes.resh φ)ᵀ * ((LRRes.resh φ)ᵀ)ᴴ := by
  ext a a'; simp [traceLeft, pureDensity, LRRes.resh, Matrix.mul_apply]

lemma ent_swap {A D : Type*} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (φ : EuclideanSpace ℂ (A × D)) :
    entropy (traceLeft (pureDensity φ)) = entropy (traceRight (pureDensity φ)) := by
  rw [tl_pd, LRRes.tr_pd]
  set M := LRRes.resh φ
  unfold entropy
  have h1 : (Mᵀ * Mᵀᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self _
  have h2 : (M * Mᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self _
  have hpow : ∀ k, 1 ≤ k → ((Mᵀ * Mᵀᴴ) ^ k).trace = ((M * Mᴴ) ^ k).trace := by
    intro k hk
    rw [trace_pow_swap _ k hk]
    have : Mᵀᴴ * Mᵀ = (M * Mᴴ)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]
    rw [this, ← Matrix.transpose_pow, Matrix.trace_transpose]
  have key := trace_cfc_eq _ _ h1 h2 hpow (fun x : ℝ => x * Real.log x) (by simp)
  rw [key]

end LRSwap

namespace LRSwap
open LRRes

lemma resh_actA {A D : Type*} [Fintype A] [Fintype D] [DecidableEq D] (X : Matrix A A ℂ)
    (φ : EuclideanSpace ℂ (A × D)) :
    resh (act (Matrix.kronecker X (1 : Matrix D D ℂ)) φ) = X * resh φ := by
  ext a d
  simp [resh, act, Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Matrix.mul_apply]

lemma sum_tl {A D : Type*} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] {n : ℕ}
    (X : Fin n → Matrix A A ℂ) (hX : ∑ k, (X k)ᴴ * X k = 1) (φ : EuclideanSpace ℂ (A × D)) :
    ∑ k, traceLeft (pureDensity (act (Matrix.kronecker (X k) (1 : Matrix D D ℂ)) φ)) =
      traceLeft (pureDensity φ) := by
  simp only [tl_pd, resh_actA]
  have : ∀ k, (X k * resh φ)ᵀ * ((X k * resh φ)ᵀ)ᴴ =
      (resh φ)ᵀ * ((X k)ᴴ * X k)ᵀ * ((resh φ)ᵀ)ᴴ := by
    intro k
    rw [Matrix.transpose_mul, Matrix.conjTranspose_mul, Matrix.transpose_mul,
      Matrix.conjTranspose_transpose_eq_transpose_conjTranspose (X k)]
    simp only [Matrix.mul_assoc]
  simp only [this]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.transpose_sum, hX, Matrix.transpose_one,
    Matrix.mul_one]

lemma tl_pd_psd {A D : Type*} [Fintype A] [Fintype D] (φ : EuclideanSpace ℂ (A × D)) :
    (traceLeft (pureDensity φ)).PosSemidef := by
  rw [tl_pd]; exact Matrix.posSemidef_self_mul_conjTranspose _

lemma tl_pd_trace {A D : Type*} [Fintype A] [Fintype D] (φ : EuclideanSpace ℂ (A × D)) :
    (traceLeft (pureDensity φ)).trace.re = ‖φ‖ ^ 2 := by
  have h : ((resh φ)ᵀ * ((resh φ)ᵀ)ᴴ).trace = (resh φ * (resh φ)ᴴ).trace := by
    rw [Matrix.trace_mul_comm, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
      ← Matrix.transpose_mul, Matrix.trace_transpose]
  rw [tl_pd, h, ← tr_pd, tr_pd_trace]

lemma tl_pd_smul {A D : Type*} [Fintype A] (c : ℝ) (φ : EuclideanSpace ℂ (A × D)) :
    traceLeft (pureDensity (c • φ)) = ((c ^ 2 : ℝ) : ℂ) • traceLeft (pureDensity φ) := by
  rw [tl_pd, tl_pd, resh_smul, Matrix.transpose_smul, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1; simp [Complex.star_def, sq]

end LRSwap

namespace LRSwap

lemma psd_trace_real {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (hX : X.PosSemidef) : X.trace = ((X.trace.re : ℝ) : ℂ) := by
  rw [hX.1.trace_eq_sum_eigenvalues]; simp

lemma sep_density {B C : Type*} [Fintype B] [DecidableEq B] [Nonempty B] [Fintype C]
    [DecidableEq C] [Nonempty C] (σ : Matrix (B × C) (B × C) ℂ)
    (hσ : QAlgorithms.Entanglement.IsSeparableDensity σ) : QAlgorithms.IsDensityMatrix σ := by
  obtain ⟨q, w, A, Bm, hw, hw1, hAB, rfl⟩ := hσ
  refine ⟨Matrix.posSemidef_sum _ fun j _ => ?_, ?_⟩
  · exact Matrix.PosSemidef.smul (Matrix.PosSemidef.kronecker (hAB j).1.1 (hAB j).2.1)
      (by exact_mod_cast hw j)
  · rw [Matrix.trace_sum]
    have : ∀ j, (((w j : ℂ) • Matrix.kronecker (A j) (Bm j))).trace = (w j : ℂ) := by
      intro j
      rw [Matrix.trace_smul]
      change (w j : ℂ) • (Matrix.kroneckerMap (· * ·) (A j) (Bm j)).trace = _
      rw [Matrix.trace_kronecker, (hAB j).1.2, (hAB j).2.2]; simp
    simp only [this]; exact_mod_cast hw1

end LRSwap

open LindenReversibility LREnt LRRes LRSwap in
theorem solution {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype C] [DecidableEq C] [Nonempty C]
    (ψ : EuclideanSpace ℂ (A × (B × C))) (hψ : ‖ψ‖ = 1)
    {n : ℕ} (K : Fin n → Matrix A A ℂ) (hK : IsKrausFamily K) :
    let φ : Fin n → EuclideanSpace ℂ (A × (B × C)) := fun k => act (liftA (K k)) ψ
    let p : Fin n → ℝ := fun k => ‖φ k‖ ^ 2
    let ψk : Fin n → EuclideanSpace ℂ (A × (B × C)) := fun k => (‖φ k‖⁻¹ : ℝ) • φ k
    (∑ k, ENNReal.ofReal (p k) * erBC (ψk k) ≤
        erBC ψ + ∑ k, ENNReal.ofReal (p k) *
          relEntropy (traceLeft (pureDensity (ψk k))) (traceLeft (pureDensity ψ))) ∧
    (∑ k, ENNReal.ofReal (p k) *
          relEntropy (traceLeft (pureDensity (ψk k))) (traceLeft (pureDensity ψ)) +
        ∑ k, ENNReal.ofReal (p k) * ENNReal.ofReal (entropy (traceLeft (pureDensity (ψk k)))) =
      ENNReal.ofReal (entropy (traceLeft (pureDensity ψ)))) ∧
    (entropy (traceLeft (pureDensity ψ)) = entropy (traceRight (pureDensity ψ)) ∧
      ∀ k, entropy (traceLeft (pureDensity (ψk k))) =
        entropy (traceRight (pureDensity (ψk k)))) := by
  intro φ p ψk
  set ρ := traceLeft (pureDensity ψ) with hρdef
  set R : Fin n → Matrix (B × C) (B × C) ℂ := fun k => traceLeft (pureDensity (φ k)) with hR
  have hsum : ∑ k, R k = ρ := sum_tl K hK ψ
  have hp0 : ∀ k, 0 ≤ p k := fun k => sq_nonneg _
  have hRtr : ∀ k, (R k).trace.re = p k := fun k => tl_pd_trace (φ k)
  have hp1 : ∑ k, p k = 1 := by
    have := congrArg (fun M => (Matrix.trace M).re) hsum
    simp only [Matrix.trace_sum, Complex.re_sum, hRtr, hρdef, tl_pd_trace, hψ] at this
    simpa using this
  have hR0 : ∀ k, p k = 0 → R k = 0 := by
    intro k hk
    have : φ k = 0 := by
      have : ‖φ k‖ = 0 := pow_eq_zero_iff (by norm_num) |>.mp hk
      exact norm_eq_zero.mp this
    simp only [hR, this]
    ext a b; simp [traceLeft, pureDensity]
  set ρ' : Fin n → Matrix (B × C) (B × C) ℂ := fun k => traceLeft (pureDensity (ψk k)) with hρ'
  have hρ'eq : ∀ k, ρ' k = (((p k)⁻¹ : ℝ) : ℂ) • R k := by
    intro k; simp only [hρ', ψk, hR]; rw [tl_pd_smul, inv_pow]
  have hρpsd : ρ.PosSemidef := tl_pd_psd ψ
  have hρtr : ρ.trace = 1 := by
    rw [psd_trace_real ρ hρpsd, hρdef, tl_pd_trace, hψ]; simp
  set ρ'' : Fin n → Matrix (B × C) (B × C) ℂ := fun k => if p k = 0 then ρ else ρ' k with hρ''
  have hdens : ∀ k, QAlgorithms.IsDensityMatrix (ρ'' k) := by
    intro k
    by_cases hk : p k = 0
    · simp only [hρ'', if_pos hk]; exact ⟨hρpsd, hρtr⟩
    · simp only [hρ'', if_neg hk, hρ'eq]
      have hRpsd : (R k).PosSemidef := tl_pd_psd (φ k)
      refine ⟨hRpsd.smul (by exact_mod_cast inv_nonneg.mpr (hp0 k)), ?_⟩
      rw [Matrix.trace_smul, psd_trace_real _ hRpsd, hRtr k, smul_eq_mul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hk, Complex.ofReal_one]
  have hmix : ρ = ∑ k, (p k : ℂ) • ρ'' k := by
    rw [← hsum]; refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : p k = 0
    · rw [hR0 k hk]; simp [hk]
    · simp only [hρ'', if_neg hk, hρ'eq, smul_smul]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hk, Complex.ofReal_one, one_smul]
  have hswap : ∀ (g : Matrix (B × C) (B × C) ℂ → ℝ≥0∞) k,
      ENNReal.ofReal (p k) * g (ρ' k) = ENNReal.ofReal (p k) * g (ρ'' k) := by
    intro g k
    by_cases hk : p k = 0
    · simp [hk]
    · simp only [hρ'', if_neg hk]
  refine ⟨?_, ?_, ent_swap ψ, fun k => ent_swap (ψk k)⟩
  · show ∑ k, ENNReal.ofReal (p k) * relEntEnt (ρ' k) ≤
      relEntEnt ρ + ∑ k, ENNReal.ofReal (p k) * relEntropy (ρ' k) ρ
    simp only [hswap relEntEnt, hswap (fun X => relEntropy X ρ)]
    rw [show relEntEnt ρ = ⨅ σ, ⨅ (_ : QAlgorithms.Entanglement.IsSeparableDensity σ),
      relEntropy ρ σ from rfl, ENNReal.iInf_add]
    refine le_iInf fun σ => ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun hσ => ?_
    have hD := donald_id p hp0 hp1 ρ'' hdens ρ hmix σ (sep_density σ hσ)
    calc ∑ k, ENNReal.ofReal (p k) * relEntEnt (ρ'' k)
        ≤ ∑ k, ENNReal.ofReal (p k) * relEntropy (ρ'' k) σ :=
          Finset.sum_le_sum fun k _ => by gcongr; exact iInf₂_le σ hσ
      _ = _ := by rw [hD, add_comm]
  · show ∑ k, ENNReal.ofReal (p k) * relEntropy (ρ' k) ρ +
        ∑ k, ENNReal.ofReal (p k) * ENNReal.ofReal (entropy (ρ' k)) =
      ENNReal.ofReal (entropy ρ)
    simp only [hswap (fun X => relEntropy X ρ), hswap (fun X => ENNReal.ofReal (entropy X))]
    set T : Matrix (B × C) (B × C) ℂ → ℝ := fun X =>
      (cfc (fun x : ℝ => x * Real.log x) X - X * cfc Real.log ρ).trace.re with hT
    have hpsd'' : ∀ k, (ρ'' k).PosSemidef := fun k => (hdens k).1
    have t1 : ∀ k, ENNReal.ofReal (p k) * relEntropy (ρ'' k) ρ =
        ENNReal.ofReal (p k * T (ρ'' k)) := by
      intro k
      by_cases hk : p k = 0
      · simp [hk]
      · rw [relEntropy, if_pos (by rw [hmix]; exact ker_mix p hp0 ρ'' hpsd'' k hk),
          ← ENNReal.ofReal_mul (hp0 k)]
    have n1 : ∀ k, 0 ≤ p k * T (ρ'' k) := by
      intro k
      by_cases hk : p k = 0
      · simp [hk]
      · exact mul_nonneg (hp0 k) (klein _ _ (hpsd'' k) hρpsd (by rw [(hdens k).2, hρtr])
          (by rw [hmix]; exact ker_mix p hp0 ρ'' hpsd'' k hk))
    have n2 : ∀ k, 0 ≤ p k * entropy (ρ'' k) := fun k =>
      mul_nonneg (hp0 k) (entropy_nonneg _ (hpsd'' k) (by rw [(hdens k).2]; simp))
    have t2 : ∀ k, ENNReal.ofReal (p k) * ENNReal.ofReal (entropy (ρ'' k)) =
        ENNReal.ofReal (p k * entropy (ρ'' k)) := fun k => (ENNReal.ofReal_mul (hp0 k)).symm
    simp only [t1, t2]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => n1 k,
      ← ENNReal.ofReal_sum_of_nonneg fun k _ => n2 k,
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => n1 k)
        (Finset.sum_nonneg fun k _ => n2 k)]
    congr 1
    have lin0 : ∀ M : Matrix (B × C) (B × C) ℂ,
        ∑ k, p k * (ρ'' k * M).trace.re = (ρ * M).trace.re := by
      intro M
      rw [hmix, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have lin := lin0 (cfc Real.log ρ)
    have hx : (cfc (fun x : ℝ => x * Real.log x) ρ).trace.re = (ρ * cfc Real.log ρ).trace.re := by
      rw [xlogx_eq]
    simp only [hT, entropy, Matrix.trace_sub, Complex.sub_re, mul_sub, mul_neg,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    linarith
