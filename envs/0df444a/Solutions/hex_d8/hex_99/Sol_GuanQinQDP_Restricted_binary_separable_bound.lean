-- Prove2me | solution 1 for GuanQinQDP.Restricted.binary_separable_bound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:26:13.814956+00:00
-- url     : https://prove2.me/submissions/c94c5fb1-bdbf-43ae-96bc-046806a63436

import Definitions.hex_27.hex_66.Def_GuanQinQDP_Restricted_Model
import Definitions.hex_e3.hex_b0.Def_QAlgorithms_Defs_BipartiteSeparability

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement

namespace GuanQinQDP.Dev.BinSep

open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder

theorem spec {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
  refine ⟨(hH.eigenvectorUnitary : Matrix n n ℂ), ?_, ?_, ?_⟩
  · exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  · exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [Matrix.star_eq_conjTranspose] at this
    exact this

theorem factor {n : Type} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ) (h : σ.PosSemidef) :
    ∃ B : Matrix n n ℂ, σ = Bᴴ * B := by
  obtain ⟨U, hU1, hU2, hs⟩ := spec σ h.isHermitian
  set D : Matrix n n ℂ := Matrix.diagonal (fun i => ((Real.sqrt (h.isHermitian.eigenvalues i) : ℝ) : ℂ)) with hDdef
  have hD : Dᴴ * D = Matrix.diagonal (fun i => ((h.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
    rw [hDdef, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i : 1
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (h.eigenvalues_nonneg i)]
  refine ⟨D * Uᴴ, ?_⟩
  calc σ = U * (Dᴴ * D) * Uᴴ := by rw [hD, ← hs]
    _ = (D * Uᴴ)ᴴ * (D * Uᴴ) := by simp [Matrix.mul_assoc]

theorem trace_mul_re_nonneg {n : Type} [Fintype n] [DecidableEq n] (M Y : Matrix n n ℂ)
    (hM : M.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (M * Y).trace.re := by
  obtain ⟨C, hC⟩ := factor Y hY
  have h1 : (M * Y).trace = (C * M * Cᴴ).trace := by
    rw [hC, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [h1]
  exact (Complex.nonneg_iff.mp (hM.mul_mul_conjTranspose_same C).trace_nonneg).1

theorem effect_of_density {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : IsDensityMatrix A) : IsEffect A := by
  refine ⟨hA.1, ?_⟩
  obtain ⟨U, hU1, hU2, hs⟩ := spec A hA.1.isHermitian
  have htr := hA.1.isHermitian.trace_eq_sum_eigenvalues
  have hsum : ∑ i, hA.1.isHermitian.eigenvalues i = 1 := by
    have h2 := hA.2
    rw [htr] at h2
    apply Complex.ofReal_injective
    simpa using h2
  have hle : ∀ i, hA.1.isHermitian.eigenvalues i ≤ 1 := by
    intro i
    rw [← hsum]
    exact Finset.single_le_sum (f := fun i => hA.1.isHermitian.eigenvalues i)
      (fun j _ => hA.1.eigenvalues_nonneg j) (Finset.mem_univ i)
  have : 1 - A = U * Matrix.diagonal (fun i => (1 - ((hA.1.isHermitian.eigenvalues i : ℝ) : ℂ))) * Uᴴ := by
    have hD : (Matrix.diagonal (fun i => (1 - ((hA.1.isHermitian.eigenvalues i : ℝ) : ℂ))) :
        Matrix n n ℂ) = 1 - Matrix.diagonal (fun i => ((hA.1.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, h]
    rw [hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU2, ← hs]
  rw [this]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same (Matrix.PosSemidef.diagonal ?_) U
  intro i
  have := hle i
  show (0 : ℂ) ≤ 1 - ((hA.1.isHermitian.eigenvalues i : ℝ) : ℂ)
  rw [Complex.nonneg_iff]
  simp
  exact this


section pb

variable {a R : Type} [Fintype a] [DecidableEq a] [Fintype R] [DecidableEq R]

def blk (X : Matrix (a × R) (a × R) ℂ) (r r' : R) : Matrix a a ℂ :=
  Matrix.of fun i i' => X (i, r) (i', r')

def pb (B : Matrix R R ℂ) (X : Matrix (a × R) (a × R) ℂ) : Matrix a a ℂ :=
  ∑ r, ∑ r', B r r' • blk X r' r

theorem pb_apply (B : Matrix R R ℂ) (X : Matrix (a × R) (a × R) ℂ) (i i' : a) :
    pb B X i i' = ∑ r, ∑ r', B r r' * X (i, r') (i', r) := by
  simp [pb, blk, Matrix.sum_apply]

theorem pb_sub_smul (B : Matrix R R ℂ) (ρ σ : Matrix (a × R) (a × R) ℂ) (c : ℂ) :
    pb B (ρ - c • σ) = pb B ρ - c • pb B σ := by
  ext i i'
  simp only [pb_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
  ring

theorem pb_trace (B : Matrix R R ℂ) (X : Matrix (a × R) (a × R) ℂ) :
    (pb B X).trace = (B * traceLeft X).trace := by
  simp only [Matrix.trace, Matrix.diag, pb_apply, Matrix.mul_apply, traceLeft, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]

theorem pb_psd (B : Matrix R R ℂ) (hB : B.PosSemidef) (X : Matrix (a × R) (a × R) ℂ)
    (hX : X.PosSemidef) : (pb B X).PosSemidef := by
  obtain ⟨C, hC⟩ := factor B hB
  let W : R → Matrix (a × R) a ℂ := fun m => Matrix.of fun p i' =>
    if p.1 = i' then (starRingEnd ℂ) (C m p.2) else 0
  have key : pb B X = ∑ m, (W m)ᴴ * X * W m := by
    ext i i'
    rw [pb_apply, Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply, Fintype.sum_prod_type]
    simp [hC, Matrix.mul_apply, Finset.sum_mul]
    simp only [apply_ite (starRingEnd ℂ), map_zero, Complex.conj_conj, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [key]
  exact Matrix.posSemidef_sum _ fun m _ => hX.conjTranspose_mul_mul_same _


theorem trace_kron_applyFirst {I : Type} [Fintype I] (E : Matrix a a ℂ →ₗ[ℂ] Matrix I I ℂ)
    (A : Matrix I I ℂ) (B : Matrix R R ℂ) (X : Matrix (a × R) (a × R) ℂ) :
    (Matrix.kronecker A B * applyFirst E X).trace = (A * E (pb B X)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, pb, map_sum,
    map_smul, Matrix.sum_apply, Matrix.smul_apply, applyFirst, Matrix.kronecker_apply, blk,
    Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q1 _ => Finset.sum_congr rfl fun p2 _ =>
    Finset.sum_congr rfl fun q2 _ => ?_
  show A p1 q1 * B p2 q2 * _ = _
  ring

end pb


section prof

variable {a : Type} [Fintype a] [DecidableEq a]

theorem E_psd {b : Type} [Fintype b] (E : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hCP : IsCompletelyPositive E) (X : Matrix a a ℂ) (hX : X.PosSemidef) : (E X).PosSemidef := by
  have h := hCP 1 (X.submatrix Prod.snd Prod.snd) (hX.submatrix _)
  have h2 := h.submatrix (fun i => ((0 : Fin 1), i))
  convert h2 using 1
  ext i j
  rfl

theorem eff_prob_nonneg {n : Type} [Fintype n] [DecidableEq n] (M Y : Matrix n n ℂ)
    (hM : IsEffect M) (hY : Y.PosSemidef) : 0 ≤ effectProb M Y :=
  trace_mul_re_nonneg M Y hM.1 hY

theorem eff_prob_le_one {n : Type} [Fintype n] [DecidableEq n] (M Y : Matrix n n ℂ)
    (hM : IsEffect M) (hY : IsDensityMatrix Y) : effectProb M Y ≤ 1 := by
  have := trace_mul_re_nonneg (1 - M) Y hM.2 hY.1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hY.2] at this
  simp only [effectProb]
  simp at this
  linarith

theorem bdd {b : Type} [Fintype b] [DecidableEq b] (E : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hE : IsQuantumChannel E) (γ : ℝ) (hγ : 1 ≤ γ) :
    BddAbove {x | ∃ ρ σ : Matrix a a ℂ, ∃ M : Matrix b b ℂ,
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ IsEffect M ∧ x = deficit E M ρ σ γ} := by
  refine ⟨1, ?_⟩
  rintro x ⟨ρ, σ, M, hρ, hσ, hM, rfl⟩
  have hρ' : IsDensityMatrix (E ρ) := ⟨E_psd E hE.1 ρ hρ.1, by rw [hE.2, hρ.2]⟩
  have hσ' : IsDensityMatrix (E σ) := ⟨E_psd E hE.1 σ hσ.1, by rw [hE.2, hσ.2]⟩
  have h1 := eff_prob_le_one M _ hM hρ'
  have h2 := eff_prob_nonneg M _ hM hσ'.1
  simp only [deficit]
  nlinarith

theorem le_delta {b : Type} [Fintype b] [DecidableEq b] (E : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hE : IsQuantumChannel E) (γ : ℝ) (hγ : 1 ≤ γ) (ρ σ : Matrix a a ℂ) (M : Matrix b b ℂ)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hM : IsEffect M) :
    deficit E M ρ σ γ ≤ standaloneProfile E γ :=
  le_csSup (bdd E hE γ hγ) ⟨ρ, σ, M, hρ, hσ, hM, rfl⟩

theorem delta_nonneg {b : Type} [Fintype b] [DecidableEq b] (E : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hE : IsQuantumChannel E) (γ : ℝ) (hγ : 1 ≤ γ) (ρ : Matrix a a ℂ) (hρ : IsDensityMatrix ρ) :
    0 ≤ standaloneProfile E γ := by
  have h0 : IsEffect (0 : Matrix b b ℂ) := ⟨Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩
  have := le_delta E hE γ hγ ρ ρ 0 hρ hρ h0
  simpa [deficit, effectProb] using this


theorem scaled {b : Type} [Fintype b] [DecidableEq b] (E : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hE : IsQuantumChannel E) (γ : ℝ) (hγ : 1 ≤ γ) (X1 X2 : Matrix a a ℂ)
    (h1 : X1.PosSemidef) (h2 : X2.PosSemidef) (htr : X1.trace = X2.trace)
    (N : Matrix b b ℂ) (hN : IsEffect N) :
    (N * E (X1 - (γ : ℂ) • X2)).trace.re ≤ standaloneProfile E γ * X1.trace.re := by
  by_cases h0 : X1.trace = 0
  · have e1 : X1 = 0 := (h1.trace_eq_zero_iff).mp h0
    have e2 : X2 = 0 := (h2.trace_eq_zero_iff).mp (htr ▸ h0)
    subst e1; subst e2
    simp
  · obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp h1.trace_nonneg
    set t := X1.trace.re with ht
    have htc : X1.trace = (t : ℂ) := Complex.ext (by simp [ht]) (by simp [← him])
    have tpos : 0 < t := by
      rcases hre.lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [htc, ← h]; simp) h0
    have hc : (0 : ℂ) ≤ ((t⁻¹ : ℝ) : ℂ) := by
      rw [Complex.nonneg_iff]; simp [tpos.le]
    have hρ : IsDensityMatrix (((t⁻¹ : ℝ) : ℂ) • X1) :=
      ⟨h1.smul hc, by rw [Matrix.trace_smul, htc, smul_eq_mul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ tpos.ne']; simp⟩
    have hσ : IsDensityMatrix (((t⁻¹ : ℝ) : ℂ) • X2) :=
      ⟨h2.smul hc, by rw [Matrix.trace_smul, ← htr, htc, smul_eq_mul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ tpos.ne']; simp⟩
    have key := le_delta E hE γ hγ _ _ N hρ hσ hN
    have eq : deficit E N (((t⁻¹ : ℝ) : ℂ) • X1) (((t⁻¹ : ℝ) : ℂ) • X2) γ =
        t⁻¹ * (N * E (X1 - (γ : ℂ) • X2)).trace.re := by
      simp only [deficit, effectProb, map_sub, map_smul, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, smul_eq_mul]
      simp only [Complex.re_ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    rw [eq] at key
    have := mul_le_mul_of_nonneg_left key tpos.le
    rw [← mul_assoc, mul_inv_cancel₀ tpos.ne', one_mul] at this
    linarith


theorem applyFirst_trace {R b : Type} [Fintype R] [Fintype b] (E : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hE : ∀ X, (E X).trace = X.trace) (X : Matrix (a × R) (a × R) ℂ) :
    (applyFirst E X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, applyFirst, Matrix.of_apply, Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have := hE (Matrix.of fun i i' => X (i, r) (i', r))
  simpa [Matrix.trace] using this

theorem trace_traceLeft {R : Type} [Fintype R] (X : Matrix (a × R) (a × R) ℂ) :
    (traceLeft X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, traceLeft, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem term_bounds {R : Type} [Fintype R] [DecidableEq R]
    (E : Matrix a a ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ)
    (hE : IsQuantumChannel E) (γ : ℝ) (hγ : 1 ≤ γ) (ρ σ : Matrix (a × R) (a × R) ℂ)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hmarg : traceLeft ρ = traceLeft σ)
    (A : Matrix Qubit Qubit ℂ) (hA : IsDensityMatrix A) (B : Matrix R R ℂ) (hB : IsDensityMatrix B) :
    (A * E (pb B (ρ - (γ : ℂ) • σ))).trace.re ≤
        standaloneProfile E γ * (B * traceLeft ρ).trace.re ∧
      -(γ - 1 + standaloneProfile E γ) * (B * traceLeft ρ).trace.re ≤
        (A * E (pb B (ρ - (γ : ℂ) • σ))).trace.re := by
  have hp1 := pb_psd B hB.1 ρ hρ.1
  have hp2 := pb_psd B hB.1 σ hσ.1
  have htr1 : (pb B ρ).trace = (B * traceLeft ρ).trace := pb_trace B ρ
  have htr : (pb B ρ).trace = (pb B σ).trace := by rw [pb_trace, pb_trace, hmarg]
  rw [pb_sub_smul]
  have hAe := effect_of_density A hA
  have hAe' : IsEffect (1 - A) := ⟨hAe.2, by simpa using hA.1⟩
  have u := scaled E hE γ hγ _ _ hp1 hp2 htr A hAe
  have l := scaled E hE γ hγ _ _ hp1 hp2 htr (1 - A) hAe'
  rw [htr1] at u l
  refine ⟨u, ?_⟩
  have e1 : ((1 - A) * E (pb B ρ - (γ : ℂ) • pb B σ)).trace =
      (E (pb B ρ - (γ : ℂ) • pb B σ)).trace - (A * E (pb B ρ - (γ : ℂ) • pb B σ)).trace := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  have e2 : (E (pb B ρ - (γ : ℂ) • pb B σ)).trace = (1 - (γ : ℂ)) * (B * traceLeft ρ).trace := by
    rw [hE.2, Matrix.trace_sub, Matrix.trace_smul, ← htr, htr1, smul_eq_mul]; ring
  rw [e1, e2, Complex.sub_re] at l
  have e3 : ((1 - (γ : ℂ)) * (B * traceLeft ρ).trace).re = (1 - γ) * (B * traceLeft ρ).trace.re := by
    simp [Complex.mul_re]
  rw [e3] at l
  linarith

theorem sep_bounds {R : Type} [Fintype R] [DecidableEq R]
    (E : Matrix a a ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ)
    (hE : IsQuantumChannel E) (γ : ℝ) (hγ : 1 ≤ γ) (ρ σ : Matrix (a × R) (a × R) ℂ)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hmarg : traceLeft ρ = traceLeft σ)
    (q : ℕ) (w : Fin q → ℝ) (A : Fin q → Matrix Qubit Qubit ℂ) (B : Fin q → Matrix R R ℂ)
    (hw : ∀ j, 0 ≤ w j) (hAB : ∀ j, IsDensityMatrix (A j) ∧ IsDensityMatrix (B j)) :
    ((∑ j, (w j : ℂ) • Matrix.kronecker (A j) (B j)) *
        applyFirst E (ρ - (γ : ℂ) • σ)).trace.re ≤
        standaloneProfile E γ * ∑ j, w j * (B j * traceLeft ρ).trace.re ∧
      -(γ - 1 + standaloneProfile E γ) * ∑ j, w j * (B j * traceLeft ρ).trace.re ≤
        ((∑ j, (w j : ℂ) • Matrix.kronecker (A j) (B j)) *
          applyFirst E (ρ - (γ : ℂ) • σ)).trace.re ∧
      ((∑ j, (w j : ℂ) • Matrix.kronecker (A j) (B j)) *
          Matrix.kronecker (1 : Matrix Qubit Qubit ℂ) (traceLeft ρ)).trace.re =
        ∑ j, w j * (B j * traceLeft ρ).trace.re := by
  have e : ((∑ j, (w j : ℂ) • Matrix.kronecker (A j) (B j)) *
        applyFirst E (ρ - (γ : ℂ) • σ)).trace.re =
      ∑ j, w j * (A j * E (pb (B j) (ρ - (γ : ℂ) • σ))).trace.re := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, trace_kron_applyFirst]
    simp
  have e3 : ((∑ j, (w j : ℂ) • Matrix.kronecker (A j) (B j)) *
          Matrix.kronecker (1 : Matrix Qubit Qubit ℂ) (traceLeft ρ)).trace.re =
        ∑ j, w j * (B j * traceLeft ρ).trace.re := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (A j).kronecker (B j) * Matrix.kronecker (1 : Matrix Qubit Qubit ℂ) (traceLeft ρ) =
        Matrix.kronecker (A j) (B j * traceLeft ρ) := by
      have := Matrix.mul_kronecker_mul (A j) (1 : Matrix Qubit Qubit ℂ) (B j) (traceLeft ρ)
      rw [Matrix.mul_one] at this
      exact this.symm
    have h2 : ((A j).kronecker (B j * traceLeft ρ)).trace =
        (A j).trace * (B j * traceLeft ρ).trace := Matrix.trace_kronecker _ _
    rw [Matrix.smul_mul, Matrix.trace_smul, h1, h2, (hAB j).1.2]
    simp
  refine ⟨?_, ?_, e3⟩
  · rw [e, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (term_bounds E hE γ hγ ρ σ hρ hσ hmarg _ (hAB j).1 _ (hAB j).2).1 (hw j)
  · rw [e, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (term_bounds E hE γ hγ ρ σ hρ hσ hmarg _ (hAB j).1 _ (hAB j).2).2 (hw j)

end prof

end GuanQinQDP.Dev.BinSep

namespace GuanQinQDP.Restricted

open GuanQinQDP.Dev.BinSep
open scoped Matrix ComplexOrder

theorem chk_binary_separable_bound {a R : Type} [Fintype a] [DecidableEq a] [Fintype R]
    [DecidableEq R] (E : Matrix a a ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ) (hE : IsQuantumChannel E)
    (γ : ℝ) (hγ : 1 ≤ γ) (K : Matrix (Qubit × R) (Qubit × R) ℂ) (hK : IsEffect K)
    (hKsep : IsSeparablePositive K) (hKcompl : IsSeparablePositive (1 - K))
    (ρ σ : Matrix (a × R) (a × R) ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hmarg : traceLeft ρ = traceLeft σ) :
    (K * applyFirst E (ρ - (γ : ℂ) • σ)).trace.re ≤ standaloneProfile E γ := by
  obtain ⟨q, w, A, B, hw, hAB, hKe⟩ := hKsep
  obtain ⟨q', w', A', B', hw', hAB', hKe'⟩ := hKcompl
  have hne : Nonempty a := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hρ.2
    simp [Matrix.trace] at this
  obtain ⟨x⟩ := hne
  have hδ := delta_nonneg E hE γ hγ (Matrix.diagonal (Pi.single x 1))
    ⟨Matrix.PosSemidef.diagonal (fun i => by
      by_cases h : i = x <;> simp [h]), by simp [Matrix.trace_diagonal]⟩
  set δ := standaloneProfile E γ with hδdef
  have b1 := sep_bounds E hE γ hγ ρ σ hρ hσ hmarg q w A B hw hAB
  have b2 := sep_bounds E hE γ hγ ρ σ hρ hσ hmarg q' w' A' B' hw' hAB'
  rw [← hKe] at b1
  rw [← hKe'] at b2
  set μ := ∑ j, w j * (B j * traceLeft ρ).trace.re with hμ
  set μ' := ∑ j, w' j * (B' j * traceLeft ρ).trace.re with hμ'
  have hsum : μ + μ' = 2 := by
    rw [← b1.2.2, ← b2.2.2, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, add_sub_cancel,
      Matrix.one_mul]
    have h2 : (Matrix.kronecker (1 : Matrix Qubit Qubit ℂ) (traceLeft ρ)).trace =
        (1 : Matrix Qubit Qubit ℂ).trace * (traceLeft ρ).trace := Matrix.trace_kronecker _ _
    rw [h2, trace_traceLeft, hρ.2]
    simp
  have htr : ((K * applyFirst E (ρ - (γ : ℂ) • σ)).trace +
      ((1 - K) * applyFirst E (ρ - (γ : ℂ) • σ)).trace) = 1 - (γ : ℂ) := by
    rw [← Matrix.trace_add, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul,
      applyFirst_trace E hE.2, Matrix.trace_sub, Matrix.trace_smul, hρ.2, hσ.2]
    simp
  have h1 := b1.1
  have h2 := b2.2.1
  rw [← hδdef] at h1 h2
  have htr' : (K * applyFirst E (ρ - (γ : ℂ) • σ)).trace.re +
      ((1 - K) * applyFirst E (ρ - (γ : ℂ) • σ)).trace.re = 1 - γ := by
    rw [← Complex.add_re, htr]; simp
  set u := (K * applyFirst E (ρ - (γ : ℂ) • σ)).trace.re
  set v := ((1 - K) * applyFirst E (ρ - (γ : ℂ) • σ)).trace.re
  rcases le_total μ 1 with hm | hm
  · nlinarith
  · nlinarith [mul_nonneg (show 0 ≤ γ - 1 + δ by linarith) (show 0 ≤ μ - 1 by linarith)]

end GuanQinQDP.Restricted
end

theorem solution : type_of% @GuanQinQDP.Restricted.chk_binary_separable_bound := @GuanQinQDP.Restricted.chk_binary_separable_bound
