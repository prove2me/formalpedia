-- Prove2me | solution 1 for IncoherentPurity.Adaptive.povm_simulation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:02:45.153998+00:00
-- url     : https://prove2.me/submissions/57c27c1c-9f4f-4d2f-9268-c413f3525e85

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Theorems.hex_21.hex_e6.Thm_IncoherentPurity_Adaptive_analytic_factory
import Theorems.hex_00.hex_02.Thm_IncoherentPurity_Adaptive_rejection_simulation

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

/-! ### Part 1: the Gaussian Bernoulli factory (from Theorem A.1 and analyticity of Φ⁻¹) -/

theorem aux_ps_Phi_eq (x : ℝ) :
    cdf (gaussianReal 0 1) x = ∫ t in Set.Iic x, gaussianPDFReal 0 1 t := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
      (fun t _ => gaussianPDFReal_nonneg _ _ _))]

theorem aux_ps_pdf_cont : Continuous (gaussianPDFReal 0 1) := by
  rw [gaussianPDFReal_def]; fun_prop

theorem aux_ps_Phi_deriv (x : ℝ) :
    HasDerivAt (fun x => cdf (gaussianReal 0 1) x) (gaussianPDFReal 0 1 x) x := by
  have hint : ∀ y : ℝ, IntegrableOn (gaussianPDFReal 0 1) (Set.Iic y) :=
    fun y => (integrable_gaussianPDFReal 0 1).integrableOn
  have heq : (fun x => cdf (gaussianReal 0 1) x) =
      fun y => (∫ t in Set.Iic 0, gaussianPDFReal 0 1 t) + ∫ t in (0:ℝ)..y, gaussianPDFReal 0 1 t := by
    funext y
    rw [aux_ps_Phi_eq, ← intervalIntegral.integral_Iic_sub_Iic (hint 0) (hint y)]
    ring
  rw [heq]
  exact ((aux_ps_pdf_cont.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add _

theorem aux_ps_Phi_analytic (x : ℝ) : AnalyticAt ℝ (fun x => cdf (gaussianReal 0 1) x) x := by
  set g : ℂ → ℂ := fun z => ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) * Complex.exp (-z^2/2) with hg
  have hgd : Differentiable ℂ g := by rw [hg]; fun_prop
  obtain ⟨G, hG⟩ := hgd.isExactOn_univ
  have hGd : Differentiable ℂ G := fun z => (hG z (Set.mem_univ z)).differentiableAt
  have hre : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (G y).re) (gaussianPDFReal 0 1 y) y := by
    intro y
    have := (hG y (Set.mem_univ _)).real_of_complex
    convert this using 1
    simp only [hg, gaussianPDFReal_def]
    rw [show (-(y:ℂ)^2/2) = ((-y^2/2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    simp
  have hconst : ∀ y : ℝ, cdf (gaussianReal 0 1) y - (G y).re =
      cdf (gaussianReal 0 1) 0 - (G 0).re := by
    intro y
    have hd : ∀ z : ℝ, HasDerivAt (fun y : ℝ => cdf (gaussianReal 0 1) y - (G y).re) 0 z := by
      intro z
      have := (aux_ps_Phi_deriv z).sub (hre z)
      rw [sub_self] at this
      exact this
    have := is_const_of_deriv_eq_zero (f := fun y : ℝ => cdf (gaussianReal 0 1) y - (G y).re)
      (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) y 0
    simpa using this
  have hfun : (fun x => cdf (gaussianReal 0 1) x) =
      fun y : ℝ => (G y).re + (cdf (gaussianReal 0 1) 0 - (G 0).re) := by
    funext y; have := hconst y; linarith
  rw [hfun]
  refine AnalyticAt.add ?_ analyticAt_const
  have h1 : AnalyticAt ℝ G (x : ℂ) := (hGd.analyticAt (x : ℂ)).restrictScalars
  have h2 : AnalyticAt ℝ (fun y : ℝ => (y : ℂ)) x := Complex.ofRealCLM.analyticAt x
  have h3 := Complex.reCLM.analyticAt (G x)
  exact h3.comp (f := fun y : ℝ => G y) (x := x) (h1.comp h2)

theorem aux_ps_Phi_strictMono : StrictMono (fun x => cdf (gaussianReal 0 1) x) := by
  refine strictMono_of_deriv_pos fun x => ?_
  rw [(aux_ps_Phi_deriv x).deriv]
  exact gaussianPDFReal_pos _ _ _ one_ne_zero

theorem aux_ps_gauss_factory : ∃ (F : CoinFactory) (Cf : ℝ), 0 < Cf ∧
    ∀ m ∈ Set.Icc (-(1/2 : ℝ)) (1/2), factoryTerminates F (cdf (gaussianReal 0 1) m) ∧
      factoryTrue F (cdf (gaussianReal 0 1) m) = ENNReal.ofReal ((1 + m) / 2) ∧
      factoryCost F (cdf (gaussianReal 0 1) m) ≤ ENNReal.ofReal Cf := by
  set Φ : ℝ → ℝ := fun x => cdf (gaussianReal 0 1) x with hΦ
  have hmono : StrictMono Φ := aux_ps_Phi_strictMono
  set Ψ : ℝ → ℝ := Function.invFun Φ with hΨ
  have hΨΦ : ∀ m, Ψ (Φ m) = m := fun m => Function.leftInverse_invFun hmono.injective m
  have hcont : Continuous Φ := continuous_iff_continuousAt.2 fun x => (aux_ps_Phi_deriv x).continuousAt
  have hsurj : ∀ p ∈ Set.Icc (Φ (-(1/2))) (Φ (1/2)), ∃ m ∈ Set.Icc (-(1/2 : ℝ)) (1/2), Φ m = p := by
    intro p hp
    exact intermediate_value_Icc (by norm_num) hcont.continuousOn hp
  have ha : 0 < Φ (-(1/2)) := lt_of_le_of_lt (cdf_nonneg _ (-1)) (hmono (by norm_num))
  have hb : Φ (1/2) < 1 := lt_of_lt_of_le (hmono (by norm_num : (1/2:ℝ) < 1)) (cdf_le_one _ 1)
  have hab : Φ (-(1/2)) ≤ Φ (1/2) := hmono.monotone (by norm_num)
  have hfa : ∀ p ∈ Set.Icc (Φ (-(1/2))) (Φ (1/2)), AnalyticAt ℝ (fun p => (1 + Ψ p) / 2) p := by
    intro p hp
    obtain ⟨m, -, rfl⟩ := hsurj p hp
    have hd : deriv Φ m ≠ 0 := by
      rw [(aux_ps_Phi_deriv m).deriv]; exact (gaussianPDFReal_pos _ _ _ one_ne_zero).ne'
    have hcomp : AnalyticAt ℝ (Ψ ∘ Φ) m := by
      have : Ψ ∘ Φ = id := funext hΨΦ
      rw [this]; exact analyticAt_id
    have := (analyticAt_comp_iff_of_deriv_ne_zero (aux_ps_Phi_analytic m) hd).1 hcomp
    exact (analyticAt_const.add this).div_const
  have hfr : ∀ p ∈ Set.Icc (Φ (-(1/2))) (Φ (1/2)), 0 < (1 + Ψ p) / 2 ∧ (1 + Ψ p) / 2 < 1 := by
    intro p hp
    obtain ⟨m, hm, rfl⟩ := hsurj p hp
    rw [hΨΦ]
    constructor <;> linarith [hm.1, hm.2]
  obtain ⟨F, Cf, hCf, hF⟩ := analytic_factory (Φ (-(1/2))) (Φ (1/2)) ha hab hb
    (fun p => (1 + Ψ p) / 2) hfa hfr
  refine ⟨F, Cf, hCf, fun m hm => ?_⟩
  have hp : Φ m ∈ Set.Icc (Φ (-(1/2))) (Φ (1/2)) := ⟨hmono.monotone hm.1, hmono.monotone hm.2⟩
  obtain ⟨h1, h2, h3⟩ := hF (Φ m) hp
  refine ⟨h1, ?_, h3⟩
  rw [h2, hΨΦ]

/-! ### Part 2: linear algebra, transcript domination, and the joint Radon–Nikodym tilt -/

theorem aux_ps_pert_mul_trace {d : ℕ} (E : Encoding d) (θ : Vec (gaussDim d)) (X : Op d) :
    ((perturbation E θ * X).trace).re = ∑ i, θ i * ((E.basis i * X).trace).re := by
  simp only [perturbation, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Matrix.smul_mul,
    Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

theorem aux_ps_pert_trace {d : ℕ} (E : Encoding d) (θ : Vec (gaussDim d)) :
    (perturbation E θ).trace = 0 := by
  simp [perturbation, Matrix.trace_sum, Matrix.trace_smul, E.traceless]

theorem aux_ps_herm_smul {d : ℕ} (r : ℝ) (A : Op d) (h : A.IsHermitian) :
    (r • A).IsHermitian := h.smul (IsSelfAdjoint.all r)

theorem aux_ps_herm_sum {d : ℕ} {ι : Type*} (s : Finset ι) (A : ι → Op d)
    (h : ∀ i, (A i).IsHermitian) : (∑ i ∈ s, A i).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => h i

theorem aux_ps_pert_herm {d : ℕ} (E : Encoding d) (θ : Vec (gaussDim d)) :
    (perturbation E θ).IsHermitian := by
  unfold perturbation
  exact aux_ps_herm_sum _ _ fun i => aux_ps_herm_smul (θ i) _ (E.hermitian i)

theorem aux_ps_basis_pert {d : ℕ} (E : Encoding d) (θ : Vec (gaussDim d)) (j : Fin (gaussDim d)) :
    ((E.basis j * perturbation E θ).trace).re = θ j := by
  rw [Matrix.trace_mul_comm, aux_ps_pert_mul_trace]
  simp_rw [E.orthonormal]
  simp

theorem aux_ps_pert_pert {d : ℕ} (E : Encoding d) (θ ψ : Vec (gaussDim d)) :
    ((perturbation E θ * perturbation E ψ).trace).re = dot θ ψ := by
  rw [aux_ps_pert_mul_trace]
  unfold dot
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aux_ps_basis_pert]

theorem aux_ps_enc_mul_trace {d : ℕ} (E : Encoding d) (θ : Vec (gaussDim d)) (X : Op d) :
    ((encoded E θ * X).trace).re = (X.trace).re / d + ∑ i, θ i * ((E.basis i * X).trace).re := by
  rw [encoded, Matrix.add_mul, Matrix.trace_add, Complex.add_re, aux_ps_pert_mul_trace,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  ring

theorem aux_ps_enc_trace {d : ℕ} (hd : 0 < d) (E : Encoding d) (θ : Vec (gaussDim d)) :
    (encoded E θ).trace = 1 := by
  have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [encoded, Matrix.trace_add, aux_ps_pert_trace, Matrix.trace_smul, Matrix.trace_one]
  simp [Fintype.card_fin]
  field_simp

theorem aux_ps_enc_herm {d : ℕ} (E : Encoding d) (θ : Vec (gaussDim d)) :
    (encoded E θ).IsHermitian := by
  unfold encoded
  exact (aux_ps_herm_smul _ _ Matrix.isHermitian_one).add (aux_ps_pert_herm E θ)

theorem aux_ps_enc_enc {d : ℕ} (hd : 0 < d) (E : Encoding d) (θ ψ : Vec (gaussDim d)) :
    ((encoded E θ * encoded E ψ).trace).re = 1 / d + dot θ ψ := by
  rw [aux_ps_enc_mul_trace, aux_ps_enc_trace hd]
  have : ∀ i, ((E.basis i * encoded E ψ).trace).re = ψ i := by
    intro i
    rw [encoded, Matrix.mul_add, Matrix.trace_add, Complex.add_re, aux_ps_basis_pert,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, E.traceless]
    simp
  simp_rw [this]
  simp [dot]
theorem aux_ps_trace_herm {d : ℕ} (X Y : Op d) (hX : X.IsHermitian) :
    (X * Y).trace = ∑ k, (hX.eigenvalues k : ℂ) *
      (star (hX.eigenvectorUnitary : Op d) * Y * (hX.eigenvectorUnitary : Op d)) k k := by
  set V : Op d := (hX.eigenvectorUnitary : Op d)
  have hsp := hX.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hsp
  conv_lhs => rw [hsp]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Function.comp_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]; rfl

theorem aux_ps_diag_psd {d : ℕ} (V Y : Op d) (hY : Y.PosSemidef) (k : Fin d) :
    0 ≤ ((star V * Y * V) k k).re ∧ ((star V * Y * V) k k).im = 0 := by
  have h : (star V * Y * V).PosSemidef := by
    have := hY.conjTranspose_mul_mul_same V
    simpa [Matrix.star_eq_conjTranspose] using this
  have := Complex.nonneg_iff.mp (h.diag_nonneg (i := k))
  exact ⟨this.1, this.2.symm⟩

theorem aux_ps_sum_diag {d : ℕ} (V Y : Op d) (hV : V * star V = 1) :
    ∑ k, (star V * Y * V) k k = Y.trace := by
  change (star V * Y * V).trace = _
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

theorem aux_ps_trace_bound {d : ℕ} (X Y : Op d) (hX : X.IsHermitian) (hY : Y.PosSemidef)
    (b : ℝ) (hb : ∀ k, |hX.eigenvalues k| ≤ b) :
    |((X * Y).trace).re| ≤ b * (Y.trace).re := by
  set V : Op d := (hX.eigenvectorUnitary : Op d)
  have hV : V * star V = 1 := Unitary.mul_star_self_of_mem hX.eigenvectorUnitary.2
  rw [aux_ps_trace_herm X Y hX, ← aux_ps_sum_diag V Y hV, Complex.re_sum, Complex.re_sum,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  obtain ⟨h1, h2⟩ := aux_ps_diag_psd V Y hY k
  rw [Complex.re_ofReal_mul, abs_mul, abs_of_nonneg h1]
  exact mul_le_mul_of_nonneg_right (hb k) h1

theorem aux_ps_trace_le {d : ℕ} (X Y : Op d) (hX : X.IsHermitian) (hY : Y.PosSemidef)
    (b : ℝ) (hb : ∀ k, hX.eigenvalues k ≤ b) :
    ((X * Y).trace).re ≤ b * (Y.trace).re := by
  set V : Op d := (hX.eigenvectorUnitary : Op d)
  have hV : V * star V = 1 := Unitary.mul_star_self_of_mem hX.eigenvectorUnitary.2
  rw [aux_ps_trace_herm X Y hX, ← aux_ps_sum_diag V Y hV, Complex.re_sum, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  obtain ⟨h1, h2⟩ := aux_ps_diag_psd V Y hY k
  rw [Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_right (hb k) h1

theorem aux_ps_eig_le_opNorm {d : ℕ} (X : Op d) (hX : X.IsHermitian) (k : Fin d) :
    |hX.eigenvalues k| ≤ opNorm X := by
  set e := hX.eigenvectorBasis k
  have he : ‖e‖ = 1 := hX.eigenvectorBasis.orthonormal.1 k
  have h1 : toEuclideanCLM (n := Fin d) (𝕜 := ℂ) X e = (hX.eigenvalues k : ℂ) • e := by
    have := hX.mulVec_eigenvectorBasis k
    apply (WithLp.ofLp_injective 2)
    rw [ofLp_toEuclideanCLM, this]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have h2 := (toEuclideanCLM (n := Fin d) (𝕜 := ℂ) X).le_opNorm e
  rw [h1, norm_smul, he, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at h2
  exact h2

theorem aux_ps_conj_diag {d : ℕ} (X : Op d) (hX : X.IsHermitian) :
    star (hX.eigenvectorUnitary : Op d) * X * (hX.eigenvectorUnitary : Op d) =
      diagonal (fun k => (hX.eigenvalues k : ℂ)) := by
  have := hX.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at this
  rw [this]; rfl

theorem aux_ps_trace_sq {d : ℕ} (X : Op d) (hX : X.IsHermitian) :
    ((X * X).trace).re = ∑ k, hX.eigenvalues k ^ 2 := by
  rw [aux_ps_trace_herm X X hX, aux_ps_conj_diag X hX, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [sq]

theorem aux_ps_basis_eig {d : ℕ} (E : Encoding d) (i : Fin (gaussDim d)) (k : Fin d) :
    |(E.hermitian i).eigenvalues k| ≤ 1 := by
  have h1 : ∑ k, (E.hermitian i).eigenvalues k ^ 2 = 1 := by
    rw [← aux_ps_trace_sq _ (E.hermitian i), E.orthonormal]; simp
  have h2 : (E.hermitian i).eigenvalues k ^ 2 ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (f := fun k => (E.hermitian i).eigenvalues k ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ k)
  have : (E.hermitian i).eigenvalues k ^ 2 ≤ 1 ^ 2 := by simpa using h2
  simpa using sq_le_sq.mp this

theorem aux_ps_state_eig {d : ℕ} (ρ : Op d) (hρ : ProjectiveMeasurementEquilibration.IsDensityMatrix ρ)
    (k : Fin d) : 0 ≤ hρ.1.isHermitian.eigenvalues k ∧ hρ.1.isHermitian.eigenvalues k ≤ 1 := by
  have h0 := hρ.1.eigenvalues_nonneg
  have hs : ∑ j, hρ.1.isHermitian.eigenvalues j = 1 := by
    have h1 := hρ.1.isHermitian.trace_eq_sum_eigenvalues
    have h2 : ρ.trace = 1 := hρ.2
    have := congrArg Complex.re (h1.symm.trans h2)
    simpa [Complex.re_sum] using this
  refine ⟨h0 k, ?_⟩
  rw [← hs]
  exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ k)

theorem aux_ps_psd_shift {d : ℕ} (X : Op d) (hX : X.IsHermitian) (a b : ℝ)
    (h : ∀ k, 0 ≤ a + b * hX.eigenvalues k) : (a • (1 : Op d) + b • X).PosSemidef := by
  set V : Op d := (hX.eigenvectorUnitary : Op d)
  have hV : V * star V = 1 := Unitary.mul_star_self_of_mem hX.eigenvectorUnitary.2
  have hsp := hX.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hsp
  have hD : (diagonal (fun k => ((a + b * hX.eigenvalues k : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro k; exact_mod_cast h k
  have := hD.mul_mul_conjTranspose_same V
  convert this using 1
  have hdiag : diagonal (fun k => ((a + b * hX.eigenvalues k : ℝ) : ℂ)) =
      a • (1 : Op d) + b • diagonal (RCLike.ofReal ∘ hX.eigenvalues) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal, hij]
  rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← Matrix.star_eq_conjTranspose, hV]
  conv_lhs => rw [hsp]

theorem aux_ps_pert_single {d : ℕ} (E : Encoding d) (i : Fin (gaussDim d)) (c : ℝ) :
    perturbation E (Pi.single i c) = c • E.basis i := by
  unfold perturbation
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem aux_ps_sigma0 {d : ℕ} (hd : 0 < d) (E : Encoding d) :
    ProjectiveMeasurementEquilibration.IsDensityMatrix (encoded E 0) := by
  refine ⟨?_, aux_ps_enc_trace hd E 0⟩
  have h := aux_ps_psd_shift (0 : Op d) Matrix.isHermitian_zero (1 / (d:ℝ)) 0
    (fun k => by simp)
  have hp : perturbation E 0 = 0 := by simp [perturbation]
  rw [encoded, hp]
  simpa using h

theorem aux_ps_sigmai {d : ℕ} (hd : 0 < d) (E : Encoding d) (i : Fin (gaussDim d)) :
    ProjectiveMeasurementEquilibration.IsDensityMatrix (encoded E (Pi.single i (1 / (d:ℝ)))) := by
  refine ⟨?_, aux_ps_enc_trace hd E _⟩
  rw [encoded, aux_ps_pert_single]
  refine aux_ps_psd_shift (E.basis i) (E.hermitian i) (1 / (d:ℝ)) (1 / (d:ℝ)) fun k => ?_
  have := aux_ps_basis_eig E i k
  have hd' : (0:ℝ) < 1 / d := by positivity
  rw [abs_le] at this
  nlinarith [this.1]

theorem aux_ps_tr_state_le {d : ℕ} (ρ M : Op d)
    (hρ : ProjectiveMeasurementEquilibration.IsDensityMatrix ρ) (hM : M.PosSemidef) :
    ((ρ * M).trace).re ≤ (M.trace).re := by
  have := aux_ps_trace_le ρ M hρ.1.isHermitian hM 1 (fun k => (aux_ps_state_eig ρ hρ k).2)
  simpa using this

theorem aux_ps_tr_sigma0 {d : ℕ} (E : Encoding d) (M : Op d) :
    ((encoded E 0 * M).trace).re = (M.trace).re / d := by
  rw [aux_ps_enc_mul_trace]; simp

theorem aux_ps_tr_sigmai {d : ℕ} (E : Encoding d) (i : Fin (gaussDim d)) (M : Op d) :
    ((encoded E (Pi.single i (1 / (d:ℝ))) * M).trace).re =
      (M.trace).re / d + (1 / d) * ((E.basis i * M).trace).re := by
  rw [aux_ps_enc_mul_trace, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem aux_ps_tr_sigmai_le {d : ℕ} (hd : 0 < d) (E : Encoding d) (i : Fin (gaussDim d)) (M : Op d)
    (hM : M.PosSemidef) :
    ((encoded E (Pi.single i (1 / (d:ℝ))) * M).trace).re ≤ 2 * (((encoded E 0 * M).trace).re) := by
  rw [aux_ps_tr_sigmai, aux_ps_tr_sigma0]
  have h := aux_ps_trace_bound (E.basis i) M (E.hermitian i) hM 1 (aux_ps_basis_eig E i)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [abs_le] at h
  have : (1 / (d:ℝ)) * ((E.basis i * M).trace).re ≤ (1 / d) * (M.trace).re :=
    mul_le_mul_of_nonneg_left (by linarith [h.2]) (by positivity)
  have e : (M.trace).re / d = (1 / d) * (M.trace).re := by ring
  linarith

theorem aux_ps_tr_linear {d : ℕ} (hd : 0 < d) (E : Encoding d) (θ : Vec (gaussDim d)) (M : Op d) :
    ((encoded E θ * M).trace).re = ((encoded E 0 * M).trace).re +
      ∑ i, θ i * ((d:ℝ) * (((encoded E (Pi.single i (1 / (d:ℝ))) * M).trace).re -
        ((encoded E 0 * M).trace).re)) := by
  rw [aux_ps_enc_mul_trace, aux_ps_tr_sigma0]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aux_ps_tr_sigmai]
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  ring

theorem aux_ps_transfer {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {R μ : Measure α} [IsFiniteMeasure R] [IsFiniteMeasure μ] (hμ : μ ≪ R)
    {κ₀ κ₁ : Kernel α β} [IsFiniteKernel κ₀] [IsFiniteKernel κ₁] {f : α × β → ℝ≥0∞}
    (hf : Measurable f) (h : R ⊗ₘ κ₁ = (R ⊗ₘ κ₀).withDensity f) :
    μ ⊗ₘ κ₁ = (μ ⊗ₘ κ₀).withDensity f := by
  ext T hT
  set F : α → ℝ≥0∞ := fun a => κ₁ a (Prod.mk a ⁻¹' T) with hF
  set G : α → ℝ≥0∞ := fun a => ∫⁻ b, T.indicator f (a, b) ∂κ₀ a with hG
  have hFm : Measurable F := Kernel.measurable_kernel_prodMk_left hT
  have hGm : Measurable G := (hf.indicator hT).lintegral_kernel_prod_right'
  have key : ∀ (ν : Measure α) [IsFiniteMeasure ν] (s : Set α), MeasurableSet s →
      (ν ⊗ₘ κ₁) (s ×ˢ Set.univ ∩ T) = ∫⁻ a in s, F a ∂ν ∧
      ((ν ⊗ₘ κ₀).withDensity f) (s ×ˢ Set.univ ∩ T) = ∫⁻ a in s, G a ∂ν := by
    intro ν _ s hs
    have hsT : MeasurableSet (s ×ˢ Set.univ ∩ T) := (hs.prod MeasurableSet.univ).inter hT
    constructor
    · rw [Measure.compProd_apply hsT, ← lintegral_indicator hs]
      congr 1; funext a
      by_cases ha : a ∈ s
      · simp [Set.indicator, ha, hF, Set.preimage]
      · simp [Set.indicator, ha, Set.preimage]
    · rw [withDensity_apply _ hsT, ← lintegral_indicator hsT,
        Measure.lintegral_compProd (hf.indicator hsT), ← lintegral_indicator hs]
      congr 1; funext a
      by_cases ha : a ∈ s
      · simp only [Set.indicator, ha, if_true, hG]
        refine lintegral_congr fun b => ?_
        have : ((a, b) ∈ s ×ˢ Set.univ ∩ T) ↔ (a, b) ∈ T := by
          simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true]; exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (this.1 h1) h2
        · exact absurd (this.2 h2) h1
        · rfl
      · simp [Set.indicator, ha]
  have hae : F =ᵐ[R] G := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hFm hGm fun s hs _ => ?_
    rw [← (key R s hs).1, ← (key R s hs).2, h]
  have h1 := (key μ Set.univ MeasurableSet.univ)
  simp only [Set.univ_prod_univ, Set.univ_inter, Measure.restrict_univ] at h1
  rw [h1.1, h1.2]
  exact lintegral_congr_ae (hμ.ae_le hae)

theorem aux_ps_trace_nonneg {d : ℕ} (X Y : Op d) (hX : X.IsHermitian) (hY : Y.PosSemidef)
    (hb : ∀ k, 0 ≤ hX.eigenvalues k) : 0 ≤ ((X * Y).trace).re := by
  set V : Op d := (hX.eigenvectorUnitary : Op d)
  rw [aux_ps_trace_herm X Y hX, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [Complex.re_ofReal_mul]
  exact mul_nonneg (hb k) (aux_ps_diag_psd V Y hY k).1

section Meas
variable {d : ℕ}

def aux_ps_K (P : Protocol d) (t : ℕ) (ρ : State d) :
    Kernel (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) P.Outcome :=
  (P.step t).comap (fun h => (ρ, h)) measurable_prodMk_left

instance aux_ps_K_markov (P : Protocol d) (t : ℕ) (ρ : State d) :
    IsMarkovKernel (aux_ps_K P t ρ) := by
  have := P.step_markov t; unfold aux_ps_K; infer_instance

theorem aux_ps_K_apply (P : Protocol d) (t : ℕ) (ρ : State d) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome)))
    (S : Set P.Outcome) (hS : MeasurableSet S) :
    aux_ps_K P t ρ h S = ENNReal.ofReal (((ρ.val * (P.measurement t h).effect S).trace).re) := by
  rw [aux_ps_K, Kernel.comap_apply, P.step_eq, (P.measurement t h).born_eq ρ S hS]

theorem aux_ps_K_real (P : Protocol d) (t : ℕ) (ρ : State d) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome)))
    (S : Set P.Outcome) (hS : MeasurableSet S) :
    (aux_ps_K P t ρ h S).toReal = ((ρ.val * (P.measurement t h).effect S).trace).re := by
  rw [aux_ps_K_apply P t ρ h S hS, ENNReal.toReal_ofReal]
  exact aux_ps_trace_nonneg _ _ ρ.2.1.isHermitian ((P.measurement t h).positive S hS)
    (fun k => (aux_ps_state_eig ρ.val ρ.2 k).1)

/-- generic: real value of a compProd on a set as an integral -/
theorem aux_ps_compProd_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    (T : Set (α × β)) (hT : MeasurableSet T) :
    (μ ⊗ₘ κ).real T = ∫ a, (κ a (Prod.mk a ⁻¹' T)).toReal ∂μ := by
  rw [measureReal_def, Measure.compProd_apply hT, integral_toReal
    (Kernel.measurable_kernel_prodMk_left hT).aemeasurable
    (Filter.Eventually.of_forall fun a => measure_lt_top _ _)]

-- transcript infrastructure (adapted from Sol_spike_lower)
def aux_ps_stepK (P : Protocol d) (n : ℕ) (ρ : State d) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :
    Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :=
  (P.step n (ρ,h)).map (fun y => (h.1, fun i => if i = n then Sum.inr y else h.2 i))

def aux_ps_updG (P : Protocol d) (n : ℕ) (p : (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) × P.Outcome) :
    P.Seed × (ℕ → (Unit ⊕ P.Outcome)) :=
  (p.1.1, fun i => if i = n then Sum.inr p.2 else p.1.2 i)

theorem aux_ps_measurable_updG (P : Protocol d) (n : ℕ) : Measurable (aux_ps_updG P n) := by
  unfold aux_ps_updG
  refine (measurable_fst.comp measurable_fst).prodMk ?_
  refine measurable_pi_lambda _ (fun i => ?_)
  by_cases hi : i = n
  · simp only [hi, if_true]; exact measurable_inr.comp measurable_snd
  · simp only [hi, if_false]; exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)

theorem aux_ps_measurable_stepK (P : Protocol d) (n : ℕ) (ρ : State d) :
    Measurable (aux_ps_stepK P n ρ) := by
  have := P.step_markov n
  refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
  have hG := aux_ps_measurable_updG P n
  have : (fun h => aux_ps_stepK P n ρ h s) =
      fun h => aux_ps_K P n ρ h (Prod.mk h ⁻¹' (aux_ps_updG P n ⁻¹' s)) := by
    funext h
    simp only [aux_ps_stepK, aux_ps_K, Kernel.comap_apply]
    exact Measure.map_apply (hG.comp measurable_prodMk_left) hs
  rw [this]
  exact Kernel.measurable_kernel_prodMk_left (hG hs)

theorem aux_ps_transcript_succ (P : Protocol d) (ρ : State d) (n : ℕ) :
    transcriptLaw P ρ (n+1) = (transcriptLaw P ρ n).bind (aux_ps_stepK P n ρ) := rfl

theorem aux_ps_transcript_prob (P : Protocol d) (ρ : State d) (n : ℕ) :
    IsProbabilityMeasure (transcriptLaw P ρ n) := by
  induction n with
  | zero =>
    have := P.seed_probability
    exact Measure.isProbabilityMeasure_map (measurable_id.prodMk measurable_const).aemeasurable
  | succ n ih =>
    rw [aux_ps_transcript_succ]
    constructor
    rw [Measure.bind_apply MeasurableSet.univ (aux_ps_measurable_stepK P n ρ).aemeasurable]
    have h1 : ∀ h, aux_ps_stepK P n ρ h Set.univ = 1 := by
      intro h
      have := P.step_markov n
      simp only [aux_ps_stepK]
      have hm : Measurable (fun y : P.Outcome =>
          (h.1, fun i => if i = n then (Sum.inr y : Unit ⊕ P.Outcome) else h.2 i)) :=
        (aux_ps_measurable_updG P n).comp measurable_prodMk_left
      rw [Measure.map_apply hm MeasurableSet.univ]
      simp
    simp [h1]

theorem aux_ps_bind_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} {f g : α → Measure β} (hf : Measurable f) (hg : Measurable g)
    {a b : ℝ≥0∞} (hμ : μ ≤ a • ν) (hfg : ∀ x, f x ≤ b • g x) :
    μ.bind f ≤ (a * b) • ν.bind g := by
  rw [Measure.le_iff]
  intro S hS
  rw [Measure.bind_apply hS hf.aemeasurable, Measure.smul_apply, smul_eq_mul,
    Measure.bind_apply hS hg.aemeasurable]
  calc ∫⁻ x, f x S ∂μ ≤ ∫⁻ x, b * g x S ∂μ := lintegral_mono fun x => by
        have := (Measure.le_iff.1 (hfg x)) S hS
        simpa using this
    _ ≤ ∫⁻ x, b * g x S ∂(a • ν) := lintegral_mono' hμ le_rfl
    _ = (a * b) * ∫⁻ x, g x S ∂ν := by
        have hgS : Measurable (fun x => g x S) := (Measure.measurable_coe hS).comp hg
        rw [lintegral_smul_measure, lintegral_const_mul b hgS, smul_eq_mul, mul_assoc]

end Meas

section Main
variable {d : ℕ}

def aux_ps_s0 (hd : 0 < d) (E : Encoding d) : State d := ⟨encoded E 0, aux_ps_sigma0 hd E⟩
def aux_ps_si (hd : 0 < d) (E : Encoding d) (i : Fin (gaussDim d)) : State d :=
  ⟨encoded E (Pi.single i (1 / (d:ℝ))), aux_ps_sigmai hd E i⟩

theorem aux_ps_K_le_s0 (hd : 0 < d) (E : Encoding d) (P : Protocol d) (t : ℕ) (ρ : State d)
    (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :
    aux_ps_K P t ρ h ≤ (d : ℝ≥0∞) • aux_ps_K P t (aux_ps_s0 hd E) h := by
  rw [Measure.le_iff]
  intro S hS
  rw [Measure.smul_apply, smul_eq_mul, aux_ps_K_apply P t ρ h S hS, aux_ps_K_apply P t _ h S hS]
  simp only [aux_ps_s0]
  rw [aux_ps_tr_sigma0]
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hM := (P.measurement t h).positive S hS
  have h0 : 0 ≤ ((P.measurement t h).effect S).trace.re := by
    have := hM.trace_nonneg
    exact (Complex.nonneg_iff.mp this).1
  rw [show (d : ℝ≥0∞) = ENNReal.ofReal d by simp, ← ENNReal.ofReal_mul hd'.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_cancel₀ _ hd'.ne']
  exact aux_ps_tr_state_le _ _ ρ.2 hM

theorem aux_ps_Ki_le (hd : 0 < d) (E : Encoding d) (P : Protocol d) (t : ℕ) (i : Fin (gaussDim d))
    (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :
    aux_ps_K P t (aux_ps_si hd E i) h ≤ (2 : ℝ≥0∞) • aux_ps_K P t (aux_ps_s0 hd E) h := by
  rw [Measure.le_iff]
  intro S hS
  rw [Measure.smul_apply, smul_eq_mul, aux_ps_K_apply P t _ h S hS, aux_ps_K_apply P t _ h S hS]
  simp only [aux_ps_s0, aux_ps_si]
  have hM := (P.measurement t h).positive S hS
  have h0 : 0 ≤ ((encoded E 0 * (P.measurement t h).effect S).trace).re := by
    rw [aux_ps_tr_sigma0]
    have := (Complex.nonneg_iff.mp hM.trace_nonneg).1
    positivity
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (aux_ps_tr_sigmai_le hd E i _ hM)

theorem aux_ps_stepK_le (hd : 0 < d) (E : Encoding d) (P : Protocol d) (t : ℕ) (ρ : State d)
    (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :
    aux_ps_stepK P t ρ h ≤ (d : ℝ≥0∞) • aux_ps_stepK P t (aux_ps_s0 hd E) h := by
  have hm : Measurable (fun y : P.Outcome =>
      (h.1, fun i => if i = t then (Sum.inr y : Unit ⊕ P.Outcome) else h.2 i)) :=
    (aux_ps_measurable_updG P t).comp measurable_prodMk_left
  simp only [aux_ps_stepK]
  rw [← Measure.map_smul]
  exact Measure.map_mono (aux_ps_K_le_s0 hd E P t ρ h) hm

theorem aux_ps_transcript_le (hd : 0 < d) (E : Encoding d) (P : Protocol d) (ρ : State d) (t : ℕ) :
    transcriptLaw P ρ t ≤ ((d : ℝ≥0∞) ^ t) • transcriptLaw P (aux_ps_s0 hd E) t := by
  induction t with
  | zero => simp [transcriptLaw]
  | succ t ih =>
    rw [aux_ps_transcript_succ, aux_ps_transcript_succ, pow_succ]
    exact aux_ps_bind_le (aux_ps_measurable_stepK P t ρ) (aux_ps_measurable_stepK P t _) ih
      (aux_ps_stepK_le hd E P t ρ)

theorem aux_ps_transcript_ac (hd : 0 < d) (E : Encoding d) (P : Protocol d) (ρ : State d) (t : ℕ) :
    transcriptLaw P ρ t ≪ transcriptLaw P (aux_ps_s0 hd E) t :=
  Measure.absolutelyContinuous_of_le_smul (aux_ps_transcript_le hd E P ρ t)

end Main

section Tilt
variable {d : ℕ}

def aux_ps_r (hd : 0 < d) (E : Encoding d) (P : Protocol d) (t : ℕ) (i : Fin (gaussDim d)) :
    (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) × P.Outcome → ℝ≥0∞ :=
  ((transcriptLaw P (aux_ps_s0 hd E) t) ⊗ₘ aux_ps_K P t (aux_ps_si hd E i)).rnDeriv
    ((transcriptLaw P (aux_ps_s0 hd E) t) ⊗ₘ aux_ps_K P t (aux_ps_s0 hd E))

def aux_ps_c0 (hd : 0 < d) (E : Encoding d) (P : Protocol d) (t : ℕ) :
    (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) × P.Outcome → Vec (gaussDim d) :=
  fun x i => (d : ℝ) * ((aux_ps_r hd E P t i x).toReal - 1)

theorem aux_ps_c0_meas (hd : 0 < d) (E : Encoding d) (P : Protocol d) (t : ℕ) :
    Measurable (aux_ps_c0 hd E P t) := by
  refine measurable_pi_lambda _ fun i => ?_
  exact measurable_const.mul ((Measure.measurable_rnDeriv _ _).ennreal_toReal.sub measurable_const)

theorem aux_ps_K_int {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    (T : Set (α × β)) (hT : MeasurableSet T) :
    Integrable (fun a => (κ a (Prod.mk a ⁻¹' T)).toReal) μ := by
  refine Integrable.of_bound (Kernel.measurable_kernel_prodMk_left hT).ennreal_toReal.aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

theorem aux_ps_tilt (hd : 0 < d) (E : Encoding d) (P : Protocol d) (t : ℕ)
    (μ : Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))) [IsFiniteMeasure μ]
    (hμ : μ ≪ transcriptLaw P (aux_ps_s0 hd E) t) (θ : Vec (gaussDim d))
    (hρ : ProjectiveMeasurementEquilibration.IsDensityMatrix (encoded E θ)) :
    (∀ᵐ x ∂(μ ⊗ₘ aux_ps_K P t (aux_ps_s0 hd E)), 0 ≤ 1 + dot (aux_ps_c0 hd E P t x) θ) ∧
    μ ⊗ₘ aux_ps_K P t ⟨encoded E θ, hρ⟩ = (μ ⊗ₘ aux_ps_K P t (aux_ps_s0 hd E)).withDensity
      (fun x => ENNReal.ofReal (1 + dot (aux_ps_c0 hd E P t x) θ)) := by
  have hR := aux_ps_transcript_prob P (aux_ps_s0 hd E) t
  set R := transcriptLaw P (aux_ps_s0 hd E) t with hRdef
  set K0 := aux_ps_K P t (aux_ps_s0 hd E) with hK0
  set Λ := R ⊗ₘ K0 with hΛ
  set ν := μ ⊗ₘ K0 with hν
  have hNle : ∀ i, R ⊗ₘ aux_ps_K P t (aux_ps_si hd E i) ≤ (2 : ℝ≥0∞) • Λ := by
    intro i
    rw [Measure.le_iff]
    intro T hT
    rw [Measure.compProd_apply hT, Measure.smul_apply, smul_eq_mul, hΛ, Measure.compProd_apply hT,
      ← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hT)]
    refine lintegral_mono fun h => ?_
    have := (Measure.le_iff.1 (aux_ps_Ki_le hd E P t i h)) _ (measurable_prodMk_left (x := h) hT)
    simpa using this
  have hNac : ∀ i, R ⊗ₘ aux_ps_K P t (aux_ps_si hd E i) ≪ Λ := fun i =>
    Measure.absolutelyContinuous_of_le_smul (hNle i)
  have hNeq : ∀ i, R ⊗ₘ aux_ps_K P t (aux_ps_si hd E i) = Λ.withDensity (aux_ps_r hd E P t i) :=
    fun i => (Measure.withDensity_rnDeriv_eq _ _ (hNac i)).symm
  have htr : ∀ i, μ ⊗ₘ aux_ps_K P t (aux_ps_si hd E i) = ν.withDensity (aux_ps_r hd E P t i) :=
    fun i => aux_ps_transfer hμ (Measure.measurable_rnDeriv _ _) (hNeq i)
  have hνΛ : ν ≪ Λ := hμ.compProd_left K0
  have hr_fin : ∀ i, ∀ᵐ x ∂ν, aux_ps_r hd E P t i x < ∞ := fun i =>
    hνΛ.ae_le (Measure.rnDeriv_lt_top _ _)
  have hr_meas : ∀ i, Measurable (aux_ps_r hd E P t i) := fun i => Measure.measurable_rnDeriv _ _
  have hr_int : ∀ i, Integrable (fun x => (aux_ps_r hd E P t i x).toReal) ν := by
    intro i
    refine integrable_toReal_of_lintegral_ne_top (hr_meas i).aemeasurable ?_
    have := measure_ne_top (μ ⊗ₘ aux_ps_K P t (aux_ps_si hd E i)) Set.univ
    rwa [htr i, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hset : ∀ i (T : Set _), MeasurableSet T →
      (μ ⊗ₘ aux_ps_K P t (aux_ps_si hd E i)).real T = ∫ x in T, (aux_ps_r hd E P t i x).toReal ∂ν := by
    intro i T hT
    rw [htr i, measureReal_def, withDensity_apply _ hT, integral_toReal (hr_meas i).aemeasurable
      (ae_restrict_of_ae (hr_fin i))]
  have hlin : ∀ (T : Set _), MeasurableSet T →
      (μ ⊗ₘ aux_ps_K P t ⟨encoded E θ, hρ⟩).real T = ν.real T +
        ∑ i, θ i * ((d : ℝ) * ((μ ⊗ₘ aux_ps_K P t (aux_ps_si hd E i)).real T - ν.real T)) := by
    intro T hT
    rw [aux_ps_compProd_real _ _ T hT, hν, aux_ps_compProd_real _ _ T hT]
    simp_rw [aux_ps_compProd_real _ _ T hT]
    have hpt : ∀ h, (aux_ps_K P t ⟨encoded E θ, hρ⟩ h (Prod.mk h ⁻¹' T)).toReal =
        (K0 h (Prod.mk h ⁻¹' T)).toReal + ∑ i, θ i * ((d : ℝ) *
          ((aux_ps_K P t (aux_ps_si hd E i) h (Prod.mk h ⁻¹' T)).toReal -
            (K0 h (Prod.mk h ⁻¹' T)).toReal)) := by
      intro h
      have hS := measurable_prodMk_left (x := h) hT
      rw [hK0, aux_ps_K_real _ _ _ _ _ hS, aux_ps_K_real _ _ _ _ _ hS]
      simp_rw [aux_ps_K_real _ _ _ _ _ hS]
      exact aux_ps_tr_linear hd E θ _
    simp_rw [hpt]
    have hi0 := aux_ps_K_int μ K0 T hT
    have hii : ∀ i, Integrable (fun h => (aux_ps_K P t (aux_ps_si hd E i) h (Prod.mk h ⁻¹' T)).toReal) μ :=
      fun i => aux_ps_K_int μ _ T hT
    have hterm : ∀ i, Integrable (fun h => θ i * ((d : ℝ) *
        ((aux_ps_K P t (aux_ps_si hd E i) h (Prod.mk h ⁻¹' T)).toReal -
          (K0 h (Prod.mk h ⁻¹' T)).toReal))) μ :=
      fun i => (((hii i).sub hi0).const_mul _).const_mul _
    rw [integral_add hi0 (integrable_finsetSum _ fun i _ => hterm i),
      integral_finsetSum _ fun i _ => hterm i]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul, integral_sub (hii i) hi0]
  have hfint : Integrable (fun x => 1 + dot (aux_ps_c0 hd E P t x) θ) ν := by
    unfold dot aux_ps_c0
    have hterm : ∀ i, Integrable (fun x => (d : ℝ) * ((aux_ps_r hd E P t i x).toReal - 1) * θ i) ν :=
      fun i => ((((hr_int i).sub (integrable_const _)).const_mul _)).mul_const _
    exact (integrable_const _).add (integrable_finsetSum _ fun i _ => hterm i)
  have hf : ∀ (T : Set _), MeasurableSet T →
      (μ ⊗ₘ aux_ps_K P t ⟨encoded E θ, hρ⟩).real T = ∫ x in T, (1 + dot (aux_ps_c0 hd E P t x) θ) ∂ν := by
    intro T hT
    rw [hlin T hT]
    unfold dot aux_ps_c0
    have hrT : ∀ i, Integrable (fun x => (aux_ps_r hd E P t i x).toReal) (ν.restrict T) :=
      fun i => (hr_int i).integrableOn
    have hterm : ∀ i, Integrable (fun x => (d : ℝ) * ((aux_ps_r hd E P t i x).toReal - 1) * θ i)
        (ν.restrict T) :=
      fun i => ((((hrT i).sub (integrable_const _)).const_mul _)).mul_const _
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hterm i),
      integral_finsetSum _ fun i _ => hterm i, setIntegral_const, smul_eq_mul, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, integral_const_mul, integral_sub (hrT i) (integrable_const _),
      setIntegral_const, smul_eq_mul, mul_one, ← hset i T hT]
    ring
  have hnn : ∀ᵐ x ∂ν, 0 ≤ 1 + dot (aux_ps_c0 hd E P t x) θ :=
    ae_nonneg_of_forall_setIntegral_nonneg hfint fun s hs _ => by
      rw [← hf s hs]; exact measureReal_nonneg
  refine ⟨hnn, ?_⟩
  ext T hT
  rw [withDensity_apply _ hT, ← ofReal_integral_eq_lintegral_ofReal hfint.integrableOn
    (ae_restrict_of_ae hnn), ← hf T hT, ofReal_measureReal (measure_ne_top _ _)]

end Tilt

section Clip
variable {d : ℕ}

theorem aux_ps_pert_enc (E : Encoding d) (θ ψ : Vec (gaussDim d)) :
    ((perturbation E θ * encoded E ψ).trace).re = dot θ ψ := by
  rw [aux_ps_pert_mul_trace]
  unfold dot
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [encoded, Matrix.mul_add, Matrix.trace_add, Complex.add_re, aux_ps_basis_pert,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, E.traceless]
  simp

theorem aux_ps_psd_bounds (hd : 0 < d) (E : Encoding d) (ψ : Vec (gaussDim d))
    (hpsd : (encoded E ψ).PosSemidef) :
    dot ψ ψ ≤ 1 ∧ ∀ θ, |dot θ ψ| ≤ opNorm (perturbation E θ) := by
  have hdm : ProjectiveMeasurementEquilibration.IsDensityMatrix (encoded E ψ) :=
    ⟨hpsd, aux_ps_enc_trace hd E ψ⟩
  have htr1 : ((encoded E ψ).trace).re = 1 := by rw [aux_ps_enc_trace hd]; simp
  constructor
  · have h := aux_ps_trace_le (encoded E ψ) (encoded E ψ) hpsd.isHermitian hpsd 1
      (fun k => (aux_ps_state_eig _ hdm k).2)
    rw [aux_ps_enc_enc hd, htr1] at h
    have : (0:ℝ) < 1 / d := by positivity
    linarith
  · intro θ
    have h := aux_ps_trace_bound (perturbation E θ) (encoded E ψ) (aux_ps_pert_herm E θ) hpsd
      (opNorm (perturbation E θ)) (aux_ps_eig_le_opNorm _ _)
    rwa [aux_ps_pert_enc, htr1, mul_one] at h

theorem aux_ps_vec_state (hd : 0 < d) (E : Encoding d) (w : Fin d → ℂ) (hw : star w ⬝ᵥ w = 1) :
    ∃ θ : Vec (gaussDim d), ProjectiveMeasurementEquilibration.IsDensityMatrix (encoded E θ) ∧
      encoded E θ = vecMulVec w (star w) := by
  have hpsd : (vecMulVec w (star w)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star w
  have htr : (vecMulVec w (star w)).trace = 1 := by
    rw [Matrix.trace_vecMulVec, dotProduct_comm, hw]
  set A : Op d := vecMulVec w (star w) - (1 / (d:ℝ)) • (1 : Op d)
  have hA : A.IsHermitian := hpsd.isHermitian.sub (aux_ps_herm_smul _ _ Matrix.isHermitian_one)
  have hAt : A.trace = 0 := by
    have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [A, Matrix.trace_sub, htr, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp
    field_simp
    ring
  obtain ⟨θ, hθ⟩ := E.spanning A hA hAt
  have heq : encoded E θ = vecMulVec w (star w) := by
    rw [encoded, perturbation, ← hθ]
    simp [A]
  exact ⟨θ, heq ▸ ⟨hpsd, htr⟩, heq⟩

theorem aux_ps_quad (w : Fin d → ℂ) (A : Op d) :
    (vecMulVec w (star w) * A).trace = star w ⬝ᵥ (A *ᵥ w) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec, Matrix.of_apply, dotProduct,
    mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply]
  ring

end Clip

section Good
variable {d : ℕ}

/-- the reconstructed normalized effect density -/
def aux_ps_A (hd : 0 < d) (E : Encoding d) (P : Protocol d) (t : ℕ)
    (x : (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) × P.Outcome) : Op d :=
  encoded E (fun i => aux_ps_c0 hd E P t x i / d)

theorem aux_ps_quadform_meas (hd : 0 < d) (E : Encoding d) (P : Protocol d) (t : ℕ) (v : Fin d → ℂ) :
    Measurable (fun x => (star v ⬝ᵥ (aux_ps_A hd E P t x *ᵥ v)).re) := by
  have hc : Continuous (fun ψ : Vec (gaussDim d) => (star v ⬝ᵥ (encoded E ψ *ᵥ v)).re) := by
    unfold encoded perturbation
    fun_prop
  have hm : Measurable (fun x => (fun i => aux_ps_c0 hd E P t x i / (d:ℝ))) :=
    measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp (aux_ps_c0_meas hd E P t)).div_const _
  exact hc.measurable.comp hm

theorem aux_ps_good_ae (hd : 0 < d) (E : Encoding d) (P : Protocol d) (t : ℕ) (v : Fin d → ℂ) :
    ∀ᵐ x ∂((transcriptLaw P (aux_ps_s0 hd E) t) ⊗ₘ aux_ps_K P t (aux_ps_s0 hd E)),
      0 ≤ (star v ⬝ᵥ (aux_ps_A hd E P t x *ᵥ v)).re := by
  have hR := aux_ps_transcript_prob P (aux_ps_s0 hd E) t
  by_cases hv : v = 0
  · subst hv; simp
  set s : ℝ := (star v ⬝ᵥ v).re with hs
  have hspos : 0 < s := by
    have : star v ⬝ᵥ v = ∑ i, ((Complex.normSq (v i) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.normSq_eq_conj_mul_self]; rfl
    have hne : ∃ i, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    obtain ⟨i0, hi0⟩ := hne
    rw [hs, this, Complex.re_sum]
    simp only [Complex.ofReal_re]
    exact lt_of_lt_of_le (Complex.normSq_pos.2 hi0)
      (Finset.single_le_sum (f := fun i => Complex.normSq (v i)) (fun i _ => Complex.normSq_nonneg _)
        (Finset.mem_univ i0))
  have him : (star v ⬝ᵥ v).im = 0 := by
    simp only [dotProduct, Pi.star_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  set r : ℝ := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.2 hspos
  set w : Fin d → ℂ := ((r⁻¹ : ℝ) : ℂ) • v
  have hw : star w ⬝ᵥ w = 1 := by
    have hvv : star v ⬝ᵥ v = (s : ℂ) := Complex.ext (by simp [hs]) (by simp [him])
    simp only [w, star_smul, smul_dotProduct, dotProduct_smul, hvv, Complex.star_def,
      Complex.conj_ofReal, smul_eq_mul]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have : r⁻¹ * (r⁻¹ * s) = 1 := by
      have : r * r = s := Real.mul_self_sqrt hspos.le
      field_simp; linarith
    rw [this]; simp
  obtain ⟨θ, hρ, hθ⟩ := aux_ps_vec_state hd E w hw
  have h := (aux_ps_tilt hd E P t _ Measure.AbsolutelyContinuous.rfl θ hρ).1
  filter_upwards [h] with x hx
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have key : 1 + dot (aux_ps_c0 hd E P t x) θ =
      d * (star w ⬝ᵥ (aux_ps_A hd E P t x *ᵥ w)).re := by
    rw [← aux_ps_quad, ← hθ, aux_ps_A, aux_ps_enc_enc hd]
    unfold dot
    rw [mul_add, mul_one_div_cancel hd'.ne', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have hww : (star w ⬝ᵥ (aux_ps_A hd E P t x *ᵥ w)).re =
      r⁻¹ * r⁻¹ * (star v ⬝ᵥ (aux_ps_A hd E P t x *ᵥ v)).re := by
    simp only [w, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  rw [hww] at key
  have : 0 ≤ (d:ℝ) * (r⁻¹ * r⁻¹ * (star v ⬝ᵥ (aux_ps_A hd E P t x *ᵥ v)).re) := by linarith
  have hpos : 0 < (d:ℝ) * (r⁻¹ * r⁻¹) := by positivity
  nlinarith

end Good

theorem aux_ps_density {d : ℕ} (hd : 0 < d) (E : Encoding d) (P : Protocol d) :
    ∃ (κ₀ : ℕ → Kernel (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) P.Outcome)
      (c : ℕ → (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) × P.Outcome → Vec (gaussDim d)),
      (∀ t, IsMarkovKernel (κ₀ t)) ∧ (∀ t, Measurable (c t)) ∧
      (∀ t x, normSq (c t x) ≤ (d : ℝ)^2) ∧
      ∀ θ (hρ : ProjectiveMeasurementEquilibration.IsDensityMatrix (encoded E θ)),
        opNorm (perturbation E θ) ≤ 1/(2*(d : ℝ)) →
        (∀ t x, |dot (c t x) θ| ≤ 1/2) ∧
        ∀ t, (transcriptLaw P ⟨encoded E θ,hρ⟩ t) ⊗ₘ
            (P.step t).comap (fun h => ((⟨encoded E θ,hρ⟩ : State d), h)) measurable_prodMk_left =
          ((transcriptLaw P ⟨encoded E θ,hρ⟩ t) ⊗ₘ κ₀ t).withDensity
            (fun x => ENNReal.ofReal (1 + dot (c t x) θ)) := by
  obtain ⟨Vc, hVcc, hVcd⟩ := TopologicalSpace.exists_countable_dense (Fin d → ℂ)
  have := hVcc.to_subtype
  set G : ℕ → Set ((P.Seed × (ℕ → (Unit ⊕ P.Outcome))) × P.Outcome) := fun t =>
    {x | ∀ v ∈ Vc, 0 ≤ (star v ⬝ᵥ (aux_ps_A hd E P t x *ᵥ v)).re} with hG
  have hGm : ∀ t, MeasurableSet (G t) := by
    intro t
    have : G t = ⋂ v ∈ Vc, {x | 0 ≤ (star v ⬝ᵥ (aux_ps_A hd E P t x *ᵥ v)).re} := by
      ext x; simp [hG]
    rw [this]
    exact MeasurableSet.biInter hVcc fun v _ =>
      measurableSet_le measurable_const (aux_ps_quadform_meas hd E P t v)
  have hGpsd : ∀ t x, x ∈ G t → (aux_ps_A hd E P t x).PosSemidef := by
    intro t x hx
    set A := aux_ps_A hd E P t x
    have hAh : A.IsHermitian := aux_ps_enc_herm E _
    have hcl : IsClosed {v : Fin d → ℂ | 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re} :=
      isClosed_le continuous_const (by fun_prop)
    have hall : ∀ v, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re := by
      intro v
      have : closure Vc ⊆ {v : Fin d → ℂ | 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re} :=
        closure_minimal (fun v hv => hx v hv) hcl
      rw [hVcd.closure_eq] at this
      exact this (Set.mem_univ v)
    refine PosSemidef.of_dotProduct_mulVec_nonneg hAh fun v => ?_
    rw [Complex.nonneg_iff]
    exact ⟨hall v, (hAh.im_star_dotProduct_mulVec_self v).symm⟩
  have hGnull : ∀ t, ∀ᵐ x ∂((transcriptLaw P (aux_ps_s0 hd E) t) ⊗ₘ aux_ps_K P t (aux_ps_s0 hd E)),
      x ∈ G t := by
    intro t
    have h : ∀ᵐ x ∂((transcriptLaw P (aux_ps_s0 hd E) t) ⊗ₘ aux_ps_K P t (aux_ps_s0 hd E)),
        ∀ v : Vc, 0 ≤ (star (v : Fin d → ℂ) ⬝ᵥ (aux_ps_A hd E P t x *ᵥ v)).re :=
      ae_all_iff.2 fun v => aux_ps_good_ae hd E P t v
    filter_upwards [h] with x hx
    exact fun v hv => hx ⟨v, hv⟩
  set c : ℕ → (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) × P.Outcome → Vec (gaussDim d) :=
    fun t => (G t).indicator (aux_ps_c0 hd E P t) with hc
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hbound : ∀ t x, x ∈ G t → normSq (aux_ps_c0 hd E P t x) ≤ (d:ℝ)^2 ∧
      ∀ θ, |dot (aux_ps_c0 hd E P t x) θ| ≤ d * opNorm (perturbation E θ) := by
    intro t x hx
    obtain ⟨h1, h2⟩ := aux_ps_psd_bounds hd E _ (hGpsd t x hx)
    have hdec : aux_ps_c0 hd E P t x = fun i => (d:ℝ) * (aux_ps_c0 hd E P t x i / d) := by
      funext i; field_simp
    constructor
    · unfold normSq
      rw [hdec]
      unfold dot at h1 ⊢
      simp_rw [show ∀ i, (d:ℝ) * (aux_ps_c0 hd E P t x i / d) * ((d:ℝ) * (aux_ps_c0 hd E P t x i / d)) =
        (d:ℝ)^2 * ((aux_ps_c0 hd E P t x i / d) * (aux_ps_c0 hd E P t x i / d)) from fun i => by ring]
      rw [← Finset.mul_sum]
      nlinarith
    · intro θ
      have := h2 θ
      have e : dot (aux_ps_c0 hd E P t x) θ = d * dot θ (fun i => aux_ps_c0 hd E P t x i / d) := by
        unfold dot; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp
      rw [e, abs_mul, abs_of_pos hd']
      exact mul_le_mul_of_nonneg_left this hd'.le
  refine ⟨fun t => aux_ps_K P t (aux_ps_s0 hd E), c, fun t => inferInstance,
    fun t => (aux_ps_c0_meas hd E P t).indicator (hGm t), ?_, ?_⟩
  · intro t x
    by_cases hx : x ∈ G t
    · simp only [hc, Set.indicator_of_mem hx]; exact (hbound t x hx).1
    · simp only [hc, Set.indicator_of_notMem hx]; simp [normSq, dot]
  · intro θ hρ hop
    refine ⟨fun t x => ?_, fun t => ?_⟩
    · by_cases hx : x ∈ G t
      · simp only [hc, Set.indicator_of_mem hx]
        refine ((hbound t x hx).2 θ).trans ?_
        calc (d:ℝ) * opNorm (perturbation E θ) ≤ d * (1 / (2 * d)) :=
              mul_le_mul_of_nonneg_left hop hd'.le
          _ = 1/2 := by field_simp
      · simp only [hc, Set.indicator_of_notMem hx]; simp [dot]
    · have hμ := aux_ps_transcript_ac hd E P ⟨encoded E θ, hρ⟩ t
      have hR := aux_ps_transcript_prob P ⟨encoded E θ, hρ⟩ t
      have hR0 := aux_ps_transcript_prob P (aux_ps_s0 hd E) t
      have ht := (aux_ps_tilt hd E P t _ hμ θ hρ).2
      change _ ⊗ₘ aux_ps_K P t ⟨encoded E θ, hρ⟩ = (_ ⊗ₘ aux_ps_K P t (aux_ps_s0 hd E)).withDensity _
      rw [ht]
      refine withDensity_congr_ae ?_
      have hac := hμ.compProd_left (aux_ps_K P t (aux_ps_s0 hd E))
      filter_upwards [hac.ae_le (hGnull t)] with x hx
      simp only [hc, Set.indicator_of_mem hx]

/-! ### Part 3: coupling from a common sub-measure; output laws of query policies are probabilities -/

theorem aux_ps_coupling {Ω : Type} [MeasurableSpace Ω] (μ ν α : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hαμ : α ≤ μ) (hαν : α ≤ ν) (p : ℝ)
    (hp : ENNReal.ofReal p ≤ α Set.univ) : Nonempty (Coupling Ω μ ν p) := by
  have hαf : IsFiniteMeasure α := isFiniteMeasure_of_le μ hαμ
  set a := α Set.univ with ha
  set β := μ - α
  set γ := ν - α
  have hβ : β Set.univ = 1 - a := by
    simp only [β]; rw [Measure.sub_apply MeasurableSet.univ hαμ, measure_univ]
  have hγ : γ Set.univ = 1 - a := by
    simp only [γ]; rw [Measure.sub_apply MeasurableSet.univ hαν, measure_univ]
  have hβμ : α + β = μ := by simp only [β]; rw [add_comm]; exact Measure.sub_add_cancel_of_le hαμ
  have hγν : α + γ = ν := by simp only [γ]; rw [add_comm]; exact Measure.sub_add_cancel_of_le hαν
  -- normalized product of residuals
  have hkey1 : ((1 - a)⁻¹ • (β.prod γ)).map Prod.fst = β := by
    rw [Measure.map_smul, Measure.map_fst_prod, hγ, smul_smul]
    by_cases h1 : 1 - a = 0
    · have : β = 0 := by rw [← Measure.measure_univ_eq_zero, hβ, h1]
      rw [this, smul_zero]
    · rw [ENNReal.inv_mul_cancel h1 (by
        exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self), one_smul]
  have hkey2 : ((1 - a)⁻¹ • (β.prod γ)).map Prod.snd = γ := by
    rw [Measure.map_smul, Measure.map_snd_prod, hβ, smul_smul]
    by_cases h1 : 1 - a = 0
    · have : γ = 0 := by rw [← Measure.measure_univ_eq_zero, hγ, h1]
      rw [this, smul_zero]
    · rw [ENNReal.inv_mul_cancel h1 (by
        exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self), one_smul]
  set law : Measure (Ω ⊕ (Ω × Ω)) := α.map Sum.inl + ((1 - a)⁻¹ • (β.prod γ)).map Sum.inr
  have hl : Measurable (Sum.elim (fun x : Ω => x) (fun z : Ω × Ω => z.1)) :=
    measurable_id.sumElim measurable_fst
  have hr : Measurable (Sum.elim (fun x : Ω => x) (fun z : Ω × Ω => z.2)) :=
    measurable_id.sumElim measurable_snd
  have hlaw_l : law.map (Sum.elim (fun x : Ω => x) (fun z : Ω × Ω => z.1)) = μ := by
    simp only [law]
    rw [Measure.map_add _ _ hl, Measure.map_map hl measurable_inl, Measure.map_map hl measurable_inr]
    have e1 : (Sum.elim (fun x : Ω => x) (fun z : Ω × Ω => z.1)) ∘ Sum.inl = id := rfl
    have e2 : (Sum.elim (fun x : Ω => x) (fun z : Ω × Ω => z.1)) ∘ Sum.inr = Prod.fst := rfl
    rw [e1, e2, Measure.map_id, hkey1, hβμ]
  have hlaw_r : law.map (Sum.elim (fun x : Ω => x) (fun z : Ω × Ω => z.2)) = ν := by
    simp only [law]
    rw [Measure.map_add _ _ hr, Measure.map_map hr measurable_inl, Measure.map_map hr measurable_inr]
    have e1 : (Sum.elim (fun x : Ω => x) (fun z : Ω × Ω => z.2)) ∘ Sum.inl = id := rfl
    have e2 : (Sum.elim (fun x : Ω => x) (fun z : Ω × Ω => z.2)) ∘ Sum.inr = Prod.snd := rfl
    rw [e1, e2, Measure.map_id, hkey2, hγν]
  have hprob : IsProbabilityMeasure law := by
    constructor
    have := congrArg (fun m : Measure Ω => m Set.univ) hlaw_l
    simp only [measure_univ] at this
    rwa [Measure.map_apply hl MeasurableSet.univ, Set.preimage_univ] at this
  refine ⟨⟨Ω ⊕ (Ω × Ω), inferInstance, law, hprob,
    Sum.elim (fun x : Ω => x) (fun z : Ω × Ω => z.1),
    Sum.elim (fun x : Ω => x) (fun z : Ω × Ω => z.2), hl, hr, hlaw_l, hlaw_r,
    Set.range Sum.inl, measurableSet_range_inl, ?_, ?_⟩⟩
  · rintro x ⟨y, rfl⟩; rfl
  · refine hp.trans ?_
    simp only [law]
    rw [Measure.add_apply, Measure.map_apply measurable_inl measurableSet_range_inl,
      Set.preimage_range]
    exact le_self_add

theorem aux_ps_prefix_snoc {N : ℕ} (y : Fin N → ℝ) (a : ℝ) (j : ℕ) (hj : j ≤ N) :
    responsePrefix (Fin.snoc y a : Fin (N+1) → ℝ) j = responsePrefix y j := by
  funext i
  unfold responsePrefix
  by_cases hij : i < j
  · have hiN : i < N := lt_of_lt_of_le hij hj
    have hiN1 : i < N + 1 := by omega
    rw [dif_pos hiN1, dif_pos hiN, if_pos hij, if_pos hij]
    have : (⟨i, hiN1⟩ : Fin (N+1)) = Fin.castSucc ⟨i, hiN⟩ := rfl
    rw [this, Fin.snoc_castSucc]
  · by_cases h1 : i < N + 1
    · rw [dif_pos h1, if_neg hij]
      by_cases h2 : i < N
      · rw [dif_pos h2, if_neg hij]
      · rw [dif_neg h2]
    · have h2 : ¬ i < N := by omega
      rw [dif_neg h1, dif_neg h2]

@[fun_prop]
theorem aux_ps_measurable_prefix {N : ℕ} (j : ℕ) :
    Measurable (fun y : Fin N → ℝ => responsePrefix y j) := by
  refine measurable_pi_lambda _ fun i => ?_
  unfold responsePrefix
  by_cases h1 : i < N
  · simp only [dif_pos h1]
    by_cases h2 : i < j
    · simp only [if_pos h2]; exact measurable_pi_apply _
    · simp only [if_neg h2]; exact measurable_const
  · simp only [dif_neg h1]; exact measurable_const

theorem aux_ps_gauss_term_meas (g : ℕ → (ℕ → ℝ) → ℝ) (hg : ∀ j, Measurable (g j)) (N : ℕ)
    (j : Fin N) : Measurable (fun z : Fin N → ℝ =>
      ENNReal.ofReal (gaussianPDFReal (g j (responsePrefix z j)) 1 (z j))) := by
  have h1 : Measurable (fun z : Fin N → ℝ => g j (responsePrefix z j)) :=
    (hg (j : ℕ)).comp (aux_ps_measurable_prefix (j : ℕ))
  have hgj : Measurable (g j) := hg j
  simp only [gaussianPDFReal_def]
  fun_prop

theorem aux_ps_gauss_seq (g : ℕ → (ℕ → ℝ) → ℝ) (hg : ∀ j, Measurable (g j)) :
    ∀ N : ℕ, ∫⁻ y : Fin N → ℝ, ∏ j : Fin N,
      ENNReal.ofReal (gaussianPDFReal (g j (responsePrefix y j)) 1 (y j)) = 1 := by
  intro N
  induction N with
  | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]; exact Measure.pi_empty_univ _
  | succ N ih =>
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (N+1) => ℝ) (Fin.last N)).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hvol : (volume : Measure (ℝ × (Fin N → ℝ))) = (volume : Measure ℝ).prod volume := rfl
    rw [hvol]
    have hF : Measurable (fun z : Fin (N+1) → ℝ => ∏ j : Fin (N+1),
        ENNReal.ofReal (gaussianPDFReal (g j (responsePrefix z j)) 1 (z j))) := by
      exact Finset.measurable_prod _ fun j _ => aux_ps_gauss_term_meas g hg (N+1) j
    have hsw := lintegral_prod_symm' (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin N → ℝ)))
      _ (hF.comp (MeasurableEquiv.measurable (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N+1) => ℝ)
        (Fin.last N)).symm))
    simp only [Function.comp_def] at hsw
    rw [hsw, ← ih]
    refine lintegral_congr fun y => ?_
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_last']
    simp_rw [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
      Fin.val_last]
    have hpre : ∀ (a : ℝ) (j : Fin N), responsePrefix (Fin.snoc y a : Fin (N+1) → ℝ) (j : ℕ) =
        responsePrefix y j := fun a j => aux_ps_prefix_snoc y a j (le_of_lt j.isLt)
    have hpreN : ∀ a : ℝ, responsePrefix (Fin.snoc y a : Fin (N+1) → ℝ) N = responsePrefix y N :=
      fun a => aux_ps_prefix_snoc y a N le_rfl
    simp_rw [hpre, hpreN]
    rw [lintegral_const_mul' _ _ (by
      exact (ENNReal.prod_lt_top fun j _ => ENNReal.ofReal_lt_top).ne)]
    rw [lintegral_gaussianPDFReal_eq_one _ one_ne_zero, mul_one]

theorem aux_ps_query_prob {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (S : QueryPolicy D Ω) (N : ℕ)
    (θ : Vec D) : IsProbabilityMeasure (queryOutputLawAt S N θ) := by
  have := S.seed_probability
  have hq : ∀ j : ℕ, Measurable (fun h : S.Seed × (ℕ → ℝ) => dot (S.query j h) θ) := by
    intro j
    unfold dot
    exact Finset.measurable_sum _ fun i _ => (S.measurable_query j i).mul measurable_const
  have hden : Measurable (fun h : S.Seed × (Fin N → ℝ) =>
      ENNReal.ofReal (conditionalDensity S N θ h)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold conditionalDensity
    refine Finset.measurable_prod _ fun j _ => ?_
    have h1 : Measurable (fun h : S.Seed × (Fin N → ℝ) =>
        dot (S.query j (h.1, responsePrefix h.2 j)) θ) :=
      (hq j).comp (measurable_fst.prodMk ((aux_ps_measurable_prefix (j : ℕ)).comp measurable_snd))
    have h2 : Measurable (fun h : S.Seed × (Fin N → ℝ) => h.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    simp only [gaussianPDFReal_def]
    fun_prop
  have hlaw : IsProbabilityMeasure (queryLawAt S N θ) := by
    constructor
    rw [queryLawAt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod _ hden.aemeasurable]
    have hin : ∀ s : S.Seed, ∫⁻ y : Fin N → ℝ, ENNReal.ofReal (conditionalDensity S N θ (s, y)) = 1 := by
      intro s
      have hg : ∀ j : ℕ, Measurable (fun p : ℕ → ℝ => dot (S.query j (s, p)) θ) :=
        fun j => (hq j).comp measurable_prodMk_left
      rw [← aux_ps_gauss_seq (fun j p => dot (S.query j (s, p)) θ) hg N]
      refine lintegral_congr fun y => ?_
      unfold conditionalDensity
      rw [ENNReal.ofReal_prod_of_nonneg fun j _ => gaussianPDFReal_nonneg _ _ _]
    simp_rw [hin]
    simp
  unfold queryOutputLawAt
  have hout : Measurable (fun h : S.Seed × (Fin N → ℝ) => S.output (h.1, responsePrefix h.2 N)) :=
    S.measurable_output.comp (measurable_fst.prodMk ((aux_ps_measurable_prefix N).comp measurable_snd))
  exact Measure.isProbabilityMeasure_map hout.aemeasurable

/-! ### Main theorem (reduction to `analytic_factory` and `rejection_simulation`) -/

theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → ∀ (E : Encoding d) (n : ℕ) (P : Protocol d),
  ∃ S : QueryPolicy (gaussDim d) (P.Seed × (ℕ → (Unit ⊕ P.Outcome))),
    IsBoundedQuery S (d : ℝ) ∧
    (∀ θ, IsProbabilityMeasure (queryOutputLawAt S ⌈C*(n : ℝ)⌉₊ θ)) ∧
    ∀ θ (hρ : ProjectiveMeasurementEquilibration.IsDensityMatrix (encoded E θ)),
      opNorm (perturbation E θ) ≤ 1/(2*(d : ℝ)) →
      Nonempty (Coupling _ (queryOutputLawAt S ⌈C*(n : ℝ)⌉₊ θ)
        (transcriptLaw P ⟨encoded E θ,hρ⟩ n) (99/100)) := by
  obtain ⟨F, Cf, hCf, hF⟩ := aux_ps_gauss_factory
  obtain ⟨C, hC, hsim⟩ := rejection_simulation F Cf hCf hF
  refine ⟨C, hC, fun d hd E n P => ?_⟩
  obtain ⟨κ₀, c, hκ, hcm, hcb, hθ⟩ := aux_ps_density hd E P
  obtain ⟨S, hS1, hS3⟩ := hsim d E n P κ₀ c hκ hcm hcb
  refine ⟨S, hS1, fun θ => aux_ps_query_prob S _ θ, fun θ hρ hop => ?_⟩
  obtain ⟨h1, h2⟩ := hθ θ hρ hop
  obtain ⟨α, hα1, hα2, hα3⟩ := hS3 θ hρ h1 h2
  have := aux_ps_query_prob S ⌈C*(n : ℝ)⌉₊ θ
  have := aux_ps_transcript_prob P ⟨encoded E θ, hρ⟩ n
  exact aux_ps_coupling _ _ α hα1 hα2 _ hα3
