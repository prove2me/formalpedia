-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P40.tight_nosignaling_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yivy Yu
-- created : 2026-12-11T02:12:27.244971+00:00
-- url     : https://prove2.me/submissions/8c6fd3b6-af41-49f5-908f-804bdd665755

import Definitions.hex_71.hex_06.Def_QAlgorithms_Papers_Independent_Extend50_P40
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000
noncomputable section
namespace QAlgorithms.Papers.Independent.Extend50.P40
open QAlgorithms
open scoped Matrix ComplexConjugate ComplexOrder
open QAlgorithms.Papers.Independent.Support21.P16 (oneMixed)
namespace NSProof
abbrev QMat := Matrix (Fin 2) (Fin 2) ℂ
abbrev BMat := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

theorem half_sq : ((Real.sqrt 2 : ℂ)⁻¹)^2 = (1/2 : ℂ) := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

def phaseU : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![1,0;0,Complex.I], by
    rw [Matrix.mem_unitaryGroup_iff']
    change (!![1,0;0,Complex.I] : QMat)ᴴ * !![1,0;0,Complex.I] = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]⟩

def flipU : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![0,1;1,0], by
    rw [Matrix.mem_unitaryGroup_iff']
    change (!![0,1;1,0] : QMat)ᴴ * !![0,1;1,0] = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]⟩

def hadU : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![(Real.sqrt 2 : ℂ)⁻¹,(Real.sqrt 2 : ℂ)⁻¹;
      (Real.sqrt 2 : ℂ)⁻¹,-(Real.sqrt 2 : ℂ)⁻¹], by
    rw [Matrix.mem_unitaryGroup_iff']
    change (!![(Real.sqrt 2 : ℂ)⁻¹,(Real.sqrt 2 : ℂ)⁻¹;
      (Real.sqrt 2 : ℂ)⁻¹,-(Real.sqrt 2 : ℂ)⁻¹] : QMat)ᴴ * _ = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div] <;>
      ring_nf <;> rw [half_sq] <;> norm_num⟩

def rotate (U : Matrix.unitaryGroup (Fin 2) ℂ) (A : BMat) : BMat :=
  Matrix.kronecker (U : QMat) (U : QMat) * A * (Matrix.kronecker (U : QMat) (U : QMat))ᴴ

theorem ket_norm (i : Fin 2) : ‖ket i‖ = 1 := by simp [ket]

theorem phase_input : (phaseU : QMat) * pureDensity (ket (0 : Fin 2)) * (phaseU : QMat)ᴴ = pureDensity (ket (0 : Fin 2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseU, pureDensity, ket, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecHead, Matrix.vecTail]

theorem flip_input : (flipU : QMat) * pureDensity (ket (0 : Fin 2)) * (flipU : QMat)ᴴ = pureDensity (ket (1 : Fin 2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flipU, pureDensity, ket, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecHead, Matrix.vecTail]

theorem had_input (i : Fin 2) : (hadU : QMat) * pureDensity (ket i) * (hadU : QMat)ᴴ =
    pureDensity (equator (if i = 0 then 0 else Real.pi)) := by
  have he : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [hadU, pureDensity, ket, equator, Matrix.mul_apply, Matrix.conjTranspose_apply,
      he, Matrix.vecHead, Matrix.vecTail, -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div] <;> ring

/-- Invariance under a quarter-turn about z forces the 1+2+1 block form. -/
theorem block_zero (R : BMat) (h : R = rotate phaseU R) :
    ∀ p q, p.1.val + p.2.val ≠ q.1.val + q.2.val → R p q = 0 := by
  intro ⟨i,j⟩ ⟨k,l⟩ hn
  have he := congrFun (congrFun h (i,j)) (k,l)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp at hn <;>
    simp [rotate, phaseU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] at he <;>
    apply Complex.ext <;>
    have hr := congrArg Complex.re he <;> have hi := congrArg Complex.im he <;>
    simp [Complex.mul_re, Complex.mul_im] at hr hi ⊢ <;> linarith


def block (R : BMat) : BMat := fun p q =>
  if p.1.val+p.2.val = q.1.val+q.2.val then R p q else 0

theorem block_eq (R : BMat) (h : R = rotate phaseU R) : R = block R := by
  ext p q
  unfold block
  split_ifs with he
  · rfl
  exact block_zero R h p q he

/-- The no-signaling ensemble equality equates longitudinal and transverse correlations. -/
theorem ensemble_relation (R : BMat) (hp : R = rotate phaseU R)
    (hns : rotate hadU R + rotate hadU (rotate flipU R) = R + rotate flipU R) :
    (R (0,1) (1,0) + R (1,0) (0,1)).re =
      (R (0,0) (0,0) + R (1,1) (1,1) - R (0,1) (0,1) - R (1,0) (1,0)).re := by
  have he := congrFun (congrFun hns (0,0)) (1,1)
  rw [block_eq R hp] at he
  simp [rotate, hadU, flipU, block, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two,
    -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div] at he
  have h4 : ((Real.sqrt 2 : ℂ)⁻¹)^4 = (1/4 : ℂ) := by
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul, half_sq]
    norm_num
  ring_nf at he
  rw [h4] at he
  have hr := congrArg Complex.re he
  simp [Complex.add_re, Complex.sub_re, Complex.mul_re] at hr ⊢
  linarith

theorem upper (F : Superop (Fin 2) (Fin 2 × Fin 2)) (eta : ℝ)
    (h : NoSignalingFamily F eta) : eta ≤ 2/3 ∧ (1+eta)/2 ≤ 5/6 := by
  let R := F (pureDensity (ket (0 : Fin 2)))
  have hd := h.1 (ket 0) (ket_norm 0)
  have hp : R = rotate phaseU R := by
    simpa only [rotate, R, phase_input] using h.2.1 phaseU (ket 0) (ket_norm 0)
  have hf : F (pureDensity (ket (1 : Fin 2))) = rotate flipU R := by
    simpa only [rotate, R, flip_input] using h.2.1 flipU (ket 0) (ket_norm 0)
  have hx0 : F (pureDensity (equator 0)) = rotate hadU R := by
    simpa only [rotate, R, had_input, ite_true] using h.2.1 hadU (ket 0) (ket_norm 0)
  have hx1 : F (pureDensity (equator Real.pi)) = rotate hadU (rotate flipU R) := by
    have hc := h.2.1 hadU (ket 1) (ket_norm 1)
    simpa only [had_input, Fin.isValue, one_ne_zero, ite_false, hf, rotate] using hc
  have he : rotate hadU R + rotate hadU (rotate flipU R) = R + rotate flipU R := by
    simpa only [hx0, hx1, hf] using h.2.2
  have hc := ensemble_relation R hp he
  have hpR : R.PosSemidef := hd.1.1
  have hn : 0 ≤ (R (1,1) (1,1)).re := (Complex.nonneg_iff.mp hpR.diag_nonneg).1
  let v : Fin 2 × Fin 2 → ℂ := fun p => if p = (0,1) then 1 else if p = (1,0) then -1 else 0
  have hv := (Complex.nonneg_iff.mp (hpR.dotProduct_mulVec_nonneg v)).1
  simp [v, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two] at hv
  have ha := congrArg Complex.re (congrFun (congrFun hd.2.1 0) 0)
  have hb := congrArg Complex.re (congrFun (congrFun hd.2.1 1) 1)
  have he' := congrArg Complex.re (congrFun (congrFun hd.2.2 1) 1)
  change (traceRight R 0 0).re = _ at ha
  change (traceRight R 1 1).re = _ at hb
  change (traceLeft R 1 1).re = _ at he'
  simp [traceRight, traceLeft, pureDensity, ket, depol, oneMixed, Matrix.trace,
    Fin.sum_univ_two, Complex.mul_re, Complex.sub_re, Complex.add_re] at ha hb he'
  simp only [Complex.add_re, Complex.sub_re] at hc
  have hu : eta ≤ 2/3 := by linarith
  exact ⟨hu, by linarith⟩

/-- The two discarded-machine basis states give a normalized Kraus family for any isometry. -/
theorem channel_of_isometry {d : ℕ} (V : Matrix (Triple d) (Fin d) ℂ)
    (hV : Vᴴ * V = 1) : IsChannel (cloneChannel V) := by
  let K : Fin d → Matrix (Fin d × Fin d) (Fin d) ℂ :=
    fun m p i => V (p.1, (p.2, m)) i
  refine ⟨d, K, ?_, ?_⟩
  · unfold IsKrausFamily
    have hk : ∑ m, (K m)ᴴ * K m = Vᴴ * V := by
      ext i j
      rw [Matrix.sum_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      dsimp only [K]
      rw [Finset.sum_comm]
      congr 1
      funext a
      rw [Finset.sum_comm]
    exact hk.trans hV
  intro A
  ext p q
  simp only [cloneChannel, krausApply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, K]
  congr 1

/-- Both nonzero amplitudes are multiples of one real square root. -/
theorem large_eq_twice_small : (Real.sqrt (2/3) : ℂ) = 2 * (Real.sqrt (1/6) : ℂ) := by
  have hr : Real.sqrt (2/3) = 2 * Real.sqrt (1/6) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  exact_mod_cast hr

theorem small_sq : (Real.sqrt (1/6) : ℂ) ^ 2 = (1/6 : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The two columns of the concrete cloner form an orthonormal pair. -/
theorem bh_isometry : bhMatrixᴴ * bhMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, bhMatrix, large_eq_twice_small, Complex.conj_ofNat,
      -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div] <;>
    ring_nf <;> rw [small_sq] <;> norm_num

/-- A normalized qubit's two probabilities sum to one in complex coordinates. -/
theorem qubit_normalization (psi : EuclideanSpace ℂ (Fin 2)) (hpsi : ‖psi‖ = 1) :
    psi 0 * conj (psi 0) + psi 1 * conj (psi 1) = 1 := by
  have hn : ‖psi 0‖ ^ 2 + ‖psi 1‖ ^ 2 = 1 := by
    have hn := congrArg (fun r : ℝ => r^2) hpsi
    change ‖psi‖ ^ 2 = (1:ℝ)^2 at hn
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
    simpa only [one_pow] using hn
  rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hn]
  rfl



def symmetrizer : BMat := fun p q =>
  (1/2:ℂ) * ((if p = q then 1 else 0) + (if p = (q.2,q.1) then 1 else 0))

def werner (A : QMat) : BMat :=
  (2/3:ℂ) • (symmetrizer * Matrix.kronecker A (1 : QMat) * symmetrizer)

theorem symmetrizer_comm (U : QMat) :
    symmetrizer * Matrix.kronecker U U = Matrix.kronecker U U * symmetrizer := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [symmetrizer, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

theorem symmetrizer_star : symmetrizerᴴ = symmetrizer := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [symmetrizer, Matrix.conjTranspose_apply]

theorem bh_werner (A : QMat) : cloneChannel bhMatrix A = werner A := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [cloneChannel, werner, symmetrizer, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, bhMatrix, large_eq_twice_small,
      Complex.conj_ofNat, -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div] <;>
    ring_nf <;> simp only [small_sq] <;> ring

theorem werner_channel : IsChannel werner := by
  have he : werner = cloneChannel bhMatrix := funext fun A => (bh_werner A).symm
  rw [he]
  exact channel_of_isometry bhMatrix bh_isometry

/-- Identical unitary changes of basis commute with symmetrization. -/
theorem werner_covariance (U : Matrix.unitaryGroup (Fin 2) ℂ) (A : QMat) :
    werner ((U : QMat) * A * (U : QMat)ᴴ) =
    Matrix.kronecker (U : QMat) (U : QMat) * werner A *
      (Matrix.kronecker (U : QMat) (U : QMat))ᴴ := by
  let K := Matrix.kronecker (U : QMat) (U : QMat)
  have hU : (U : QMat) * (U : QMat)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp U.property)
  have hk : Matrix.kronecker ((U : QMat) * A * (U : QMat)ᴴ) (1 : QMat) =
      K * Matrix.kronecker A (1 : QMat) * Kᴴ := by
    dsimp [K]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, hU]
  have hc := symmetrizer_comm (U : QMat)
  have hc' : symmetrizer * Kᴴ = Kᴴ * symmetrizer := by
    have hh := congrArg Matrix.conjTranspose hc
    simpa only [Matrix.conjTranspose_mul, symmetrizer_star] using hh.symm
  unfold werner
  rw [hk]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  change symmetrizer * (K * Matrix.kronecker A 1 * Kᴴ) * symmetrizer =
    K * (symmetrizer * Matrix.kronecker A 1 * symmetrizer) * Kᴴ
  calc
    _ = (symmetrizer * K) * Matrix.kronecker A 1 * (Kᴴ * symmetrizer) := by simp only [Matrix.mul_assoc]
    _ = (K * symmetrizer) * Matrix.kronecker A 1 * (symmetrizer * Kᴴ) := by rw [hc, hc']
    _ = _ := by simp only [Matrix.mul_assoc]


/-- Finite normalized Kraus maps preserve density operators. -/
theorem channel_density (T : QMat → BMat) (hT : IsChannel T)
    (psi : EuclideanSpace ℂ (Fin 2)) (hpsi : ‖psi‖ = 1) :
    IsDensityMatrix (T (pureDensity psi)) := by
  obtain ⟨m, K, hK, hTK⟩ := hT
  have hp : (pureDensity psi).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star (psi : Fin 2 → ℂ)
  have ht : (pureDensity psi).trace = 1 := by
    simpa [Matrix.trace, pureDensity, Fin.sum_univ_two] using qubit_normalization psi hpsi
  rw [hTK]
  refine ⟨?_, ?_⟩
  · exact Matrix.posSemidef_sum _ (fun j _ => hp.mul_mul_conjTranspose_same (K j))
  change (∑ j, K j * pureDensity psi * (K j)ᴴ).trace = 1
  rw [Matrix.trace_sum]
  calc
    _ = ∑ j, ((K j)ᴴ * K j * pureDensity psi).trace := by
      apply Finset.sum_congr rfl
      intro j _
      exact Matrix.trace_mul_cycle (K j) (pureDensity psi) (K j)ᴴ
    _ = 1 := by rw [← Matrix.trace_sum, ← Matrix.sum_mul, hK, Matrix.one_mul, ht]

theorem werner_marginals (A : QMat) :
    traceRight (werner A) = depol (2/3) A ∧ traceLeft (werner A) = depol (2/3) A := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [traceRight, traceLeft, werner, symmetrizer, Matrix.mul_apply, Matrix.trace,
      Fintype.sum_prod_type, Fin.sum_univ_two, depol, oneMixed] <;> ring

theorem werner_add (A B : QMat) : werner (A+B) = werner A + werner B := by
  simp [werner, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, smul_add]

theorem equator_ensemble :
    pureDensity (equator 0) + pureDensity (equator Real.pi) =
      pureDensity (ket (0 : Fin 2)) + pureDensity (ket (1 : Fin 2)) := by
  have he : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹)^2 = (1/2:ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pureDensity, equator, ket, he, -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div] <;>
    ring_nf <;> rw [h2] <;> norm_num

theorem werner_family : NoSignalingFamily werner (2/3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro psi hpsi
    exact ⟨channel_density werner werner_channel psi hpsi,
      (werner_marginals (pureDensity psi)).1, (werner_marginals (pureDensity psi)).2⟩
  · intro U psi _
    exact werner_covariance U (pureDensity psi)
  rw [← werner_add, equator_ensemble, werner_add]


end NSProof
end QAlgorithms.Papers.Independent.Extend50.P40

open QAlgorithms
open QAlgorithms.Papers.Independent.Extend50.P40
theorem solution :
    (∀ (F : Superop (Fin 2) (Fin 2 × Fin 2)) (eta : ℝ), NoSignalingFamily F eta →
      eta ≤ 2 / 3 ∧ (1 + eta) / 2 ≤ 5 / 6) ∧
    ∃ T : Superop (Fin 2) (Fin 2 × Fin 2), IsChannel T ∧ NoSignalingFamily T (2 / 3) := by
  exact ⟨NSProof.upper, NSProof.werner, NSProof.werner_channel, NSProof.werner_family⟩
