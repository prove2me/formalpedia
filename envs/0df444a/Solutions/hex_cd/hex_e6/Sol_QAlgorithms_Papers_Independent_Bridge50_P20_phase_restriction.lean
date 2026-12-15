-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P20.phase_restriction
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:23:20.967578+00:00
-- url     : https://prove2.me/submissions/47830120-d1e1-4d8a-a715-dd10c71dfaa3

import Definitions.hex_2c.hex_57.Def_QAlgorithms_Papers_Independent_Bridge50_P20

noncomputable section

open QAlgorithms QAlgorithms.Entanglement
open QAlgorithms.Papers.Independent.Bridge50.P20
open QAlgorithms.Papers.Independent.Dependency50.P35 (maxRelative)
open QAlgorithms.Papers.Independent.Information100.P75 (mixedIdentity)
open QAlgorithms.Papers.Independent.Next46.P29 (zRotation)
open QAlgorithms.Papers.Independent.Support50.P11 (choiState)
open scoped Matrix ComplexConjugate ComplexOrder

attribute [local instance] Classical.propDecidable Classical.decEq

def pcS (b : Fin 2) : ℝ := if b = 0 then 1 else -1

def pcW (θ : ℝ) (b : Fin 2) : ℂ := Complex.exp (((θ * pcS b / 2 : ℝ) : ℂ) * Complex.I)

lemma pcW_star (θ : ℝ) (b : Fin 2) :
    star (pcW θ b) = Complex.exp (((-(θ * pcS b / 2) : ℝ) : ℂ) * Complex.I) := by
  rw [pcW, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

lemma pcW_norm (θ : ℝ) (b : Fin 2) : star (pcW θ b) * pcW θ b = 1 := by
  rw [pcW_star, pcW, ← Complex.exp_add]
  simp

lemma pcW_norm' (θ : ℝ) (b : Fin 2) : pcW θ b * star (pcW θ b) = 1 := by
  rw [mul_comm]; exact pcW_norm θ b

lemma pc_zRot_neg (θ : ℝ) : zRotation (-θ) = Matrix.diagonal (pcW θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zRotation, pcW, pcS] <;> ring_nf

lemma pc_zRot_pos (θ : ℝ) : zRotation θ = Matrix.diagonal (fun b => star (pcW θ b)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zRotation, pcW_star, pcS] <;> ring_nf

lemma pc_phaseUnitary (θ : ℝ) : phaseUnitary θ =
    Matrix.diagonal (fun x : Fin 2 × Fin 2 => pcW θ x.1 * star (pcW θ x.2)) := by
  rw [phaseUnitary, pc_zRot_neg, pc_zRot_pos]
  exact Matrix.diagonal_kronecker_diagonal _ _

lemma pc_phaseConjugate (θ : ℝ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (x y) :
    phaseConjugate θ M x y =
      (pcW θ x.1 * star (pcW θ x.2)) * M x y * star (pcW θ y.1 * star (pcW θ y.2)) := by
  rw [phaseConjugate, pc_phaseUnitary, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  rfl


def pcSZ (x : Fin 2 × Fin 2) : ℤ := (if x.1 = 0 then 1 else 0) - (if x.2 = 0 then 1 else 0)

lemma pcSZ_cast (x : Fin 2 × Fin 2) : ((pcSZ x : ℤ) : ℝ) = (pcS x.1 - pcS x.2) / 2 := by
  obtain ⟨a, b⟩ := x
  fin_cases a <;> fin_cases b <;> simp [pcSZ, pcS] <;> norm_num

lemma pcSZ_range (x y : Fin 2 × Fin 2) : -2 ≤ pcSZ x - pcSZ y ∧ pcSZ x - pcSZ y ≤ 2 := by
  unfold pcSZ; split_ifs <;> omega

lemma pc_phase (θ : ℝ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (x y) :
    phaseConjugate θ M x y =
      Complex.exp (((pcSZ x - pcSZ y : ℤ) : ℂ) * Complex.I * θ) * M x y := by
  rw [pc_phaseConjugate, star_mul, star_star, pcW_star, pcW_star]
  simp only [pcW]
  have h : Complex.exp (((pcSZ x - pcSZ y : ℤ) : ℂ) * Complex.I * θ) =
      Complex.exp (((θ * pcS x.1 / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-(θ * pcS x.2 / 2) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-(θ * pcS y.1 / 2) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((θ * pcS y.2 / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hx := pcSZ_cast x
    have hy := pcSZ_cast y
    push_cast
    have hx' : ((pcSZ x : ℂ)) = ((pcS x.1 : ℂ) - pcS x.2) / 2 := by exact_mod_cast hx
    have hy' : ((pcSZ y : ℂ)) = ((pcS y.1 : ℂ) - pcS y.2) / 2 := by exact_mod_cast hy
    rw [hx', hy']; ring
  rw [h]; ring

lemma pc_int_exp (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((n : ℂ) * Complex.I * θ) =
      if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hc : (n : ℂ) * Complex.I ≠ 0 := by
      simp [hn, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hc]
    have : Complex.exp ((n : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I n]; congr 1; push_cast; ring
    rw [this]; simp

lemma pc_twirl (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (x y) :
    phaseTwirl M x y = if pcSZ x = pcSZ y then M x y else 0 := by
  simp only [phaseTwirl, pc_phase]
  rw [intervalIntegral.integral_mul_const, pc_int_exp]
  have hp : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  by_cases h : pcSZ x = pcSZ y
  · simp [h, sub_self]; field_simp
  · have : pcSZ x - pcSZ y ≠ 0 := sub_ne_zero.mpr h
    simp [h, this]

lemma pc_sum4 (n : ℤ) (h1 : -2 ≤ n) (h2 : n ≤ 2) (h0 : n ≠ 0) :
    ∑ k : Fin 4, Complex.exp ((n : ℂ) * Complex.I * (((k : ℕ) : ℝ) * Real.pi / 2 : ℝ)) = 0 := by
  set q := Complex.exp ((n : ℂ) * Complex.I * (Real.pi / 2 : ℝ)) with hq
  have hk : ∀ k : ℕ, Complex.exp ((n : ℂ) * Complex.I * (((k : ℕ) : ℝ) * Real.pi / 2 : ℝ)) = q ^ k := by
    intro k
    rw [hq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp only [hk, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hq4 : q ^ 4 = 1 := by
    rw [hq, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I n]; congr 1; push_cast; ring
  have hq1 : q ≠ 1 := by
    intro h
    rw [hq, Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have : (n : ℂ) = 4 * m := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h3 : ((n : ℂ) - 4 * m) * (Real.pi * Complex.I) = 0 := by
        push_cast at hm
        linear_combination 2 * hm
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact sub_eq_zero.mp h4
      · exact absurd h4 (mul_ne_zero hpi Complex.I_ne_zero)
    have : n = 4 * m := by exact_mod_cast this
    omega
  have : (1 - q) * (q ^ 0 + q ^ 1 + q ^ 2 + q ^ (3 : ℕ)) = 0 := by
    have : (1 - q) * (q ^ 0 + q ^ 1 + q ^ 2 + q ^ (3 : ℕ)) = 1 - q ^ 4 := by ring
    rw [this, hq4, sub_self]
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h).symm hq1
  · simpa using h

lemma pc_twirl_discrete (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    phaseTwirl M = (1 / 4 : ℂ) • ∑ k : Fin 4, phaseConjugate (((k : ℕ) : ℝ) * Real.pi / 2) M := by
  ext x y
  rw [pc_twirl, Matrix.smul_apply, Matrix.sum_apply]
  simp only [pc_phase, ← Finset.sum_mul, smul_eq_mul]
  by_cases h : pcSZ x = pcSZ y
  · simp [h, Fin.sum_univ_four]
  · have hr := pcSZ_range x y
    rw [pc_sum4 (pcSZ x - pcSZ y) hr.1 hr.2 (sub_ne_zero.mpr h)]
    simp [h]

lemma pc_angle_mem (k : Fin 4) : (((k : ℕ) : ℝ) * Real.pi / 2) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  have hk : ((k : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  constructor
  · positivity
  · nlinarith [Real.pi_pos]

lemma pc_unitary (θ : ℝ) : (phaseUnitary θ)ᴴ * phaseUnitary θ = 1 := by
  rw [pc_phaseUnitary, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1; funext x
  simp only [Pi.star_apply, star_mul, star_star]
  have a := pcW_norm θ x.1
  have b := pcW_norm' θ x.2
  linear_combination (star (pcW θ x.2) * pcW θ x.2) * a + b

lemma pc_zunit (a : ℝ) : (zRotation a)ᴴ * zRotation a = 1 := by
  have : zRotation a = zRotation (-(-a)) := by rw [neg_neg]
  rw [this, pc_zRot_neg, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1; funext b
  exact pcW_norm _ b

lemma pc_density_conj {n : Type} [Fintype n] [DecidableEq n] (U A : Matrix n n ℂ)
    (hU : Uᴴ * U = 1) (hA : IsDensityMatrix A) : IsDensityMatrix (U * A * Uᴴ) := by
  refine ⟨hA.1.mul_mul_conjTranspose_same U, ?_⟩
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, hA.2]

lemma pc_conj_kron (θ : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    phaseConjugate θ (Matrix.kronecker A B) =
      Matrix.kronecker (zRotation (-θ) * A * (zRotation (-θ))ᴴ)
        (zRotation θ * B * (zRotation θ)ᴴ) := by
  simp only [phaseConjugate, phaseUnitary, Matrix.kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]

lemma pc_conj_sum {q : ℕ} (θ : ℝ) (w : Fin q → ℂ) (X : Fin q → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    phaseConjugate θ (∑ j, w j • X j) = ∑ j, w j • phaseConjugate θ (X j) := by
  simp only [phaseConjugate, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma pc_sep_twirl (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : IsSeparableDensity σ) :
    IsSeparableDensity (phaseTwirl σ) := by
  obtain ⟨q, w, A, B, hw, hsum, hAB, rfl⟩ := hσ
  let e : Fin q × Fin 4 ≃ Fin (q * 4) := finProdFinEquiv
  refine ⟨q * 4, fun i => w (e.symm i).1 / 4,
    fun i => zRotation (-(((e.symm i).2 : ℕ) * Real.pi / 2)) * A (e.symm i).1 *
      (zRotation (-(((e.symm i).2 : ℕ) * Real.pi / 2)))ᴴ,
    fun i => zRotation ((((e.symm i).2 : ℕ) * Real.pi / 2)) * B (e.symm i).1 *
      (zRotation ((((e.symm i).2 : ℕ) * Real.pi / 2)))ᴴ, ?_, ?_, ?_, ?_⟩
  · intro i; exact div_nonneg (hw _) (by norm_num)
  · rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_four]
    have : ∀ x, w x / 4 + w x / 4 + w x / 4 + w x / 4 = w x := by intro x; ring
    simp only [this, hsum]
  · intro i
    exact ⟨pc_density_conj _ _ (pc_zunit _) (hAB _).1, pc_density_conj _ _ (pc_zunit _) (hAB _).2⟩
  · rw [pc_twirl_discrete, ← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type, Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [pc_conj_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pc_conj_kron, smul_smul]
    congr 1
    push_cast; ring

lemma pc_maxrel_le (ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hinv : IsPhaseInvariant ρ) :
    maxRelative ρ (phaseTwirl σ) ≤ maxRelative ρ σ := by
  unfold maxRelative
  apply sInf_le_sInf
  rintro v ⟨l, rfl, hl⟩
  refine ⟨l, rfl, ?_⟩
  have hρ : ρ = (1 / 4 : ℂ) • ∑ k : Fin 4, phaseConjugate (((k : ℕ) : ℝ) * Real.pi / 2) ρ := by
    rw [Finset.sum_congr rfl (fun k _ => hinv _ (pc_angle_mem k))]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  have : ((((2 : ℝ) ^ l : ℝ) : ℂ) • phaseTwirl σ - ρ) =
      (1 / 4 : ℂ) • ∑ k : Fin 4, phaseConjugate (((k : ℕ) : ℝ) * Real.pi / 2)
        ((((2 : ℝ) ^ l : ℝ) : ℂ) • σ - ρ) := by
    conv_lhs => rw [hρ, pc_twirl_discrete]
    simp only [phaseConjugate, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub]
    rw [smul_comm]
  rw [this]
  have h4 : (0 : ℂ) ≤ 1 / 4 := by
    have := Complex.zero_le_real.mpr (by norm_num : (0:ℝ) ≤ 1/4)
    simpa using this
  refine Matrix.PosSemidef.smul ?_ h4
  refine Matrix.posSemidef_sum _ (fun k _ => ?_)
  exact hl.mul_mul_conjTranspose_same _

lemma pc_marginal (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (h : traceRight σ = mixedIdentity (Fin 2)) :
    traceRight (phaseTwirl σ) = mixedIdentity (Fin 2) := by
  rw [← h]
  ext j k
  have hjk := congrFun (congrFun h j) k
  simp only [traceRight, Matrix.of_apply, mixedIdentity, Matrix.smul_apply, Matrix.one_apply] at hjk ⊢
  simp only [pc_twirl, Fin.sum_univ_two]
  fin_cases j <;> fin_cases k <;> simp [pcSZ] at hjk ⊢ <;> simp [hjk]


lemma pr_psd2 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (hM : M.PosSemidef) (i j : n) :
    ‖M i j‖ ^ 2 ≤ (M i i).re * (M j j).re := by
  have hs := hM.submatrix ![i, j]
  have hd := hs.det_nonneg
  rw [Matrix.det_fin_two] at hd
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hd
  have hji : M j i = star (M i j) := by
    have := hM.1.apply j i
    simpa using this.symm
  rw [hji] at hd
  have hre := (Complex.nonneg_iff.mp hd).1
  have hii : (M i i).im = 0 := by
    have := hM.1.apply i i; have := congrArg Complex.im this; simp at this; linarith
  have hjj : (M j j).im = 0 := by
    have := hM.1.apply j j; have := congrArg Complex.im this; simp at this; linarith
  simp only [Complex.sub_re, Complex.mul_re, hii, hjj, Complex.star_def, Complex.conj_re,
    Complex.conj_im] at hre
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  nlinarith

def prPT (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun x y => σ (x.1, y.2) (y.1, x.2)

lemma pr_sep_props (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : IsSeparableDensity σ) :
    σ.PosSemidef ∧ (prPT σ).PosSemidef ∧ σ.trace = 1 := by
  obtain ⟨q, w, A, B, hw, hsum, hAB, rfl⟩ := hσ
  have hw' : ∀ j, (0 : ℂ) ≤ (w j : ℂ) := fun j => Complex.zero_le_real.mpr (hw j)
  refine ⟨?_, ?_, ?_⟩
  · exact Matrix.posSemidef_sum _ (fun j _ => ((hAB j).1.1.kronecker (hAB j).2.1).smul (hw' j))
  · have : prPT (∑ j, (w j : ℂ) • Matrix.kronecker (A j) (B j)) =
        ∑ j, (w j : ℂ) • Matrix.kronecker (A j) (B j)ᵀ := by
      ext x y
      simp [prPT, Matrix.sum_apply, Matrix.kronecker, Matrix.kroneckerMap_apply]
    rw [this]
    exact Matrix.posSemidef_sum _ (fun j _ => ((hAB j).1.1.kronecker (hAB j).2.1.transpose).smul (hw' j))
  · simp only [Matrix.kronecker]
    simp only [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker, (hAB _).1.2, (hAB _).2.2,
      mul_one, smul_eq_mul]
    exact_mod_cast hsum

lemma pr_herm (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (h : σ.PosSemidef) (x y) :
    σ y x = star (σ x y) := by
  have := h.1.apply y x; simpa using this.symm

lemma pr_diag_real (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (h : σ.PosSemidef) (x) :
    σ x x = ((σ x x).re : ℂ) := by
  have := h.1.apply x x
  apply Complex.ext <;> simp
  have := congrArg Complex.im this; simp at this; linarith

lemma pr_zero (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ht : phaseTwirl σ = σ) (x y)
    (h : pcSZ x ≠ pcSZ y) : σ x y = 0 := by
  have := congrFun (congrFun ht x) y
  rw [pc_twirl, if_neg h] at this
  exact this.symm

lemma pr_struct (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hs : IsSeparableDensity σ)
    (ht : phaseTwirl σ = σ) : ∃ p : PhaseParameters, p.Valid ∧ σ = invariantSeparableMatrix p := by
  obtain ⟨hpsd, hpt, htr⟩ := pr_sep_props σ hs
  set z := σ (0, 0) (1, 1) with hz
  let ph : ℝ := if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
  have hph : Complex.exp ((ph : ℂ) * Complex.I) = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
    simp only [ph]
    split_ifs
    · rfl
    · push_cast
      rw [add_mul, Complex.exp_add]
      have : Complex.exp (2 * (Real.pi : ℂ) * Complex.I) = 1 := Complex.exp_two_pi_mul_I
      rw [this, mul_one]
  refine ⟨⟨2 * (σ (0,0) (0,0)).re, 2 * (σ (1,1) (1,1)).re, 2 * (σ (0,1) (0,1)).re,
    2 * (σ (1,0) (1,0)).re, 2 * ‖z‖, ph⟩, ?_, ?_⟩
  · have d : ∀ x, 0 ≤ (σ x x).re := fun x => (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := x))).1
    have h1 := pr_psd2 σ hpsd (0,0) (1,1)
    have h2 := pr_psd2 (prPT σ) hpt (0,1) (1,0)
    simp only [prPT] at h2
    refine ⟨by linarith [d (0,0)], by linarith [d (1,1)], by linarith [d (0,1)], by linarith [d (1,0)],
      by positivity, ?_, ?_, ?_⟩
    · have := congrArg Complex.re htr
      simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two] at this
      linarith
    · simp only [ph]
      have := Complex.neg_pi_lt_arg z
      have := Complex.arg_le_pi z
      split_ifs <;> constructor <;> linarith [Real.pi_pos]
    · simp only
      apply le_min
      · apply Real.le_sqrt_of_sq_le; rw [← hz] at h1; nlinarith
      · apply Real.le_sqrt_of_sq_le; rw [← hz] at h2; nlinarith
  · have hzz : ((2 * ‖z‖ : ℝ) : ℂ) * Complex.exp ((ph : ℂ) * Complex.I) = 2 * z := by
      rw [hph]; push_cast
      rw [mul_assoc, Complex.norm_mul_exp_arg_mul_I]
    have hzz' : ((2 * ‖z‖ : ℝ) : ℂ) * Complex.exp (-((ph : ℂ) * Complex.I)) = 2 * star z := by
      have := congrArg star hzz
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj] at this
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I] at this
      rw [mul_comm] at this
      simpa [mul_neg, star_mul, map_ofNat] using this
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp only [invariantSeparableMatrix] <;> norm_num
    all_goals first
      | (rw [pr_zero σ ht _ _ (by decide)])
      | (rw [pr_diag_real σ hpsd]; simp)
      | (rw [← hz]; push_cast at hzz; linear_combination (-1/2 : ℂ) * hzz)
      | (rw [pr_herm σ hpsd (0,0) (1,1), ← hz]; push_cast at hzz'; linear_combination (-1/2 : ℂ) * hzz')


lemma pr_trace_real {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.PosSemidef) :
    A.trace = ((A.trace.re : ℝ) : ℂ) ∧ 0 ≤ A.trace.re := by
  have h := Complex.nonneg_iff.mp hA.trace_nonneg
  refine ⟨Complex.ext (by simp) (by simp; linarith [h.2]), h.1⟩

lemma pc_density_single (i : Fin 2) : IsDensityMatrix (Matrix.single i i (1 : ℂ)) := by
  refine ⟨?_, by simp⟩
  have : Matrix.single i i (1 : ℂ) = Matrix.vecMulVec (Pi.single i 1) (star (Pi.single i 1)) := by
    ext a b
    rw [Matrix.vecMulVec_apply, Matrix.single_apply]
    simp only [Pi.star_apply, Pi.single_apply]
    split_ifs <;> simp_all
  rw [this]; exact Matrix.posSemidef_vecMulVec_self_star _

def prNorm (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if A.trace.re = 0 then Matrix.single 0 0 1 else ((A.trace.re : ℂ)⁻¹) • A

lemma prNorm_density (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.PosSemidef) : IsDensityMatrix (prNorm A) := by
  unfold prNorm
  split_ifs with h
  · exact pc_density_single 0
  · obtain ⟨ht, hn⟩ := pr_trace_real A hA
    have hpos : 0 < A.trace.re := lt_of_le_of_ne hn (Ne.symm h)
    refine ⟨hA.smul ?_, ?_⟩
    · have : (0:ℝ) ≤ (A.trace.re)⁻¹ := inv_nonneg.mpr hn
      have := Complex.zero_le_real.mpr this
      simpa using this
    · rw [Matrix.trace_smul, smul_eq_mul, ht]
      have : (A.trace.re : ℂ) ≠ 0 := by exact_mod_cast h
      simp [this]

lemma prNorm_eq (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.PosSemidef) :
    A = ((A.trace.re : ℝ) : ℂ) • prNorm A := by
  unfold prNorm
  split_ifs with h
  · have : A.trace = 0 := by rw [(pr_trace_real A hA).1, h]; simp
    rw [(hA.trace_eq_zero_iff).mp this]; simp [h]
  · have : (A.trace.re : ℂ) ≠ 0 := by exact_mod_cast h
    rw [smul_smul, mul_inv_cancel₀ this, one_smul]

lemma pr_sep_of {q : ℕ} (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (c : Fin q → ℝ)
    (hc : ∀ j, 0 ≤ c j) (A B : Fin q → Matrix (Fin 2) (Fin 2) ℂ)
    (hA : ∀ j, (A j).PosSemidef) (hB : ∀ j, (B j).PosSemidef)
    (hX : X = ∑ j, (c j : ℂ) • Matrix.kronecker (A j) (B j)) (htr : X.trace = 1) :
    IsSeparableDensity X := by
  have key : ∀ j, (c j : ℂ) • Matrix.kronecker (A j) (B j) =
      ((c j * (A j).trace.re * (B j).trace.re : ℝ) : ℂ) •
        Matrix.kronecker (prNorm (A j)) (prNorm (B j)) := by
    intro j
    conv_lhs => rw [prNorm_eq (A j) (hA j), prNorm_eq (B j) (hB j)]
    simp only [Matrix.kronecker, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    congr 1; push_cast; ring
  refine ⟨q, fun j => c j * (A j).trace.re * (B j).trace.re, fun j => prNorm (A j),
    fun j => prNorm (B j), ?_, ?_, fun j => ⟨prNorm_density _ (hA j), prNorm_density _ (hB j)⟩, ?_⟩
  · intro j
    exact mul_nonneg (mul_nonneg (hc j) (pr_trace_real _ (hA j)).2) (pr_trace_real _ (hB j)).2
  · have h1 := congrArg Complex.re htr
    rw [hX] at h1
    simp only [Matrix.kronecker] at h1
    simp only [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker, smul_eq_mul,
      Complex.re_sum] at h1
    rw [Complex.one_re] at h1
    rw [← h1]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [(pr_trace_real _ (hA j)).1, (pr_trace_real _ (hB j)).1]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  · rw [hX]; exact Finset.sum_congr rfl (fun j _ => key j)

lemma pr_ism_sep (p : PhaseParameters) (hp : p.Valid) :
    IsSeparableDensity (invariantSeparableMatrix p) := by
  obtain ⟨ha, hb, hg, hd, hx, hsum, -, hmin⟩ := hp
  set r := Real.sqrt p.alpha
  set g := Real.sqrt p.gamma
  set E := Complex.exp ((p.phi : ℂ) * Complex.I)
  have hE : star E * E = 1 := by
    simp only [E, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  have hr2 : r ^ 2 = p.alpha := Real.sq_sqrt ha
  have hg2 : g ^ 2 = p.gamma := Real.sq_sqrt hg
  set cc := p.xi / (r * g)
  set U : Fin 2 → ℂ := ![1, (cc : ℂ) * star E]
  set V : Fin 2 → ℂ := ![(r : ℂ), (g : ℂ)]
  set P := Matrix.kronecker (Matrix.vecMulVec U (star U)) (Matrix.vecMulVec V (star V))
  set aθ : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
    zRotation (-(((k : ℕ) : ℝ) * Real.pi / 2)) * Matrix.vecMulVec U (star U) *
      (zRotation (-(((k : ℕ) : ℝ) * Real.pi / 2)))ᴴ
  set bθ : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
    zRotation ((((k : ℕ) : ℝ) * Real.pi / 2)) * Matrix.vecMulVec V (star V) *
      (zRotation ((((k : ℕ) : ℝ) * Real.pi / 2)))ᴴ
  set A : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![aθ 0, aθ 1, aθ 2, aθ 3, Matrix.single 1 1 1, Matrix.single 1 1 1]
  set B : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![bθ 0, bθ 1, bθ 2, bθ 3, Matrix.single 0 0 1, Matrix.single 1 1 1]
  set c : Fin 6 → ℝ := ![1/8, 1/8, 1/8, 1/8, (p.delta - p.xi ^ 2 / p.gamma) / 2,
    (p.beta - p.xi ^ 2 / p.alpha) / 2]
  have hxi1 : p.xi ^ 2 ≤ p.alpha * p.beta := by
    have := le_trans hmin (min_le_left _ _)
    calc p.xi ^ 2 ≤ (Real.sqrt (p.alpha * p.beta)) ^ 2 := by gcongr
      _ = _ := Real.sq_sqrt (mul_nonneg ha hb)
  have hxi2 : p.xi ^ 2 ≤ p.gamma * p.delta := by
    have := le_trans hmin (min_le_right _ _)
    calc p.xi ^ 2 ≤ (Real.sqrt (p.gamma * p.delta)) ^ 2 := by gcongr
      _ = _ := Real.sq_sqrt (mul_nonneg hg hd)
  have hT : ∑ k : Fin 4, ((1/8 : ℝ) : ℂ) • Matrix.kronecker (aθ k) (bθ k) =
      (1/2 : ℂ) • phaseTwirl P := by
    rw [pc_twirl_discrete, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [aθ, bθ, P, pc_conj_kron]
    congr 1; norm_num
  have hr2c : (r : ℂ) * r = p.alpha := by
    have : r * r = p.alpha := by rw [← sq]; exact hr2
    exact_mod_cast this
  have hg2c : (g : ℂ) * g = p.gamma := by
    have : g * g = p.gamma := by rw [← sq]; exact hg2
    exact_mod_cast this
  have hxi0 : r * g = 0 → p.xi = 0 := by
    intro h
    rcases mul_eq_zero.mp h with h | h
    · have : p.alpha = 0 := by rw [← hr2, h]; ring
      have : p.xi ^ 2 ≤ 0 := by nlinarith
      nlinarith
    · have : p.gamma = 0 := by rw [← hg2, h]; ring
      have : p.xi ^ 2 ≤ 0 := by nlinarith
      nlinarith
  have hcrg : (cc : ℂ) * ((r : ℂ) * g) = p.xi := by
    have : cc * (r * g) = p.xi := by
      by_cases h : r * g = 0
      · rw [h, hxi0 h]; simp
      · simp only [cc]; exact div_mul_cancel₀ _ h
    exact_mod_cast this
  have hcr2 : (cc : ℂ) ^ 2 * ((r : ℂ) * r) = (p.xi : ℂ) ^ 2 / p.gamma := by
    have : cc ^ 2 * (r * r) = p.xi ^ 2 / p.gamma := by
      by_cases h : r * g = 0
      · simp [cc, h, hxi0 h]
      · have hr : r ≠ 0 := left_ne_zero_of_mul h
        have hg' : g ≠ 0 := right_ne_zero_of_mul h
        simp only [cc]; rw [← hg2]; field_simp
    exact_mod_cast this
  have hcg2 : (cc : ℂ) ^ 2 * ((g : ℂ) * g) = (p.xi : ℂ) ^ 2 / p.alpha := by
    have : cc ^ 2 * (g * g) = p.xi ^ 2 / p.alpha := by
      by_cases h : r * g = 0
      · simp [cc, h, hxi0 h]
      · have hr : r ≠ 0 := left_ne_zero_of_mul h
        have hg' : g ≠ 0 := right_ne_zero_of_mul h
        simp only [cc]; rw [← hr2]; field_simp
    exact_mod_cast this
  have hEc : Complex.exp (-((p.phi : ℂ) * Complex.I)) = starRingEnd ℂ E := by
    simp only [E, ← Complex.exp_conj]; congr 1; simp
  have htw : ∀ x y, phaseTwirl P x y = if pcSZ x = pcSZ y then P x y else 0 := pc_twirl P
  apply pr_sep_of _ c ?_ A B ?_ ?_ ?_ ?_
  · intro j
    fin_cases j <;> simp [c]
    · rcases hg.eq_or_lt with h | h
      · rw [← h]; simp; positivity
      · have : p.xi ^ 2 / p.gamma ≤ p.delta := by rw [div_le_iff₀ h]; linarith
        linarith
    · rcases ha.eq_or_lt with h | h
      · rw [← h]; simp; positivity
      · have : p.xi ^ 2 / p.alpha ≤ p.beta := by rw [div_le_iff₀ h]; linarith
        linarith
  · have hU := Matrix.posSemidef_vecMulVec_self_star U
    have h1 := (pc_density_single (1 : Fin 2)).1
    intro j
    fin_cases j
    · exact hU.mul_mul_conjTranspose_same (zRotation _)
    · exact hU.mul_mul_conjTranspose_same (zRotation _)
    · exact hU.mul_mul_conjTranspose_same (zRotation _)
    · exact hU.mul_mul_conjTranspose_same (zRotation _)
    · exact h1
    · exact h1
  · have hV := Matrix.posSemidef_vecMulVec_self_star V
    have h0 := (pc_density_single (0 : Fin 2)).1
    have h1 := (pc_density_single (1 : Fin 2)).1
    intro j
    fin_cases j
    · exact hV.mul_mul_conjTranspose_same (zRotation _)
    · exact hV.mul_mul_conjTranspose_same (zRotation _)
    · exact hV.mul_mul_conjTranspose_same (zRotation _)
    · exact hV.mul_mul_conjTranspose_same (zRotation _)
    · exact h0
    · exact h1
  · rw [Fin.sum_univ_six]
    have h4 := hT
    rw [Fin.sum_univ_four] at h4
    simp only [A, B, c, Matrix.cons_val]
    rw [show ∀ a b c d e f : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      a + b + c + d + e + f = (a + b + c + d) + e + f from fun _ _ _ _ _ _ => rfl]
    rw [h4]
    ext x y
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, htw]
    obtain ⟨a, b⟩ := x
    obtain ⟨a', b'⟩ := y
    have hP : ∀ a b a' b', P (a, b) (a', b') = U a * star (U a') * (V b * star (V b')) := by
      intro a b a' b'
      simp only [P, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hE' : (starRingEnd ℂ) E * E = 1 := hE
    fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
      simp [pcSZ, hP, U, V, invariantSeparableMatrix, Matrix.single_apply]
    · linear_combination -hr2c
    · rw [show Complex.exp (↑p.phi * Complex.I) = E from rfl]
      linear_combination (-E) * hcrg
    · linear_combination -hg2c
    · linear_combination (-(1/2) * (cc : ℂ)^2 * ((r : ℂ) * r)) * hE' - (1/2 : ℂ) * hcr2
    · rw [hEc]
      linear_combination (-(starRingEnd ℂ E)) * hcrg
    · linear_combination (-(1/2) * (cc : ℂ)^2 * ((g : ℂ) * g)) * hE' - (1/2 : ℂ) * hcg2
  · simp [Matrix.trace, Fintype.sum_prod_type, invariantSeparableMatrix]
    have hsumc : (p.alpha : ℂ) + p.beta + p.gamma + p.delta = 2 := by exact_mod_cast hsum
    linear_combination (1/2 : ℂ) * hsumc

lemma pr_marg_iff (p : PhaseParameters) :
    traceRight (invariantSeparableMatrix p) = mixedIdentity (Fin 2) ↔ p.FixedMarginal := by
  constructor
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    simp [traceRight, mixedIdentity, invariantSeparableMatrix, Fin.sum_univ_two] at h0 h1
    have e0 : (p.alpha : ℂ) + p.gamma = 1 := by linear_combination 2 * h0
    have e1 : (p.delta : ℂ) + p.beta = 1 := by linear_combination 2 * h1
    have e0' : p.alpha + p.gamma = 1 := by exact_mod_cast e0
    have e1' : p.delta + p.beta = 1 := by exact_mod_cast e1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [traceRight, mixedIdentity, invariantSeparableMatrix, Fin.sum_univ_two, h1, h2] <;> ring

lemma pr_ism_twirl (p : PhaseParameters) :
    phaseTwirl (invariantSeparableMatrix p) = invariantSeparableMatrix p := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [pc_twirl]
  split_ifs with h
  · rfl
  · fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
      simp [pcSZ, invariantSeparableMatrix] at h ⊢

lemma pr_twirl_idem (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    phaseTwirl (phaseTwirl M) = phaseTwirl M := by
  ext x y
  rw [pc_twirl, pc_twirl]
  split_ifs <;> rfl

theorem solution (rho : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hrho : IsDensityMatrix rho) (hinv : IsPhaseInvariant rho) :
    (∀ fixed : Bool, comparisonMinimum rho fixed =
      sInf {v : EReal | ∃ p : PhaseParameters, p.Valid ∧
        (fixed = true → p.FixedMarginal) ∧ v = maxRelative rho (invariantSeparableMatrix p)}) ∧
    (∀ sigma : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (IsSeparableDensity sigma ∧ phaseTwirl sigma = sigma) ↔
        ∃ p : PhaseParameters, p.Valid ∧ sigma = invariantSeparableMatrix p) ∧
    (∀ p : PhaseParameters, p.Valid →
      (traceRight (invariantSeparableMatrix p) = mixedIdentity (Fin 2) ↔ p.FixedMarginal)) := by
  refine ⟨?_, ?_, fun p _ => pr_marg_iff p⟩
  · intro fixed
    apply le_antisymm
    · apply sInf_le_sInf
      rintro v ⟨p, hp, hf, rfl⟩
      exact ⟨_, ⟨pr_ism_sep p hp, fun h => (pr_marg_iff p).mpr (hf h)⟩, rfl⟩
    · apply le_sInf
      rintro v ⟨σ, ⟨hsep, hmarg⟩, rfl⟩
      obtain ⟨p, hp, hpe⟩ := pr_struct (phaseTwirl σ) (pc_sep_twirl σ hsep) (pr_twirl_idem σ)
      have hf : fixed = true → p.FixedMarginal := fun h =>
        (pr_marg_iff p).mp (hpe ▸ pc_marginal σ (hmarg h))
      calc _ ≤ maxRelative rho (invariantSeparableMatrix p) := by
            apply sInf_le; exact ⟨p, hp, hf, rfl⟩
        _ = maxRelative rho (phaseTwirl σ) := by rw [hpe]
        _ ≤ maxRelative rho σ := pc_maxrel_le rho σ hinv
  · intro σ
    constructor
    · rintro ⟨hs, ht⟩; exact pr_struct σ hs ht
    · rintro ⟨p, hp, rfl⟩; exact ⟨pr_ism_sep p hp, pr_ism_twirl p⟩
