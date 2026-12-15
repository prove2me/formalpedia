-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P20.phase_covariance
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:52:45.224407+00:00
-- url     : https://prove2.me/submissions/861eb27f-10ed-4bef-b506-62fc4b3e9f0f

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

lemma pc_linear (N : Superop (Fin 2) (Fin 2)) (hN : IsChannel N) :
    ∃ L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ, ∀ X, N X = L X := by
  obtain ⟨m, E, -, hE⟩ := hN
  refine ⟨{ toFun := fun X => krausApply E X, map_add' := ?_, map_smul' := ?_ }, fun X => hE X⟩
  · intro X Y
    simp [krausApply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  · intro c X
    simp [krausApply, Finset.smul_sum]

def pcV (v : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • Matrix.vecMulVec v (star v)

lemma pcV_psd (v : Fin 2 → ℂ) : (pcV v).PosSemidef := by
  unfold pcV
  have h : (0:ℝ) ≤ 1/2 := by norm_num
  have h' : (0:ℂ) ≤ 1/2 := by
    have := Complex.zero_le_real.mpr h
    simpa using this
  exact (Matrix.posSemidef_vecMulVec_self_star v).smul h'

lemma pc_density_single (i : Fin 2) : IsDensityMatrix (Matrix.single i i (1 : ℂ)) := by
  refine ⟨?_, by simp⟩
  have : Matrix.single i i (1 : ℂ) = Matrix.vecMulVec (Pi.single i 1) (star (Pi.single i 1)) := by
    ext a b
    rw [Matrix.vecMulVec_apply, Matrix.single_apply]
    simp only [Pi.star_apply, Pi.single_apply]
    split_ifs <;> simp_all
  rw [this]; exact Matrix.posSemidef_vecMulVec_self_star _

lemma pc_density_plus : IsDensityMatrix (pcV ![1, 1]) := by
  refine ⟨pcV_psd _, ?_⟩
  simp only [pcV, Matrix.trace, Fin.sum_univ_two, Matrix.diag, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply]
  simp [Complex.conj_I]
  norm_num

lemma pc_density_plusI : IsDensityMatrix (pcV ![1, Complex.I]) := by
  refine ⟨pcV_psd _, ?_⟩
  simp only [pcV, Matrix.trace, Fin.sum_univ_two, Matrix.diag, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply]
  simp [Complex.conj_I]
  norm_num

lemma pcV_plus : pcV ![1, 1] = !![1/2, 1/2; 1/2, 1/2] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [pcV, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply] <;> simp

lemma pcV_plusI : pcV ![1, Complex.I] = !![1/2, -Complex.I/2; Complex.I/2, 1/2] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [pcV, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply] <;> simp <;> ring

lemma pc_decomp (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X = (X 0 0 - (X 0 1 + X 1 0) / 2 - Complex.I * (X 0 1 - X 1 0) / 2) • Matrix.single 0 0 1 +
      (X 1 1 - (X 0 1 + X 1 0) / 2 - Complex.I * (X 0 1 - X 1 0) / 2) • Matrix.single 1 1 1 +
      (X 0 1 + X 1 0) • pcV ![1, 1] + (Complex.I * (X 0 1 - X 1 0)) • pcV ![1, Complex.I] := by
  rw [pcV_plus, pcV_plusI]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.single_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> try ring

lemma pc_cov_all (N : Superop (Fin 2) (Fin 2)) (hN : IsChannel N) (hc : IsPhaseCovariant N)
    (θ : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    N (zRotation (-2 * θ) * X * (zRotation (-2 * θ))ᴴ) =
      zRotation (-2 * θ) * N X * (zRotation (-2 * θ))ᴴ := by
  obtain ⟨L, hL⟩ := pc_linear N hN
  set Z := zRotation (-2 * θ)
  let G : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun X => L (Z * X * Zᴴ) - Z * L X * Zᴴ
      map_add' := by
        intro X Y
        simp only [Matrix.mul_add, Matrix.add_mul, map_add]; abel
      map_smul' := by
        intro c X
        simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply, smul_sub] }
  have hG : ∀ ρ, IsDensityMatrix ρ → G ρ = 0 := by
    intro ρ hρ
    show L (Z * ρ * Zᴴ) - Z * L ρ * Zᴴ = 0
    rw [← hL, ← hL, hc θ ρ hρ, sub_self]
  have : G X = 0 := by
    rw [pc_decomp X]
    simp only [map_add, map_smul, hG _ (pc_density_single _), hG _ pc_density_plus,
      hG _ pc_density_plusI, smul_zero, add_zero]
  have h2 : L (Z * X * Zᴴ) - Z * L X * Zᴴ = 0 := this
  rw [hL, hL]; exact sub_eq_zero.mp h2

lemma pc_invariant_all (N : Superop (Fin 2) (Fin 2)) (hN : IsChannel N) (hc : IsPhaseCovariant N)
    (θ : ℝ) : phaseConjugate θ (choiState N) = choiState N := by
  obtain ⟨L, hL⟩ := pc_linear N hN
  ext x y
  rw [pc_phaseConjugate]
  have hcov := pc_cov_all N hN hc (θ / 2) (Matrix.single x.1 y.1 1)
  have e : -2 * (θ / 2) = -θ := by ring
  rw [e, pc_zRot_neg, Matrix.diagonal_conjTranspose] at hcov
  have hsm : Matrix.diagonal (pcW θ) * Matrix.single x.1 y.1 (1 : ℂ) * Matrix.diagonal (star (pcW θ)) =
      (pcW θ x.1 * star (pcW θ y.1)) • Matrix.single x.1 y.1 (1 : ℂ) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hi : x.1 = i <;> by_cases hj : y.1 = j <;> simp [Matrix.single_apply, hi, hj]
    all_goals (subst hi; subst hj; ring)
  rw [hsm, hL, hL, map_smul, ← hL] at hcov
  have hent := congrFun (congrFun hcov x.2) y.2
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
  simp only [Matrix.smul_apply, smul_eq_mul, Pi.star_apply] at hent
  simp only [choiState, QAlgorithms.Papers.Independent.Information100.P34.choi, Matrix.smul_apply,
    smul_eq_mul]
  set A := N (Matrix.single x.1 y.1 1) x.2 y.2
  have n1 := pcW_norm θ x.2
  have n2 := pcW_norm' θ y.2
  rw [star_mul, star_star]
  linear_combination (((Fintype.card (Fin 2) : ℂ))⁻¹ * (star (pcW θ x.2) * pcW θ y.2)) * hent +
    (((Fintype.card (Fin 2) : ℂ))⁻¹ * A * (pcW θ y.2 * star (pcW θ y.2))) * n1 +
    (((Fintype.card (Fin 2) : ℂ))⁻¹ * A) * n2

theorem solution (N : Superop (Fin 2) (Fin 2))
    (hN : IsChannel N) (hc : IsPhaseCovariant N) :
    IsPhaseInvariant (choiState N) ∧ phaseTwirl (choiState N) = choiState N := by
  refine ⟨fun θ _ => pc_invariant_all N hN hc θ, ?_⟩
  ext x y
  simp only [phaseTwirl]
  have : (fun θ => phaseConjugate θ (choiState N) x y) = fun _ => choiState N x y := by
    funext θ; rw [pc_invariant_all N hN hc θ]
  rw [this, intervalIntegral.integral_const]
  have hp : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  simp only [sub_zero, Complex.real_smul]
  field_simp
