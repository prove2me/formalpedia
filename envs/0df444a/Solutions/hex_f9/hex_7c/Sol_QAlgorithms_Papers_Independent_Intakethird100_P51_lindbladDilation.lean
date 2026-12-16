-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.lindbladDilation
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T22:25:29.941391+00:00
-- url     : https://prove2.me/submissions/71f8b79e-e8c4-416a-ba02-bdb28568d3a5

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
noncomputable section
open Matrix QAlgorithms
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator MatrixOrder Kronecker
open QAlgorithms.Papers.Independent.Intakethird100.P51
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Information100.P56 (entropy holevo IsLaw)
open QAlgorithms.Papers.Independent.Information100.P27 (average shannon)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy marginalAB channelAdjoint IsSupported)
open QAlgorithms.Papers.Independent.Dependency50.P35 (marginalAC)
open QAlgorithms.Papers.Independent.Gap48.P19 (shannonNats)
open QAlgorithms.Papers.Independent.Gap48.P33 (measurementInformation)
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

variable {B C : Type} [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]

-- A rectangular intertwiner also intertwines finite functional calculus.
private lemma transport {X : Mat B} {Y : Mat C} (hx : X.IsHermitian)
    (hy : Y.IsHermitian) (U : Matrix B C ℂ) (h : X * U = U * Y) (f : ℝ → ℝ) :
    cfc f X * U = U * cfc f Y := by
  let V : Mat B := hx.eigenvectorUnitary
  let W : Mat C := hy.eigenvectorUnitary
  have vl : Vᴴ * V = 1 := Unitary.coe_star_mul_self hx.eigenvectorUnitary
  have vr : V * Vᴴ = 1 := Unitary.coe_mul_star_self hx.eigenvectorUnitary
  have wl : Wᴴ * W = 1 := Unitary.coe_star_mul_self hy.eigenvectorUnitary
  have wr : W * Wᴴ = 1 := Unitary.coe_mul_star_self hy.eigenvectorUnitary
  let D := Vᴴ * U * W
  have e : U = V * D * Wᴴ := by
    unfold D
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, vr, Matrix.one_mul, Matrix.mul_assoc, wr, Matrix.mul_one]
  have q : diagonal (fun i => (hx.eigenvalues i : ℂ)) * D =
      D * diagonal (fun j => (hy.eigenvalues j : ℂ)) := by
    have a : Vᴴ * X = diagonal (fun i => (hx.eigenvalues i : ℂ)) * Vᴴ := by
      have z : X = V * diagonal (fun i => (hx.eigenvalues i : ℂ)) * Vᴴ := hx.spectral_theorem
      conv => lhs; rhs; rw [z]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, vl, Matrix.one_mul]
    have b : Y * W = W * diagonal (fun j => (hy.eigenvalues j : ℂ)) := by
      have z : Y = W * diagonal (fun j => (hy.eigenvalues j : ℂ)) * Wᴴ := hy.spectral_theorem
      conv => lhs; lhs; rw [z]
      rw [Matrix.mul_assoc, wl, Matrix.mul_one]
    unfold D
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a, Matrix.mul_assoc Vᴴ X U, h]
    simp only [Matrix.mul_assoc, b]
  have qf : diagonal (fun i => (f (hx.eigenvalues i) : ℂ)) * D =
      D * diagonal (fun j => (f (hy.eigenvalues j) : ℂ)) := by
    ext i j
    have eq := congrArg (fun Z : Matrix B C ℂ => Z i j) q
    simp only [diagonal_mul, mul_diagonal] at eq ⊢
    by_cases n : D i j = 0
    · simp [n]
    rw [mul_comm] at eq
    rw [Complex.ofReal_injective (mul_left_cancel₀ n eq), mul_comm]
  have fx : cfc f X = V * diagonal (fun i => (f (hx.eigenvalues i) : ℂ)) * Vᴴ := by
    rw [hx.cfc_eq]; rfl
  have fy : cfc f Y = W * diagonal (fun j => (f (hy.eigenvalues j) : ℂ)) * Wᴴ := by
    rw [hy.cfc_eq]; rfl
  rw [fx, fy, e]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V, vl, Matrix.one_mul, ← Matrix.mul_assoc Wᴴ W, wl,
    Matrix.one_mul, ← Matrix.mul_assoc (diagonal _) D, qf, Matrix.mul_assoc]
private lemma xlog {X : Mat B} (h : X.PosSemidef) :
    cfc (fun x : ℝ => x * Real.log x) X = X * CFC.log X := by
  unfold CFC.log
  rw [h.1.cfc_eq, h.1.cfc_eq]
  conv => rhs; lhs; rw [h.1.spectral_theorem]
  simp only [Matrix.IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
  congr 2
  ext i
  simp

variable {A K : Type} [Fintype A] [Fintype K] [DecidableEq A]

private lemma kiso {F : K → Matrix B A ℂ} (hf : IsKrausFamily F) :
    (krausV F)ᴴ * krausV F = 1 := by
  unfold IsKrausFamily at hf
  rw [← hf]
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply,krausV]
  rw [Finset.sum_comm]

private lemma ktrace (F : K → Matrix B A ℂ) (X : Mat A) :
    traceRight (krausV F * X * (krausV F)ᴴ) = krausApply F X := by
  ext i j
  simp [traceRight,krausV,krausApply,Matrix.sum_apply,Matrix.mul_apply]

private lemma reflect {J V : Matrix B A ℂ} (a : Jᴴ * J = 1) (b : Vᴴ * V = 1)
    (c : Jᴴ * V = 0) : ∃ U : Mat B, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ U * J = V := by
  have d : Vᴴ * J = 0 := by simpa using congrArg conjTranspose c
  let D := J - V
  let U := 1 - D * Dᴴ
  have e : Dᴴ * D = 1 + 1 := by
    simp [D,conjTranspose_sub, Matrix.sub_mul,Matrix.mul_sub,a,b,c,d]
  have h : Uᴴ = U := by simp [U]
  have sq : U * U = 1 := by
    have m : D * Dᴴ * (D * Dᴴ) = D * Dᴴ + D * Dᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ, e, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add]
    unfold U
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,m]
    abel
  refine ⟨U,by rwa [h],by rwa [h],?_⟩
  unfold U
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,
    show Dᴴ * J = 1 by rw [show D = J - V from rfl,conjTranspose_sub,Matrix.sub_mul,a,d,sub_zero],
    Matrix.mul_one]
  exact sub_sub_cancel _ _

private lemma iso_ent {V : Matrix B A ℂ} (v : Vᴴ * V = 1) {X : Mat A} (h : X.PosSemidef) :
    entropy (V * X * Vᴴ) = entropy X := by
  have a := h.mul_mul_conjTranspose_same V
  have e : (V * X * Vᴴ) * V = V * X := by rw [Matrix.mul_assoc,v,Matrix.mul_one]
  have k := transport a.1 h.1 V e Real.log
  rw [entropy,entropy,xlog a,xlog h]
  unfold CFC.log
  rw [trace_mul_comm (_ * Vᴴ),← Matrix.mul_assoc,← Matrix.mul_assoc,k,trace_mul_comm _ Vᴴ,
    ← Matrix.mul_assoc,← Matrix.mul_assoc, v,Matrix.one_mul, trace_mul_comm]

private lemma iso_eig {V : Matrix B A ℂ} (v : Vᴴ * V = 1) (X : Mat A) (z : ℂ) (hz : z ≠ 0) :
    Module.finrank ℂ (Module.End.eigenspace (V * X * Vᴴ).mulVecLin z) =
    Module.finrank ℂ (Module.End.eigenspace X.mulVecLin z) := by
  let Y := V * X * Vᴴ
  have l : Vᴴ * Y = X * Vᴴ := by
    unfold Y
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,v,Matrix.one_mul]
  have r : Y * V = V * X := by
    unfold Y
    rw [Matrix.mul_assoc,v,Matrix.mul_one]
  let E := Module.End.eigenspace X.mulVecLin z
  let F := Module.End.eigenspace Y.mulVecLin z
  have toE (w : F) : Vᴴ *ᵥ w.val ∈ E := by
    have e : Y *ᵥ w.val = z • w.val := Module.End.mem_eigenspace_iff.mp w.property
    apply Module.End.mem_eigenspace_iff.mpr
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,← l,← Matrix.mulVec_mulVec,e, Matrix.mulVec_smul]
  have toF (w : E) : V *ᵥ w.val ∈ F := by
    have e : X *ᵥ w.val = z • w.val := Module.End.mem_eigenspace_iff.mp w.property
    apply Module.End.mem_eigenspace_iff.mpr
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,r,← Matrix.mulVec_mulVec,e,Matrix.mulVec_smul]
  let f : F ≃ₗ[ℂ] E := {
    toFun := fun w => ⟨_,toE w⟩
    invFun := fun w => ⟨_,toF w⟩
    map_add' := fun u w => Subtype.ext (Matrix.mulVec_add _ _ _)
    map_smul' := fun c w => Subtype.ext (Matrix.mulVec_smul _ _ _)
    left_inv := by
      intro w
      have e : Y *ᵥ w.val = z • w.val := Module.End.mem_eigenspace_iff.mp w.property
      apply Subtype.ext
      change V *ᵥ Vᴴ *ᵥ w.val = w.val
      apply smul_right_injective _ hz
      change z • (V *ᵥ Vᴴ *ᵥ w.val) = z • w.val
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← e, Matrix.mulVec_mulVec _ Vᴴ Y, l,
        Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    right_inv := by
      intro w
      apply Subtype.ext
      change Vᴴ *ᵥ V *ᵥ w.val = w.val
      rw [Matrix.mulVec_mulVec,v,Matrix.one_mulVec] }
  exact f.finrank_eq

theorem solution {A B K : Type}
    [Fintype A] [Fintype B] [Fintype K]
    [DecidableEq A] [DecidableEq B] [DecidableEq K]
    [Nonempty A] [Nonempty B] [Nonempty K] :
    (∀ Phi : Superop A A, IsChannel Phi →
      ∃ m : ℕ, 0 < m ∧ ∃ beta : EuclideanSpace ℂ (Fin m), ‖beta‖ = 1 ∧
        ∃ U : Mat (A × Fin m), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
          ∀ X : Mat A, Phi X = traceRight (U * Matrix.kronecker X (pureDensity beta) * Uᴴ)) ∧
    (∀ F : K → Matrix B A ℂ, IsKrausFamily F →
      (krausV F)ᴴ * krausV F = 1 ∧
      (∀ X : Mat A, traceRight (krausV F * X * (krausV F)ᴴ) = krausApply F X) ∧
      (∀ rho : Mat A, IsDensityMatrix rho →
        entropy (krausV F * rho * (krausV F)ᴴ) = entropy rho ∧
        ∀ z : ℂ, z ≠ 0 →
          Module.finrank ℂ (Module.End.eigenspace (krausV F * rho * (krausV F)ᴴ).mulVecLin z) =
          Module.finrank ℂ (Module.End.eigenspace rho.mulVecLin z))) := by
  constructor
  · rintro Phi ⟨m,E,he,hphi⟩
    let beta : EuclideanSpace ℂ (Fin (m+1)) := WithLp.toLp 2 (fun i => if i = 0 then 1 else 0)
    let G : Fin (m+1) → Mat A := Fin.cases 0 E
    let H : Fin (m+1) → Mat A := fun i => if i = 0 then 1 else 0
    have g : IsKrausFamily G := by
      unfold IsKrausFamily at *
      simpa [G,Fin.sum_univ_succ] using he
    have k : IsKrausFamily H := by
      unfold IsKrausFamily
      simp [H,Fin.sum_univ_succ]
    have c : (krausV H)ᴴ * krausV G = 0 := by
      ext i j
      simp [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,krausV,H,G]
    obtain ⟨U,a,b,u⟩ := reflect (kiso k) (kiso g) c
    refine ⟨m+1,Nat.succ_pos _,beta,?_,U,a,b,fun X => ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp [beta,Fin.sum_univ_succ]
    have eq : Matrix.kronecker X (pureDensity beta) = krausV H * X * (krausV H)ᴴ := by
      ext ⟨i,j⟩ ⟨p,q⟩
      by_cases e : j = 0 <;> by_cases f : q = 0 <;>
        simp [Matrix.kronecker, pureDensity,beta,krausV,H,Matrix.mul_apply,Matrix.one_apply,e,f]
    rw [eq,← Matrix.mul_assoc,← Matrix.mul_assoc,u,Matrix.mul_assoc,← conjTranspose_mul,u,ktrace,hphi]
    simp [G,krausApply,Fin.sum_univ_succ]
  exact fun F h => ⟨kiso h,ktrace F,fun rho hr => ⟨iso_ent (kiso h) hr.1,iso_eig (kiso h) rho⟩⟩

end
