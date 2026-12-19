-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P45.helstrom
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T22:28:23.417555+00:00
-- url     : https://prove2.me/submissions/76cef4fa-8a36-4286-af13-bf77f9043b4f

import Definitions.hex_85.hex_8e.Def_QAlgorithms_Papers_Independent_Intakenext100_P45
noncomputable section
open QAlgorithms Matrix
open QAlgorithms.Papers.Independent.Information100.P07
  (operatorRange projection support positivePart positiveProjection IsProjection)
open scoped Matrix ComplexOrder ComplexConjugate MatrixOrder
namespace BinaryTest
set_option maxHeartbeats 1000000
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Mat (I : Type) := Matrix I I ℂ
lemma mult (X Y : Mat I) (z : EuclideanSpace ℂ I) :
    toEuclideanLin (X*Y) z = toEuclideanLin X (toEuclideanLin Y z) := by
  simp only [toEuclideanLin_apply,mulVec_mulVec]
lemma action (A : Mat I) (x : EuclideanSpace ℂ I) :
    toEuclideanLin (support A) x = (operatorRange A).starProjection x := by
  simp [support,projection]
lemma props (A : Mat I) : IsProjection (support A) ∧ IsEffect (support A) ∧ support A * A = A := by
  have h : (support A)ᴴ = support A := by
    apply toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_inner_right,action,action,
      Submodule.inner_starProjection_left_eq_right]
  have e : support A * support A = support A := by
    apply toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    rw [mult,action,action]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  refine ⟨⟨h,e⟩,⟨?_,?_⟩,?_⟩
  · simpa only [h,e] using posSemidef_conjTranspose_mul_self (support A)
  · have p := posSemidef_conjTranspose_mul_self (1-support A)
    rwa [conjTranspose_sub,conjTranspose_one,h,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
      Matrix.mul_one,e,sub_self,sub_zero] at p
  · apply toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    rw [mult,action]
    exact Submodule.starProjection_eq_self_iff.mpr ⟨x,rfl⟩
lemma orth (A B : Mat I) (ha : A.PosSemidef) (hb : B.PosSemidef) (e : A*B = 0) :
    support A * B = 0 := by
  have h : B*A = 0 := by
    simpa only [conjTranspose_mul,ha.isHermitian.eq,hb.isHermitian.eq,conjTranspose_zero]
      using congrArg Matrix.conjTranspose e
  have l : B * support A = 0 := by
    apply toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    rw [mult,action]
    obtain ⟨y,hy⟩ := (operatorRange A).starProjection_apply_mem x
    rw [← hy,← mult,h]
    simp
  simpa only [conjTranspose_mul,(props A).1.1.eq,hb.isHermitian.eq,conjTranspose_zero]
    using congrArg Matrix.conjTranspose l
lemma posTrace {A B : Mat I} (a : A.PosSemidef) (b : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let U : Mat I := a.isHermitian.eigenvectorUnitary
  let d := a.isHermitian.eigenvalues
  have eq : A = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
    refine a.isHermitian.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  rw [eq, Matrix.mul_assoc _ Uᴴ B, trace_mul_cycle, Matrix.mul_assoc Uᴴ,
    ← Matrix.mul_assoc Uᴴ B]
  have p := b.conjTranspose_mul_mul_same U
  rw [Matrix.trace,Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [diag_apply,mul_diagonal]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonneg (Complex.nonneg_iff.mp (show 0 ≤ (Uᴴ * B * U) i i from p.diag_nonneg)).1 (a.eigenvalues_nonneg i)

lemma diagProd (U : Mat I) (hu : Uᴴ * U = 1) (f g : I → ℂ) :
    U * diagonal f * Uᴴ * (U * diagonal g * Uᴴ) =
      U * diagonal (fun i => f i * g i) * Uᴴ := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ,hu,Matrix.mul_one,
      Matrix.mul_assoc U,diagonal_mul_diagonal]

lemma splitD (D : Mat I) (h : D.IsHermitian) :
    ∃ B : Mat I, (positivePart D).PosSemidef ∧ B.PosSemidef ∧ D = positivePart D - B ∧
      positivePart D * B = 0 := by
  let U : Mat I := h.eigenvectorUnitary
  let d := h.eigenvalues
  let p := fun i => (max (d i) 0 : ℝ)
  let q := fun i => (max (-d i) 0 : ℝ)
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have a : positivePart D = U * diagonal (fun i => (p i:ℂ)) * Uᴴ := by
    rw [positivePart,h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  have b : D = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
    refine h.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]; rfl
  rw [a]
  refine ⟨U * diagonal (fun i => (q i:ℂ)) * Uᴴ,
    (PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (le_max_right (d i) 0))).mul_mul_conjTranspose_same _,
    (PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (le_max_right (-d i) 0))).mul_mul_conjTranspose_same _,?_,?_⟩
  · rw [b,← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub]
    have g : ∀ i, (p i:ℂ) - (q i:ℂ) = (d i:ℂ) := by
      intro i
      rw [← Complex.ofReal_sub]
      congr 1
      unfold p q
      grind
    simp only [g]
  · rw [diagProd U hu]
    have g (i : I) : (p i:ℂ) * (q i:ℂ) = 0 := by
      rcases le_total 0 (d i) with l|l
      · simp [q,max_eq_right (neg_nonpos.mpr l)]
      · simp [p,max_eq_right l]
    simp [g]
lemma variational (D : Mat I) (h : D.IsHermitian) :
    IsProjection (positiveProjection D) ∧ IsEffect (positiveProjection D) ∧
    positiveProjection D * D = positivePart D ∧
    ∀ P : Mat I, IsEffect P → (P*D).trace.re ≤ (positivePart D).trace.re := by
  obtain ⟨B,ha,hb,e,o⟩ := splitD D h
  obtain ⟨h1,h2,h3⟩ := props (positivePart D)
  refine ⟨h1,h2,?_,?_⟩
  · calc
      _ = support (positivePart D) * (positivePart D - B) := congrArg (support (positivePart D) * ·) e
      _ = _ := by rw [Matrix.mul_sub,h3,orth _ _ ha hb o,sub_zero]
  · intro P hp
    have u := posTrace hp.2 ha
    have v := posTrace hp.1 hb
    rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re] at u
    conv_lhs => rw [e,Matrix.mul_sub,trace_sub,Complex.sub_re]
    linarith
open QAlgorithms.Papers.Independent.Intakenext100.P45
  (bayesError typeIError typeIIError)
lemma risk (ρ σ P : Mat I) (b : ℝ) (hs : IsDensityMatrix σ) (a : ℝ) :
    bayesError ρ σ P a b = b - (P * ((b:ℂ) • σ - (a:ℂ) • ρ)).trace.re := by
  unfold bayesError typeIError typeIIError
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,hs.2,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_smul,trace_sub,trace_smul,trace_smul]
  simp only [Complex.sub_re,smul_eq_mul,Complex.mul_re,Complex.one_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  ring
lemma herm (ρ σ : Mat I) (hr : IsDensityMatrix ρ) (hs : IsDensityMatrix σ) (a b : ℝ) :
    ((b:ℂ) • σ - (a:ℂ) • ρ).IsHermitian := by
  unfold Matrix.IsHermitian
  simp [conjTranspose_smul,hr.1.isHermitian.eq,hs.1.isHermitian.eq]
lemma identity (D : Mat I) (h : D.IsHermitian) :
    2 * (positivePart D).trace.re = D.trace.re + traceNorm D := by
  obtain ⟨B,ha,hb,e,o⟩ := splitD D h
  have g : B * positivePart D = 0 := by
    simpa only [conjTranspose_mul,ha.isHermitian.eq,hb.isHermitian.eq,conjTranspose_zero]
      using congrArg Matrix.conjTranspose o
  have l : (positivePart D + B) * (positivePart D + B) = Dᴴ * D := by
    rw [h.eq]
    conv_rhs => rw [e]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,o,g]
    abel
  have hr := CFC.sqrt_unique l (ha.add hb).nonneg
  rw [CFC.sqrt_eq_real_sqrt _ (posSemidef_conjTranspose_mul_self D).nonneg,
    cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)] at hr
  have t := congrArg Matrix.trace e
  rw [trace_sub] at t
  rw [traceNorm,hr,trace_add,t,Complex.sub_re,Complex.add_re]
  ring

end BinaryTest
open QAlgorithms.Papers.Independent.Intakenext100.P45
open QAlgorithms.Papers.Independent.Information100.P60 (Mat)
variable {I : Type} [Fintype I] [DecidableEq I]
theorem solution (rho sigma : Mat I)
    (hrho : IsDensityMatrix rho) (hsigma : IsDensityMatrix sigma)
    (p0 p1 : ℝ) (h0 : 0 < p0) (h1 : 0 < p1) (hp : p0+p1=1) :
    let D := (p1 : ℂ) • sigma - (p0 : ℂ) • rho
    let Pstar := positiveProjection D
    IsProjection Pstar ∧ IsEffect Pstar ∧
    bayesError rho sigma Pstar p0 p1 = p1-(positivePart D).trace.re ∧
    p1-(positivePart D).trace.re = helstromError rho sigma p0 p1 ∧
    (∀ P : Mat I, IsEffect P →
      helstromError rho sigma p0 p1 ≤ bayesError rho sigma P p0 p1) := by
  intro D Pstar
  have h : D.IsHermitian := BinaryTest.herm rho sigma hrho hsigma p0 p1
  obtain ⟨pr,ef,eq,bd⟩ := BinaryTest.variational D h
  have r (Q : Mat I) : bayesError rho sigma Q p0 p1 = p1 - (Q*D).trace.re :=
    BinaryTest.risk rho sigma Q p1 hsigma p0
  have tr : D.trace.re = p1-p0 := by
    unfold D
    rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,hrho.2,hsigma.2]
    simp
  have value : p1 - (positivePart D).trace.re = helstromError rho sigma p0 p1 := by
    change _ = (1 - traceNorm D)/2
    linarith [BinaryTest.identity D h]
  refine ⟨pr,ef,?_,value,?_⟩
  · rw [r,show Pstar * D = _ from eq]
  · intro P hP
    rw [← value,r]
    exact sub_le_sub_left (bd P hP) p1

end
