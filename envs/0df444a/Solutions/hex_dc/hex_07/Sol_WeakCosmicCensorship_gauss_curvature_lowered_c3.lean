-- Prove2me | solution 1 for WeakCosmicCensorship.gauss_curvature_lowered_c3
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-09T22:18:36.911272+00:00
-- url     : https://prove2.me/submissions/d5dcffa5-c97d-4b6e-865f-39c87dc30809

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

/-- The determinant of a matrix field is differentiable where its entries are. -/
lemma det_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : E → Matrix n n ℝ} {x : E}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x) :
    DifferentiableAt ℝ (fun y => (M y).det) x := by
  simp only [Matrix.det_apply]
  fun_prop (disch := assumption)

/-- A component of the adjugate of a matrix field is differentiable where its entries are. -/
lemma adjugate_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : E → Matrix n n ℝ} {x : E}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x) (i j : n) :
    DifferentiableAt ℝ (fun y => (M y).adjugate i j) x := by
  have h : ∀ k l, DifferentiableAt ℝ
      (fun y => ((M y).updateRow j (Pi.single i 1)) k l) x := by
    intro k l
    by_cases hk : k = j
    · subst hk
      simp only [Matrix.updateRow_self]
      by_cases hl : l = i
      · subst hl
        simp
      · simp [Pi.single_eq_of_ne hl]
    · simp only [Matrix.updateRow_ne hk]
      exact hM k l
  simpa [Matrix.adjugate_apply] using det_differentiableAt h

/-- A component of the inverse of a matrix field is differentiable where its entries are and its
determinant does not vanish. -/
lemma matrix_inv_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : E → Matrix n n ℝ} {x : E}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x) (hdet : (M x).det ≠ 0)
    (a b : n) : DifferentiableAt ℝ (fun y => (M y)⁻¹ a b) x := by
  have hdet' : DifferentiableAt ℝ (fun y => (M y).det) x := det_differentiableAt hM
  have hinv : DifferentiableAt ℝ (fun y => ((M y).det)⁻¹) x := hdet'.inv hdet
  have hadj : DifferentiableAt ℝ (fun y => (M y).adjugate a b) x :=
    adjugate_differentiableAt hM a b
  have h : DifferentiableAt ℝ (fun y => ((M y).det)⁻¹ * (M y).adjugate a b) x :=
    hinv.mul hadj
  simpa [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul] using h

/-! ## from `CoordinateFramework` -/
section
open scoped Matrix
open Set
namespace StrongCosmicCensorship
end StrongCosmicCensorship
end

/-! ## from `InitialData` -/
section
open scoped Matrix
open Set
namespace WeakCosmicCensorship
end WeakCosmicCensorship
end

/-! ## from `Spacetime` -/
section
open scoped Matrix
open Set StrongCosmicCensorship
namespace WeakCosmicCensorship
/-- The covariant derivative of the `a`-th Jacobian column in the `c`-th slice direction, taken
with the ambient connection: `∂_c J^A_a + Γ^A_{CD} J^C_c J^D_a`. -/
noncomputable def connD (g : MetricField) (ι : Coords3 → Coords) (c a : Fin 3) (A : Fin 4)
    (x : Coords3) : ℝ :=
  pd3 c (fun y => jac34 ι y A a) x
    + ∑ C : Fin 4, ∑ D : Fin 4, christoffel g A C D (ι x) * jac34 ι x C c * jac34 ι x D a

/-- The covariant derivative of the Jacobian along the slice, as a `4 × 3` matrix. -/
noncomputable def connDMat (g : MetricField) (ι : Coords3 → Coords) (c : Fin 3) (x : Coords3) :
    Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun A a => connD g ι c a A x

/-- The second fundamental form is minus the normal projection of the covariant derivative of the
Jacobian. -/
lemma secondFundForm_eq_connD (g : MetricField) (ι : Coords3 → Coords) (n : Coords3 → Coords)
    (x : Coords3) (a b : Fin 3) :
    secondFundForm g ι n x a b
      = -∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * connD g ι a b A x * n x B := rfl

end WeakCosmicCensorship
end

/-! ## from `FlatSlice` -/
section
open Set StrongCosmicCensorship
namespace WeakCosmicCensorship
end WeakCosmicCensorship
end

/-! ## from `AffineSlice` -/
section
open Set StrongCosmicCensorship
namespace WeakCosmicCensorship
variable (G : Matrix (Fin 4) (Fin 4) ℝ) (M : Coords3 →L[ℝ] Coords)
end WeakCosmicCensorship
end

/-! ## from `ChartCalculus` -/
section
open Set Filter Topology
open Set StrongCosmicCensorship
namespace WeakCosmicCensorship
/-- Mixed chart partial derivatives of a `C^2` scalar field on the slice commute. -/
lemma pd3_pd3_comm (a b : Fin 3) (f : Coords3 → ℝ) (x : Coords3)
    (hf : ContDiffAt ℝ 2 f x) :
    pd3 a (fun y => pd3 b f y) x = pd3 b (fun y => pd3 a f y) x := by
  have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun y => fderiv ℝ f y (dir3 b))
      ((fderiv ℝ f x).comp 0 + (fderiv ℝ (fderiv ℝ f) x).flip (dir3 b)) x :=
    hfd.clm_apply (hasFDerivAt_const (dir3 b) x)
  have h2 : HasFDerivAt (fun y => fderiv ℝ f y (dir3 a))
      ((fderiv ℝ f x).comp 0 + (fderiv ℝ (fderiv ℝ f) x).flip (dir3 a)) x :=
    hfd.clm_apply (hasFDerivAt_const (dir3 a) x)
  simp only [pd3, h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (dir3 a) (dir3 b)

/-- The three-dimensional chart derivative of a product of two differentiable fields. -/
lemma pd3_mul (a : Fin 3) (f g : Coords3 → ℝ) (x : Coords3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd3 a (fun y => f y * g y) x = pd3 a f x * g x + f x * pd3 a g x := by
  have hEq : (fun y => f y * g y) = (f * g : Coords3 → ℝ) := rfl
  simp only [pd3, hEq, fderiv_mul hf hg]
  simp [smul_eq_mul]
  ring

/-- The chart derivative of a function of the ambient point composed with the embedding
is the ambient gradient contracted with the Jacobian of the embedding. -/
lemma pd3_comp (a : Fin 3) (φ : Coords → ℝ) (ι : Coords3 → Coords) (x : Coords3)
    (hφ : DifferentiableAt ℝ φ (ι x)) (hι : DifferentiableAt ℝ ι x) :
    pd3 a (fun y => φ (ι y)) x = ∑ A : Fin 4, pd A φ (ι x) * jac34 ι x A a := by
  have hsingle : ∀ A : Fin 4, (fun j : Fin 4 => if A = j then 1 else 0) = dir A := by
    intro A
    funext j
    by_cases hj : j = A
    · subst hj; simp [dir]
    · simp [dir, Ne.symm hj]
  have hfun : (fun y => φ (ι y)) = φ ∘ ι := rfl
  have hderiv : HasFDerivAt (φ ∘ ι) ((fderiv ℝ φ (ι x)).comp (fderiv ℝ ι x)) x :=
    hφ.hasFDerivAt.comp x hι.hasFDerivAt
  have h1 : pd3 a (fun y => φ (ι y)) x
      = fderiv ℝ φ (ι x) (fderiv ℝ ι x (dir3 a)) := by
    rw [hfun]
    simp only [pd3, hderiv.fderiv, ContinuousLinearMap.comp_apply]
  have hlin : ∀ v : Coords, fderiv ℝ φ (ι x) v = ∑ A : Fin 4, v A * pd A φ (ι x) := by
    intro v
    show (fderiv ℝ φ (ι x)).toLinearMap v
      = ∑ A : Fin 4, v A * (fderiv ℝ φ (ι x)).toLinearMap (dir A)
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [smul_eq_mul]
    rw [hsingle A]
  rw [h1, hlin]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [show (fderiv ℝ ι x (dir3 a)) A = jac34 ι x A a from by
    simp [jac34, pd3, fderiv_apply hι A]]
  ring


end WeakCosmicCensorship
end

/-! ## from `Bianchi` -/
section
open Filter Set Topology StrongCosmicCensorship
namespace WeakCosmicCensorship
end WeakCosmicCensorship
end

/-! ## from `SmoothDevelopment` -/
section
open scoped Matrix
open Set StrongCosmicCensorship
namespace WeakCosmicCensorship
end WeakCosmicCensorship
end

/-! ## from `Bridge` -/
section
open Set StrongCosmicCensorship
namespace WeakCosmicCensorship
variable {h k : Field3}
end WeakCosmicCensorship
end

/-! ## from `DevelopmentIsometry` -/
section
open Set Filter Topology
open StrongCosmicCensorship
namespace WeakCosmicCensorship
end WeakCosmicCensorship

/-! ## from `Divergence` -/
section
open Set StrongCosmicCensorship
namespace WeakCosmicCensorship
variable {h : Field3} {k : Field3} {x : Coords3}
end WeakCosmicCensorship
end

/-! ## from `MetricCompatibility` -/
section
open scoped Matrix Topology
open Filter Set StrongCosmicCensorship
namespace WeakCosmicCensorship
variable {h : Field3} {x : Coords3}
lemma ginv3_symm (_hdet : IsUnit (h x).det) (hsym : ∀ a b : Fin 3, h x a b = h x b a)
    (d e : Fin 3) : ginv3 h x d e = ginv3 h x e d := by
  have hT : (h x)ᵀ = h x := by
    ext a b
    exact hsym b a
  calc ginv3 h x d e = ((h x)⁻¹) d e := rfl
    _ = ((h x)ᵀ)⁻¹ d e := by rw [hT]
    _ = (((h x)⁻¹)ᵀ) d e := by rw [Matrix.transpose_nonsing_inv]
    _ = ((h x)⁻¹) e d := rfl
    _ = ginv3 h x e d := rfl

lemma sum_ginv3_mul_metric (hdet : IsUnit (h x).det) (d c : Fin 3) :
    ∑ e : Fin 3, ginv3 h x d e * h x e c = if d = c then 1 else 0 := by
  have h' := Matrix.nonsing_inv_mul (h x) hdet
  have hdc := congrFun (congrFun h' d) c
  simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using hdc

lemma sum_ginv3_mul_metric' (hdet : IsUnit (h x).det)
    (hsym : ∀ a b : Fin 3, h x a b = h x b a) (d c : Fin 3) :
    ∑ e : Fin 3, ginv3 h x e d * h x e c = if d = c then 1 else 0 := by
  rw [← sum_ginv3_mul_metric hdet d c]
  exact Finset.sum_congr rfl fun e _ => by rw [ginv3_symm hdet hsym e d]

/-- The metric-dual of the three-dimensional Christoffel symbol is the symbol of the first kind. -/
lemma sum_christoffel3_mul_metric (hdet : IsUnit (h x).det)
    (hsym : ∀ a b : Fin 3, h x a b = h x b a) (a b c : Fin 3) :
    ∑ e : Fin 3, christoffel3 h e a b x * h x e c
      = (1 / 2 : ℝ) * (pd3 a (fun z => h z c b) x + pd3 b (fun z => h z a c) x
          - pd3 c (fun z => h z a b) x) := by
  have hsum : ∀ d : Fin 3, (∑ e : Fin 3, ginv3 h x e d * h x e c)
      = if d = c then 1 else 0 := fun d => sum_ginv3_mul_metric' hdet hsym d c
  calc ∑ e : Fin 3, christoffel3 h e a b x * h x e c
      = ∑ e : Fin 3, ∑ d : Fin 3, ((1 / 2 : ℝ) * ginv3 h x e d *
          (pd3 a (fun z => h z d b) x + pd3 b (fun z => h z a d) x
            - pd3 d (fun z => h z a b) x)) * h x e c := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [christoffel3, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ e : Fin 3, ∑ d : Fin 3, ginv3 h x e d * h x e c *
          (pd3 a (fun z => h z d b) x + pd3 b (fun z => h z a d) x
            - pd3 d (fun z => h z a b) x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ d : Fin 3, (∑ e : Fin 3, ginv3 h x e d * h x e c) *
          (pd3 a (fun z => h z d b) x + pd3 b (fun z => h z a d) x
            - pd3 d (fun z => h z a b) x) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_mul]
    _ = (1 / 2 : ℝ) * (pd3 a (fun z => h z c b) x + pd3 b (fun z => h z a c) x
          - pd3 c (fun z => h z a b) x) := by
        simp only [hsum]
        simp

variable {g : MetricField} {x : Coords}
end WeakCosmicCensorship
end

/-! ## from `GaussFormula` -/
section
open Set Filter Topology
open StrongCosmicCensorship
open scoped Matrix
namespace WeakCosmicCensorship
/-- A Lorentzian matrix is symmetric, being congruent to the symmetric Minkowski matrix. -/
lemma isLorentzianMatrix_symm {A : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentzianMatrix A) :
    Matrix.transpose A = A := by
  obtain ⟨P, -, rfl⟩ := h
  have hm : Matrix.transpose minkowskiMatrix = minkowskiMatrix := by
    simp [minkowskiMatrix, Matrix.diagonal_transpose]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hm, Matrix.mul_assoc]

/-- The metric of a spacetime is symmetric at each point of its chart. -/
lemma metric_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g) {x : Coords}
    (hx : x ∈ U) (a b : Fin 4) : g x a b = g x b a := by
  have h := isLorentzianMatrix_symm (hs.lorentzian x hx)
  have hab : Matrix.transpose (g x) a b = g x a b := by rw [h]
  simpa [Matrix.transpose_apply] using hab.symm

/-- The mixed chart derivatives of the Jacobian columns of a `C^2` embedding agree. -/
lemma pd3_jac34_comm (a b : Fin 3) (ι : Coords3 → Coords) (A : Fin 4) (x : Coords3)
    (hι : ContDiffAt ℝ 2 ι x) :
    pd3 a (fun y => jac34 ι y A b) x = pd3 b (fun y => jac34 ι y A a) x := by
  have hf : ContDiffAt ℝ 2 (fun z : Coords3 => ι z A) x := by
    have hproj : ContDiff ℝ 2 (fun v : Coords => v A) :=
      ContinuousLinearMap.contDiff (ContinuousLinearMap.proj A : Coords →L[ℝ] ℝ)
    have hcomp : ContDiffAt ℝ 2 ((fun v : Coords => v A) ∘ ι) x := hproj.contDiffAt.comp x hι
    simpa [Function.comp_def] using hcomp
  exact pd3_pd3_comm a b (fun z => ι z A) x hf

/-- A Lorentzian matrix is invertible. -/
lemma isLorentzianMatrix_isUnit_det {A : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentzianMatrix A) :
    IsUnit A.det := by
  obtain ⟨P, hP, rfl⟩ := h
  have hd : (Matrix.transpose P * minkowskiMatrix * P).det
      = P.det * P.det * minkowskiMatrix.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hm : minkowskiMatrix.det ≠ 0 := by
    rw [minkowskiMatrix, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    rintro i -
    by_cases h : i = 0 <;> simp [h]
  rw [hd]
  exact (hP.mul hP).mul (isUnit_iff_ne_zero.2 hm)

end WeakCosmicCensorship

/-! ## from `MetricInverse` -/
section
open Set Filter
open scoped Matrix Topology
namespace WeakCosmicCensorship
/-- A component of the inverse metric is differentiable where the metric is entrywise
differentiable and its determinant is nonzero. -/
lemma ginv3_differentiableAt (h : Field3) {x : Coords3}
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0)
    (a b : Fin 3) :
    DifferentiableAt ℝ (fun y => ginv3 h y a b) x := by
  simpa [ginv3] using matrix_inv_differentiableAt (M := h) hgD hdet a b

end WeakCosmicCensorship

/-! ## from `TraceDerivative` -/
section
open Set StrongCosmicCensorship
namespace WeakCosmicCensorship
end WeakCosmicCensorship
end

/-! ## from `PullbackCurvature` -/
section
open Set Filter Topology
open StrongCosmicCensorship
open scoped Matrix
namespace WeakCosmicCensorship
def swap4 : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4) where
  toFun x := (x.2.2.1, x.2.2.2, x.1, x.2.1)
  invFun x := (x.2.2.1, x.2.2.2, x.1, x.2.1)
  left_inv := by rintro ⟨a, b, c, d⟩; rfl
  right_inv := by rintro ⟨a, b, c, d⟩; rfl

lemma sum4_swap (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d)
      = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f c d a b := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv swap4 _ _ (by intro x; rfl)

lemma pd3_const (a : Fin 3) (c : ℝ) (x : Coords3) : pd3 a (fun _ => c) x = 0 := by
  simp [pd3]

lemma pd3_add (a : Fin 3) (f g : Coords3 → ℝ) (x : Coords3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd3 a (fun y => f y + g y) x = pd3 a f x + pd3 a g x := by
  have hfun : (fun y => f y + g y) = f + g := rfl
  simp only [hfun, pd3, fderiv_add hf hg, add_apply]

lemma pd3_sum_finset {ι : Type*} {s : Finset ι} (a : Fin 3) (F : ι → Coords3 → ℝ) (x : Coords3)
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    pd3 a (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, pd3 a (F i) x := by
  have hfun : (fun y => ∑ i ∈ s, F i y) = ∑ i ∈ s, F i := by
    funext y
    simp
  rw [hfun, pd3, fderiv_sum hF]
  simp [pd3]

lemma pd3_inducedMetric (c a b : Fin 3) (g : MetricField) (ι : Coords3 → Coords)
    (x : Coords3) (hι : DifferentiableAt ℝ ι x)
    (hg : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x))
    (hj : ∀ A : Fin 4, ∀ a : Fin 3, DifferentiableAt ℝ (fun y => jac34 ι y A a) x) :
    pd3 c (fun y => inducedMetric g ι y a b) x =
      ∑ A : Fin 4, ∑ B : Fin 4,
        (∑ C : Fin 4, pd C (fun z => g z A B) (ι x) * jac34 ι x C c) *
          jac34 ι x A a * jac34 ι x B b
      + ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
          (pd3 c (fun y => jac34 ι y A a) x * jac34 ι x B b
            + jac34 ι x A a * pd3 c (fun y => jac34 ι y B b) x) := by
  have hcomp : ∀ A B : Fin 4, DifferentiableAt ℝ (fun y => g (ι y) A B) x :=
    fun A B => (hg A B).comp x hι
  have hterm : ∀ A B : Fin 4,
      DifferentiableAt ℝ (fun y => g (ι y) A B * jac34 ι y A a * jac34 ι y B b) x :=
    fun A B => ((hcomp A B).mul (hj A a)).mul (hj B b)
  have hsum : ∀ A : Fin 4, DifferentiableAt ℝ
      (fun y => ∑ B : Fin 4, g (ι y) A B * jac34 ι y A a * jac34 ι y B b) x := by
    intro A
    have h := DifferentiableAt.sum (u := Finset.univ)
      (A := fun B y => g (ι y) A B * jac34 ι y A a * jac34 ι y B b) (fun B _ => hterm A B)
    have hfun : (fun y => ∑ B : Fin 4, g (ι y) A B * jac34 ι y A a * jac34 ι y B b)
        = ∑ B : Fin 4, fun y => g (ι y) A B * jac34 ι y A a * jac34 ι y B b := by
      funext y
      simp
    rw [hfun]
    exact h
  simp only [inducedMetric, Matrix.of_apply]
  rw [pd3_sum_finset (a := c) (F := fun A y => ∑ B : Fin 4, g (ι y) A B * jac34 ι y A a * jac34 ι y B b)
    (x := x) (hF := fun A _ => hsum A)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [pd3_sum_finset (a := c) (F := fun B y => g (ι y) A B * jac34 ι y A a * jac34 ι y B b)
    (x := x) (hF := fun B _ => hterm A B)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [pd3_mul (f := fun y => g (ι y) A B * jac34 ι y A a) (g := fun y => jac34 ι y B b)
    (hf := (hcomp A B).mul (hj A a)) (hg := hj B b)]
  rw [pd3_mul (f := fun y => g (ι y) A B) (g := fun y => jac34 ι y A a)
    (hf := hcomp A B) (hg := hj A a)]
  rw [pd3_comp (φ := fun z => g z A B) (ι := ι) (hφ := hg A B) (hι := hι)]
  ring

lemma pd_congr {a : Fin 4} {f f' : Coords → ℝ} {x : Coords} (h : f =ᶠ[𝓝 x] f') :
    pd a f x = pd a f' x := by
  simp only [pd]
  rw [h.fderiv_eq]

lemma christoffel_symm_spacetime {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g) {x : Coords}
    (hx : x ∈ U) (a b c : Fin 4) : christoffel g a b c x = christoffel g a c b x := by
  have hU : U ∈ 𝓝 x := hs.isOpen.mem_nhds hx
  have e : ∀ p q : Fin 4, (fun y => g y p q) =ᶠ[𝓝 x] (fun y => g y q p) :=
    fun p q => Filter.eventually_of_mem hU fun y hy => metric_symm hs hy p q
  simp only [christoffel]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pd_congr (a := b) (e d c), pd_congr (a := c) (e b d), pd_congr (a := d) (e b c)]
  ring

lemma secondFundForm_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x) (a b : Fin 3) :
    secondFundForm g ι n x a b = secondFundForm g ι n x b a := by
  have hS : ∀ A : Fin 4,
      (∑ C : Fin 4, ∑ D : Fin 4,
          christoffel g A C D (ι x) * jac34 ι x C a * jac34 ι x D b)
        = ∑ C : Fin 4, ∑ D : Fin 4,
            christoffel g A C D (ι x) * jac34 ι x C b * jac34 ι x D a := by
    intro A
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
    rw [christoffel_symm_spacetime hs hx A D C]
    ring
  simp only [secondFundForm, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [pd3_jac34_comm a b ι A x hι, hS A]

lemma inducedMetric_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (a b : Fin 3) :
    inducedMetric g ι x a b = inducedMetric g ι x b a := by
  simp only [inducedMetric, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [metric_symm hs hx B A]
  ring



variable {G : Matrix (Fin 4) (Fin 4) ℝ} {J : Matrix (Fin 4) (Fin 3) ℝ} {n : Fin 4 → ℝ}
  {h : Matrix (Fin 3) (Fin 3) ℝ}
noncomputable def frameMap (J : Matrix (Fin 4) (Fin 3) ℝ) (n : Fin 4 → ℝ) :
    ((Fin 3 → ℝ) × ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := Matrix.mulVec J x.1 + x.2 • n
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, add_smul]
    abel
  map_smul' c x := by
    simp [Matrix.mulVec_smul, smul_add, smul_smul]

lemma frameMap_apply (J : Matrix (Fin 4) (Fin 3) ℝ) (n : Fin 4 → ℝ) (c : Fin 3 → ℝ) (β : ℝ) :
    frameMap J n (c, β) = Matrix.mulVec J c + β • n := rfl

lemma dotProduct_normal_jac (hsym : Matrix.transpose G = G)
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0) (c : Fin 3 → ℝ) :
    dotProduct n (Matrix.mulVec G (Matrix.mulVec J c)) = 0 := by
  rw [Matrix.dotProduct_mulVec]
  have h1 : Matrix.vecMul n G = Matrix.mulVec G n := by
    rw [← Matrix.mulVec_transpose, hsym]
  rw [h1, Matrix.dotProduct_mulVec]
  have h2 : Matrix.vecMul (Matrix.mulVec G n) J
      = Matrix.mulVec (Matrix.transpose J) (Matrix.mulVec G n) := by
    rw [Matrix.mulVec_transpose]
  rw [h2, Matrix.mulVec_mulVec, hnorm]
  simp

lemma frameMap_injective (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1) :
    Function.Injective (frameMap J n) := by
  rintro ⟨c, β⟩ ⟨c', β'⟩ hcc
  have h0 : frameMap J n ((c, β) - (c', β')) = 0 := by
    rw [map_sub, hcc, sub_self]
  rw [frameMap_apply, Prod.fst_sub, Prod.snd_sub] at h0
  have hkey : dotProduct n (Matrix.mulVec G (Matrix.mulVec J (c - c')))
      + (β - β') * dotProduct n (Matrix.mulVec G n) = 0 := by
    have hc := congrArg (fun v => dotProduct n (Matrix.mulVec G v)) h0
    rw [Matrix.mulVec_add, Matrix.mulVec_smul] at hc
    simpa [smul_eq_mul] using hc
  rw [dotProduct_normal_jac hsym hnorm (c - c'), hunit] at hkey
  have hβ : β = β' := by linarith
  have hc : c = c' := by
    have hz : Matrix.mulVec J (c - c') = 0 := by
      have hzero : Matrix.mulVec J (c - c') + (β - β') • n = 0 := h0
      rw [sub_eq_zero.2 hβ, zero_smul, add_zero] at hzero
      exact hzero
    have h2 : Matrix.mulVec J (c - c') = Matrix.mulVec J 0 := by simp [hz]
    exact sub_eq_zero.1 (hJ h2)
  rw [hc, hβ]

lemma frame_span (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1) (v : Fin 4 → ℝ) :
    ∃ (c : Fin 3 → ℝ) (β : ℝ), v = Matrix.mulVec J c + β • n := by
  have hinj := frameMap_injective hsym hJ hnorm hunit
  have hfr : Module.finrank ℝ ((Fin 3 → ℝ) × ℝ) = Module.finrank ℝ (Fin 4 → ℝ) := by
    simp [Module.finrank_prod]
  have hsurj : Function.Surjective (frameMap J n) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hinj
  obtain ⟨⟨c, β⟩, hc⟩ := hsurj v
  exact ⟨c, β, by rw [← hc, frameMap_apply]⟩

lemma mulVec_eq_zero_of_induced (hG : IsUnit G.det) (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1)
    (hh : h = Matrix.transpose J * G * J) {w : Fin 3 → ℝ} (hw : Matrix.mulVec h w = 0) :
    w = 0 := by
  have hGinj : Function.Injective (Matrix.mulVec G) :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det G).2 hG)
  have hy : Matrix.mulVec G (Matrix.mulVec J w) = 0 := by
    have hself : dotProduct (Matrix.mulVec G (Matrix.mulVec J w))
        (Matrix.mulVec G (Matrix.mulVec J w)) = 0 := by
      obtain ⟨c, β, hvc⟩ := frame_span hsym hJ hnorm hunit
        (Matrix.mulVec G (Matrix.mulVec J w))
      have h1 : dotProduct (Matrix.mulVec J c)
          (Matrix.mulVec G (Matrix.mulVec J w)) = 0 := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec]
        have hJt : Matrix.vecMul (Matrix.mulVec G (Matrix.mulVec J w)) J
            = Matrix.mulVec (Matrix.transpose J) (Matrix.mulVec G (Matrix.mulVec J w)) := by
          rw [Matrix.mulVec_transpose]
        rw [hJt, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hh, hw]
        simp
      have h2 : dotProduct n (Matrix.mulVec G (Matrix.mulVec J w)) = 0 :=
        dotProduct_normal_jac hsym hnorm w
      have h1' : dotProduct (Matrix.mulVec J c) (Matrix.mulVec J c + β • n) = 0 := by
        rw [← hvc]
        exact h1
      have h2' : dotProduct n (Matrix.mulVec J c + β • n) = 0 := by
        rw [← hvc]
        exact h2
      rw [hvc, add_dotProduct, smul_dotProduct, h1', h2']
      simp
    exact dotProduct_self_eq_zero.1 hself
  have hJw : Matrix.mulVec J w = 0 := hGinj (by rw [hy, Matrix.mulVec_zero])
  exact hJ (by rw [hJw, Matrix.mulVec_zero])

lemma inducedMetric_isUnit_det (hG : IsUnit G.det) (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1)
    (hh : h = Matrix.transpose J * G * J) : IsUnit h.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have h0 : Matrix.mulVec h (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  exact sub_eq_zero.1 (mulVec_eq_zero_of_induced hG hsym hJ hnorm hunit hh h0)

theorem inverse_eq_frame_decomposition (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1)
    (hh : h = Matrix.transpose J * G * J) (hhG : IsUnit h.det) :
    G⁻¹ = J * h⁻¹ * Matrix.transpose J - Matrix.vecMulVec n n := by
  set X := J * h⁻¹ * Matrix.transpose J - Matrix.vecMulVec n n with hX
  have hXJ : ∀ c : Fin 3 → ℝ, Matrix.mulVec X (Matrix.mulVec G (Matrix.mulVec J c))
      = Matrix.mulVec J c := by
    intro c
    rw [hX, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.vecMulVec_mulVec]
    have hJt : Matrix.mulVec (Matrix.transpose J) (Matrix.mulVec G (Matrix.mulVec J c))
        = Matrix.mulVec h c := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hh]
    have hhinv : Matrix.mulVec h⁻¹ (Matrix.mulVec h c) = c := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul h hhG, Matrix.one_mulVec]
    rw [hJt, hhinv, dotProduct_normal_jac hsym hnorm c]
    simp
  have hXn : Matrix.mulVec X (Matrix.mulVec G n) = n := by
    rw [hX, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.vecMulVec_mulVec]
    have hJt : Matrix.mulVec (Matrix.transpose J) (Matrix.mulVec G n) = 0 := by
      rw [Matrix.mulVec_mulVec, hnorm]
    rw [hJt, hunit]
    simp
  have hleft : X * G = 1 := by
    rw [Matrix.ext_iff_mulVec]
    intro v
    obtain ⟨c, β, hvc⟩ := frame_span hsym hJ hnorm hunit v
    rw [hvc, Matrix.mulVec_add, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hXJ c, hXn, Matrix.one_mulVec]
  exact Matrix.inv_eq_left_inv hleft




variable {U : Set Coords} {g : MetricField}
lemma gip_eq_dotProduct (g : MetricField) (x : Coords) (u v : Coords) :
    gip g x u v = dotProduct u (Matrix.mulVec (g x) v) := by
  simp only [gip, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ => by ring

lemma inducedMetric_eq_mul (g : MetricField) (ι : Coords3 → Coords) (x : Coords3) :
    inducedMetric g ι x = Matrix.transpose (jac34 ι x) * g (ι x) * jac34 ι x := by
  ext a b
  simp only [inducedMetric, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  simp [mul_assoc, mul_comm]

lemma mulVec_transpose_mul_eq_zero {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0) :
    Matrix.mulVec (Matrix.transpose (jac34 ι x) * g (ι x)) (n x) = 0 := by
  funext b
  show Matrix.mulVec (Matrix.transpose (jac34 ι x) * g (ι x)) (n x) b = 0
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [← hnorm b]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [metric_symm hs hx i k]
  ring

theorem ginv_eq_inducedMetric_sub {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) :
    ginv g (ι x) = jac34 ι x * (inducedMetric g ι x)⁻¹ * Matrix.transpose (jac34 ι x)
      - Matrix.vecMulVec (n x) (n x) := by
  have hJ : Function.Injective (Matrix.mulVec (jac34 ι x)) := by
    intro u v huv
    by_contra hne
    have hsub : u - v ≠ 0 := sub_ne_zero.2 hne
    have h0 := himm (u - v) hsub
    rw [Matrix.mulVec_sub, huv, sub_self] at h0
    exact h0 rfl
  have hG : IsUnit (g (ι x)).det := isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)
  have hsym : Matrix.transpose (g (ι x)) = g (ι x) :=
    isLorentzianMatrix_symm (hs.lorentzian (ι x) hx)
  have hnorm' := mulVec_transpose_mul_eq_zero hs ι n x hx hnorm
  have hunit' : dotProduct (n x) (Matrix.mulVec (g (ι x)) (n x)) = -1 := by
    rw [← gip_eq_dotProduct]
    exact hunit
  have hh : inducedMetric g ι x = Matrix.transpose (jac34 ι x) * g (ι x) * jac34 ι x :=
    inducedMetric_eq_mul g ι x
  have hhG : IsUnit (inducedMetric g ι x).det :=
    inducedMetric_isUnit_det hG hsym hJ hnorm' hunit' hh
  exact inverse_eq_frame_decomposition hsym hJ hnorm' hunit' hh hhG




variable {U : Set Coords} {g : MetricField}
lemma ginv_symm_spacetime (hs : IsSpacetime U g) {x : Coords} (hx : x ∈ U) (d e : Fin 4) :
    ginv g x d e = ginv g x e d := by
  have hsym : Matrix.transpose (g x) = g x := isLorentzianMatrix_symm (hs.lorentzian x hx)
  have ht : Matrix.transpose (ginv g x) = ginv g x := by
    rw [ginv, Matrix.transpose_nonsing_inv, hsym]
  have hde := congrFun (congrFun ht d) e
  simpa [Matrix.transpose_apply] using hde.symm

lemma sum_ginv_mul_metric_spacetime (hs : IsSpacetime U g) {x : Coords} (hx : x ∈ U) (d c : Fin 4) :
    ∑ e : Fin 4, ginv g x d e * g x e c = if d = c then 1 else 0 := by
  have hG : IsUnit (g x).det := isLorentzianMatrix_isUnit_det (hs.lorentzian x hx)
  have h := Matrix.nonsing_inv_mul (g x) hG
  have hdc := congrFun (congrFun h d) c
  simpa [ginv, Matrix.mul_apply, Matrix.one_apply] using hdc

lemma sum_christoffel_mul_metric_spacetime (hs : IsSpacetime U g) {x : Coords} (hx : x ∈ U)
    (a b c : Fin 4) :
    ∑ e : Fin 4, christoffel g e a b x * g x e c
      = (1 / 2 : ℝ) * (pd a (fun z => g z c b) x + pd b (fun z => g z a c) x
          - pd c (fun z => g z a b) x) := by
  have hsum : ∀ d : Fin 4, (∑ e : Fin 4, ginv g x e d * g x e c)
      = if d = c then 1 else 0 := by
    intro d
    rw [← sum_ginv_mul_metric_spacetime hs hx d c]
    exact Finset.sum_congr rfl fun e _ => by rw [ginv_symm_spacetime hs hx e d]
  calc ∑ e : Fin 4, christoffel g e a b x * g x e c
      = ∑ e : Fin 4, ∑ d : Fin 4, ((1 / 2 : ℝ) * ginv g x e d *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x)) * g x e c := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [christoffel, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ e : Fin 4, ∑ d : Fin 4, ginv g x e d * g x e c *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ d : Fin 4, (∑ e : Fin 4, ginv g x e d * g x e c) *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_mul]
    _ = (1 / 2 : ℝ) * (pd a (fun z => g z c b) x + pd b (fun z => g z a c) x
          - pd c (fun z => g z a b) x) := by
        simp only [hsum]
        simp

lemma pd_metric_eq_christoffel_spacetime (hs : IsSpacetime U g) {x : Coords} (hx : x ∈ U)
    (a b c : Fin 4) :
    pd a (fun z => g z b c) x
      = ∑ e : Fin 4, christoffel g e a b x * g x e c
        + ∑ e : Fin 4, christoffel g e a c x * g x b e := by
  have hbc : pd a (fun z => g z c b) x = pd a (fun z => g z b c) x := by
    refine pd_congr ?_
    filter_upwards [hs.isOpen.mem_nhds hx] with z hz
    exact metric_symm hs hz c b
  have h2 : ∑ e : Fin 4, christoffel g e a c x * g x b e
      = ∑ e : Fin 4, christoffel g e a c x * g x e b := by
    exact Finset.sum_congr rfl fun e _ => by rw [metric_symm hs hx b e]
  rw [sum_christoffel_mul_metric_spacetime hs hx a b c, h2, sum_christoffel_mul_metric_spacetime hs hx a c b,
    hbc]
  ring

lemma pd3_metric_eq_christoffel_spacetime (hs : IsSpacetime U g) (ι : Coords3 → Coords) (x : Coords3)
    (hx : ι x ∈ U) (hι : DifferentiableAt ℝ ι x) (a b : Fin 4) (c : Fin 3) :
    pd3 c (fun y => g (ι y) a b) x
      = ∑ E : Fin 4, (∑ F : Fin 4, christoffel g F E a (ι x) * g (ι x) F b
          + ∑ F : Fin 4, christoffel g F E b (ι x) * g (ι x) a F) * jac34 ι x E c := by
  have hdiff : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x) := fun A B =>
    ((hs.smooth A B).differentiableOn (by simp)).differentiableAt (hs.isOpen.mem_nhds hx)
  rw [pd3_comp (φ := fun z => g z a b) (ι := ι) (hφ := hdiff a b) (hι := hι)]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [pd_metric_eq_christoffel_spacetime hs hx E a b]




variable {U : Set Coords} {g : MetricField}
lemma jac34_differentiableAt {ι : Coords3 → Coords} {x : Coords3} (hι : ContDiffAt ℝ 2 ι x)
    (A : Fin 4) (a : Fin 3) : DifferentiableAt ℝ (fun y => jac34 ι y A a) x := by
  have hf : ContDiffAt ℝ 2 (fun z : Coords3 => ι z A) x := by
    have hproj : ContDiff ℝ 2 (fun v : Coords => v A) :=
      ContinuousLinearMap.contDiff (ContinuousLinearMap.proj A : Coords →L[ℝ] ℝ)
    have hcomp := hproj.contDiffAt.comp x hι
    simpa [Function.comp_def] using hcomp
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun z : Coords3 => ι z A)) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have happ : DifferentiableAt ℝ
      (fun y => fderiv ℝ (fun z : Coords3 => ι z A) y (dir3 a)) x :=
    hd.clm_apply (differentiableAt_const (dir3 a))
  simpa [jac34, pd3] using happ

/-- A chart derivative is differentiable where the function is twice continuously
differentiable. -/
lemma pd3_differentiableAt_of_contDiffAt {f : Coords3 → ℝ} {x : Coords3} (a : Fin 3)
    (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fun y => pd3 a f y) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x := h1.differentiableAt (by simp)
  simpa [pd3] using h2.clm_apply (differentiableAt_const (dir3 a))

/-- The slice Christoffel symbol is differentiable where the metric is entrywise twice
continuously differentiable and its determinant does not vanish at the point.  This is what the
derivative half of the Gauss bridge needs and what its `ContDiffAt 2` hypothesis does not supply
by itself: `∂h` differentiable is second differentiability of the metric. -/
lemma christoffel3_differentiableAt (h : Field3) {x : Coords3} (a b c : Fin 3)
    (hh : ∀ p q : Fin 3, ContDiffAt ℝ 2 (fun y => h y p q) x) (hdet : (h x).det ≠ 0) :
    DifferentiableAt ℝ (christoffel3 h a b c) x := by
  have hgD : ∀ p q : Fin 3, DifferentiableAt ℝ (fun y => h y p q) x :=
    fun p q => (hh p q).differentiableAt (by simp)
  have hpd : ∀ (e p q : Fin 3), DifferentiableAt ℝ (fun y => pd3 e (fun z => h z p q) y) x :=
    fun e p q => pd3_differentiableAt_of_contDiffAt e (hh p q)
  have hT : ∀ d : Fin 3, DifferentiableAt ℝ
      (fun y => pd3 b (fun z => h z d c) y + pd3 c (fun z => h z b d) y
        - pd3 d (fun z => h z b c) y) x :=
    fun d => ((hpd b d c).add (hpd c b d)).sub (hpd d b c)
  have hterm : ∀ d : Fin 3, DifferentiableAt ℝ
      (fun y => ginv3 h y a d * (pd3 b (fun z => h z d c) y + pd3 c (fun z => h z b d) y
        - pd3 d (fun z => h z b c) y)) x :=
    fun d => (ginv3_differentiableAt h hgD hdet a d).mul (hT d)
  have hsum : DifferentiableAt ℝ
      (fun y => ∑ d : Fin 3, ginv3 h y a d * (pd3 b (fun z => h z d c) y
        + pd3 c (fun z => h z b d) y - pd3 d (fun z => h z b c) y)) x := by
    have hsumAll := DifferentiableAt.sum (u := Finset.univ)
      (A := fun d y => ginv3 h y a d * (pd3 b (fun z => h z d c) y
        + pd3 c (fun z => h z b d) y - pd3 d (fun z => h z b c) y)) (fun d _ => hterm d)
    have hfun : (fun y : Coords3 => ∑ d : Fin 3, ginv3 h y a d * (pd3 b (fun z => h z d c) y
        + pd3 c (fun z => h z b d) y - pd3 d (fun z => h z b c) y))
        = ∑ d : Fin 3, fun y => ginv3 h y a d * (pd3 b (fun z => h z d c) y
        + pd3 c (fun z => h z b d) y - pd3 d (fun z => h z b c) y) := by
      funext y
      simp
    rw [hfun]
    exact hsumAll
  have hshow : christoffel3 h a b c = fun y => (1 / 2 : ℝ) *
      ∑ d : Fin 3, ginv3 h y a d * (pd3 b (fun z => h z d c) y + pd3 c (fun z => h z b d) y
        - pd3 d (fun z => h z b c) y) := rfl
  rw [hshow]
  exact hsum.const_mul (1 / 2 : ℝ)

/-- A Jacobian column is twice continuously differentiable where the immersion is three times
continuously differentiable. -/
lemma jac34_contDiffAt {ι : Coords3 → Coords} {x : Coords3} (hι : ContDiffAt ℝ 3 ι x)
    (A : Fin 4) (a : Fin 3) : ContDiffAt ℝ 2 (fun y => jac34 ι y A a) x := by
  have hf : ContDiffAt ℝ 3 (fun z : Coords3 => ι z A) x := by
    have hproj : ContDiff ℝ 3 (fun v : Coords => v A) :=
      ContinuousLinearMap.contDiff (ContinuousLinearMap.proj A : Coords →L[ℝ] ℝ)
    simpa [Function.comp_def] using hproj.contDiffAt.comp x hι
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ (fun z : Coords3 => ι z A)) x :=
    hf.fderiv_right (m := 2) (by norm_num)
  simpa [jac34, pd3] using h1.clm_apply contDiffAt_const

/-- The induced metric of a slice is twice continuously differentiable where the immersion is
three times continuously differentiable and the ambient metric is smooth.  This is the `C²`
regularity of `h` that `christoffel3_differentiableAt` consumes, and the reason the Gauss target
is published at `ContDiffAt 3` rather than at `ContDiffAt 2`. -/
lemma inducedMetric_contDiffAt {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (a b : Fin 3) : ContDiffAt ℝ 2 (fun y => inducedMetric g ι y a b) x := by
  have hg : ∀ A B : Fin 4, ContDiffAt ℝ 2 (fun z => g z A B) (ι x) :=
    fun A B => ((hs.smooth A B).contDiffAt (hs.isOpen.mem_nhds hx)).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by norm_num)
  have hcomp : ∀ A B : Fin 4, ContDiffAt ℝ 2 (fun y => g (ι y) A B) x :=
    fun A B => (hg A B).comp x hι2
  have hj : ∀ (A : Fin 4) (c : Fin 3), ContDiffAt ℝ 2 (fun y => jac34 ι y A c) x :=
    fun A c => jac34_contDiffAt hι A c
  have hterm : ∀ A B : Fin 4, ContDiffAt ℝ 2
      (fun y => g (ι y) A B * jac34 ι y A a * jac34 ι y B b) x :=
    fun A B => ((hcomp A B).mul (hj A a)).mul (hj B b)
  simp only [inducedMetric, Matrix.of_apply]
  exact ContDiffAt.sum (fun A _ => ContDiffAt.sum (fun B _ => hterm A B))

/-- The slice Christoffel symbols of a `C³` slice are differentiable at every point where the
induced metric is invertible.  This is exactly the hypothesis `pd3_christoffel3` takes, so the
`∂Γ` expansion of the Gauss identity is now available at the target's own regularity. -/
lemma christoffel3_inducedMetric_differentiableAt {U : Set Coords} {g : MetricField}
    {ι : Coords3 → Coords} {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 3 ι x) (hdet : (inducedMetric g ι x).det ≠ 0) (a b c : Fin 3) :
    DifferentiableAt ℝ (christoffel3 (inducedMetric g ι) a b c) x :=
  christoffel3_differentiableAt (h := inducedMetric g ι) (x := x) a b c
    (fun p q => inducedMetric_contDiffAt hs hx hι p q) hdet

/-- A chart derivative along a four-dimensional coordinate direction is differentiable where the
function is twice continuously differentiable. -/
lemma pd_differentiableAt_of_contDiffAt {f : Coords → ℝ} {x : Coords} (a : Fin 4)
    (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fun y => pd a f y) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x := h1.differentiableAt (by simp)
  simpa [pd] using h2.clm_apply (differentiableAt_const (dir a))

/-- A component of the inverse metric is differentiable where the metric is entrywise
differentiable and its determinant does not vanish at the point. -/
lemma ginv_differentiableAt (g : MetricField) {x : Coords}
    (hg : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g z a b) x) (hdet : (g x).det ≠ 0)
    (a b : Fin 4) : DifferentiableAt ℝ (fun y => ginv g y a b) x := by
  simpa [ginv] using matrix_inv_differentiableAt (M := g) hg hdet a b

/-- The chart Christoffel symbol is differentiable where the metric is entrywise twice
continuously differentiable and its determinant does not vanish. -/
lemma christoffel_differentiableAt (g : MetricField) {x : Coords}
    (hh : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => g z a b) x) (hdet : (g x).det ≠ 0)
    (a b c : Fin 4) : DifferentiableAt ℝ (christoffel g a b c) x := by
  have hgD : ∀ p q : Fin 4, DifferentiableAt ℝ (fun y => g y p q) x :=
    fun p q => (hh p q).differentiableAt (by simp)
  have hpd : ∀ (e p q : Fin 4), DifferentiableAt ℝ (fun y => pd e (fun z => g z p q) y) x :=
    fun e p q => pd_differentiableAt_of_contDiffAt e (hh p q)
  have hT : ∀ d : Fin 4, DifferentiableAt ℝ
      (fun y => pd b (fun z => g z d c) y + pd c (fun z => g z b d) y
        - pd d (fun z => g z b c) y) x :=
    fun d => ((hpd b d c).add (hpd c b d)).sub (hpd d b c)
  have hterm : ∀ d : Fin 4, DifferentiableAt ℝ
      (fun y => ginv g y a d * (pd b (fun z => g z d c) y + pd c (fun z => g z b d) y
        - pd d (fun z => g z b c) y)) x :=
    fun d => (ginv_differentiableAt g hgD hdet a d).mul (hT d)
  have hsum : DifferentiableAt ℝ
      (fun y => ∑ d : Fin 4, ginv g y a d * (pd b (fun z => g z d c) y
        + pd c (fun z => g z b d) y - pd d (fun z => g z b c) y)) x := by
    have hsumAll := DifferentiableAt.sum (u := Finset.univ)
      (A := fun d y => ginv g y a d * (pd b (fun z => g z d c) y
        + pd c (fun z => g z b d) y - pd d (fun z => g z b c) y)) (fun d _ => hterm d)
    have hfun : (fun y : Coords => ∑ d : Fin 4, ginv g y a d * (pd b (fun z => g z d c) y
        + pd c (fun z => g z b d) y - pd d (fun z => g z b c) y))
        = ∑ d : Fin 4, fun y => ginv g y a d * (pd b (fun z => g z d c) y
        + pd c (fun z => g z b d) y - pd d (fun z => g z b c) y) := by
      funext y
      simp
    rw [hfun]
    exact hsumAll
  have hshow : christoffel g a b c = fun y => (1 / 2 : ℝ) *
      ∑ d : Fin 4, ginv g y a d * (pd b (fun z => g z d c) y + pd c (fun z => g z b d) y
        - pd d (fun z => g z b c) y) := rfl
  rw [hshow]
  exact hsum.const_mul (1 / 2 : ℝ)

/-- The chart Christoffel symbol composed with the immersion is differentiable where the immersion
is differentiable, the metric is smooth on the spacetime and the metric at the point is invertible. -/
lemma christoffel_comp_differentiableAt {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : DifferentiableAt ℝ ι x)
    (hdet : (g (ι x)).det ≠ 0) (a b c : Fin 4) :
    DifferentiableAt ℝ (fun y => christoffel g a b c (ι y)) x :=
  (christoffel_differentiableAt g
    (fun p q => ((hs.smooth p q).contDiffAt (hs.isOpen.mem_nhds hx)).of_le (by exact WithTop.coe_le_coe.mpr le_top))
    hdet a b c).comp x hι

/-- The covariant derivative of a Jacobian column along the slice is differentiable where the
immersion is `C³`, the metric is smooth on the spacetime and its value at the point is invertible. -/
lemma connD_differentiableAt {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (g (ι x)).det ≠ 0) (a b : Fin 3) (A : Fin 4) :
    DifferentiableAt ℝ (fun y => connD g ι a b A y) x := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by norm_num)
  have hjac : ∀ (C : Fin 4) (c : Fin 3), DifferentiableAt ℝ (fun y => jac34 ι y C c) x :=
    fun C c => jac34_differentiableAt hι2 C c
  have hpd3 : DifferentiableAt ℝ (fun y => pd3 a (fun z => jac34 ι z A b) y) x :=
    pd3_differentiableAt_of_contDiffAt a (jac34_contDiffAt hι A b)
  have hG : ∀ C D : Fin 4, DifferentiableAt ℝ (fun y => christoffel g A C D (ι y)) x :=
    fun C D => christoffel_comp_differentiableAt hs hx (hι2.differentiableAt (by norm_num)) hdet A C D
  have hterm : ∀ C D : Fin 4, DifferentiableAt ℝ
      (fun y => christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b) x :=
    fun C D => ((hG C D).mul (hjac C a)).mul (hjac D b)
  have houter : DifferentiableAt ℝ
      (fun y => ∑ C : Fin 4, ∑ D : Fin 4,
        christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b) x := by
    have hsumAll := DifferentiableAt.sum (u := Finset.univ)
      (A := fun C y => ∑ D : Fin 4,
        christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b) (fun C _ => by
        have hinner := DifferentiableAt.sum (u := Finset.univ)
          (A := fun D y => christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b)
          (fun D _ => hterm C D)
        have hfun : (fun y : Coords3 => ∑ D : Fin 4,
            christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b)
            = ∑ D : Fin 4, fun y =>
              christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b := by
          funext y
          simp
        rw [hfun]
        exact hinner)
    have hfun : (fun y : Coords3 => ∑ C : Fin 4, ∑ D : Fin 4,
        christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b)
        = ∑ C : Fin 4, fun y => ∑ D : Fin 4,
          christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b := by
      funext y
      simp
    rw [hfun]
    exact hsumAll
  have hshow : connD g ι a b A = fun y => pd3 a (fun z => jac34 ι z A b) y
      + ∑ C : Fin 4, ∑ D : Fin 4,
        christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b := rfl
  rw [hshow]
  exact hpd3.add houter

noncomputable def Wmat (g : MetricField) (ι : Coords3 → Coords) (c : Fin 3) (x : Coords3) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun F A => ∑ E : Fin 4, christoffel g F E A (ι x) * jac34 ι x E c

lemma pd3_metric_matrix (hs : IsSpacetime U g) {ι : Coords3 → Coords} {x : Coords3}
    (hx : ι x ∈ U) (hι : DifferentiableAt ℝ ι x) (c : Fin 3) :
    Matrix.of (fun A B => pd3 c (fun y => g (ι y) A B) x)
      = Matrix.transpose (Wmat g ι c x) * g (ι x) + g (ι x) * Wmat g ι c x := by
  ext A B
  simp only [Matrix.of_apply]
  rw [pd3_metric_eq_christoffel_spacetime hs ι x hx hι A B c]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Wmat, Matrix.of_apply]
  have hL : (∑ E : Fin 4, (∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B
        + ∑ F : Fin 4, christoffel g F E B (ι x) * g (ι x) A F) * jac34 ι x E c)
      = (∑ E : Fin 4, ∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B * jac34 ι x E c)
        + ∑ E : Fin 4, ∑ F : Fin 4,
            christoffel g F E B (ι x) * g (ι x) A F * jac34 ι x E c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  rw [hL]
  have h1 : (∑ E : Fin 4, ∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B * jac34 ι x E c)
      = ∑ F : Fin 4, (∑ E : Fin 4, christoffel g F E A (ι x) * jac34 ι x E c) * g (ι x) F B := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun E _ => by ring
  have h2 : (∑ E : Fin 4, ∑ F : Fin 4,
          christoffel g F E B (ι x) * g (ι x) A F * jac34 ι x E c)
      = ∑ F : Fin 4, g (ι x) A F * ∑ E : Fin 4, christoffel g F E B (ι x) * jac34 ι x E c := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun E _ => by ring
  rw [h1, h2]

lemma connD_unfold (g : MetricField) (ι : Coords3 → Coords) (c a : Fin 3) (A : Fin 4)
    (x : Coords3) :
    connD g ι c a A x
      = pd3 c (fun y => jac34 ι y A a) x + (Wmat g ι c x * jac34 ι x) A a := by
  have h2 : (Wmat g ι c x * jac34 ι x) A a
      = ∑ C : Fin 4, ∑ D : Fin 4,
          christoffel g A C D (ι x) * jac34 ι x C c * jac34 ι x D a := by
    simp only [Wmat, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [connD, ← h2]

lemma sum_mul_jac34 (ι : Coords3 → Coords) (x : Coords3) (Y : Matrix (Fin 4) (Fin 4) ℝ)
    (a b : Fin 3) :
    ∑ A : Fin 4, ∑ B : Fin 4, Y A B * jac34 ι x A a * jac34 ι x B b
      = (Matrix.transpose (jac34 ι x) * Y * jac34 ι x) a b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring

lemma sum_connD_first (ι : Coords3 → Coords) (x : Coords3)
    (W G : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 3) :
    (Matrix.transpose (W * jac34 ι x) * G * jac34 ι x) a b
      = ∑ A : Fin 4, ∑ B : Fin 4, G A B * (W * jac34 ι x) A a * jac34 ι x B b := by
  have hL : (Matrix.transpose (W * jac34 ι x) * G * jac34 ι x) a b
      = ∑ B : Fin 4, ∑ A : Fin 4, (W * jac34 ι x) A a * G A B * jac34 ι x B b := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Matrix.transpose_apply]
  rw [hL, Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring

lemma sum_connD_second (ι : Coords3 → Coords) (x : Coords3)
    (W G : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 3) :
    (Matrix.transpose (jac34 ι x) * G * (W * jac34 ι x)) a b
      = ∑ A : Fin 4, ∑ B : Fin 4, G A B * jac34 ι x A a * (W * jac34 ι x) B b := by
  have hL : (Matrix.transpose (jac34 ι x) * G * (W * jac34 ι x)) a b
      = ∑ B : Fin 4, ∑ A : Fin 4, jac34 ι x A a * G A B * (W * jac34 ι x) B b := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Matrix.transpose_apply]
  rw [hL, Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring

lemma pd3_inducedMetric_eq_connD (hs : IsSpacetime U g) (ι : Coords3 → Coords) (x : Coords3)
    (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x) (c a b : Fin 3) :
    pd3 c (fun y => inducedMetric g ι y a b) x
      = ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
          (connD g ι c a A x * jac34 ι x B b + jac34 ι x A a * connD g ι c b B x) := by
  have hιd : DifferentiableAt ℝ ι x := hι.differentiableAt (by simp)
  have hg : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x) := fun A B =>
    ((hs.smooth A B).differentiableOn (by simp)).differentiableAt (hs.isOpen.mem_nhds hx)
  have hj : ∀ A : Fin 4, ∀ a : Fin 3, DifferentiableAt ℝ (fun y => jac34 ι y A a) x :=
    fun A A' => jac34_differentiableAt hι A A'
  rw [pd3_inducedMetric c a b g ι x hιd hg hj]
  have hcomp : ∀ A B : Fin 4, (∑ C : Fin 4, pd C (fun z => g z A B) (ι x) * jac34 ι x C c)
      = pd3 c (fun y => g (ι y) A B) x := fun A B =>
    (pd3_comp c (fun z => g z A B) ι x (hg A B) hιd).symm
  have hM : ∀ A B : Fin 4, pd3 c (fun y => g (ι y) A B) x
      = (Matrix.transpose (Wmat g ι c x) * g (ι x) + g (ι x) * Wmat g ι c x) A B := by
    intro A B
    have h := congrFun (congrFun (pd3_metric_matrix hs hx hιd c) A) B
    simpa [Matrix.of_apply] using h
  have hS1 : (∑ A : Fin 4, ∑ B : Fin 4,
        (∑ C : Fin 4, pd C (fun z => g z A B) (ι x) * jac34 ι x C c) *
          jac34 ι x A a * jac34 ι x B b)
      = (∑ A : Fin 4, ∑ B : Fin 4,
            g (ι x) A B * (Wmat g ι c x * jac34 ι x) A a * jac34 ι x B b)
        + ∑ A : Fin 4, ∑ B : Fin 4,
            g (ι x) A B * jac34 ι x A a * (Wmat g ι c x * jac34 ι x) B b := by
    simp only [hcomp, hM]
    rw [sum_mul_jac34 ι x
      (Matrix.transpose (Wmat g ι c x) * g (ι x) + g (ι x) * Wmat g ι c x) a b]
    have hmat : Matrix.transpose (jac34 ι x) *
        (Matrix.transpose (Wmat g ι c x) * g (ι x) + g (ι x) * Wmat g ι c x) *
          jac34 ι x
        = Matrix.transpose (Wmat g ι c x * jac34 ι x) * g (ι x) * jac34 ι x
          + Matrix.transpose (jac34 ι x) * g (ι x) * (Wmat g ι c x * jac34 ι x) := by
      rw [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
    rw [hmat, Matrix.add_apply, sum_connD_first ι x (Wmat g ι c x) (g (ι x)) a b,
      sum_connD_second ι x (Wmat g ι c x) (g (ι x)) a b]
  have hS2 : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
        (pd3 c (fun y => jac34 ι y A a) x * jac34 ι x B b
          + jac34 ι x A a * pd3 c (fun y => jac34 ι y B b) x))
      = (∑ A : Fin 4, ∑ B : Fin 4,
            g (ι x) A B * pd3 c (fun y => jac34 ι y A a) x * jac34 ι x B b)
        + ∑ A : Fin 4, ∑ B : Fin 4,
            g (ι x) A B * jac34 ι x A a * pd3 c (fun y => jac34 ι y B b) x := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring
  have hT : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
        (connD g ι c a A x * jac34 ι x B b + jac34 ι x A a * connD g ι c b B x))
      = (∑ A : Fin 4, ∑ B : Fin 4,
            g (ι x) A B * (Wmat g ι c x * jac34 ι x) A a * jac34 ι x B b
          + ∑ A : Fin 4, ∑ B : Fin 4,
              g (ι x) A B * jac34 ι x A a * (Wmat g ι c x * jac34 ι x) B b)
        + (∑ A : Fin 4, ∑ B : Fin 4,
              g (ι x) A B * pd3 c (fun y => jac34 ι y A a) x * jac34 ι x B b
            + ∑ A : Fin 4, ∑ B : Fin 4,
                g (ι x) A B * jac34 ι x A a * pd3 c (fun y => jac34 ι y B b) x) := by
    simp only [connD_unfold, mul_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring
  rw [hS1, hS2, ← hT]

/-- The chart derivative of a slice Christoffel symbol, by the product rule: the derivative of the
inverse metric times the three metric derivatives, plus the inverse metric times the derivative of
those three, with the second derivative of the metric left unevaluated.  This is the expansion the
derivative half of the Gauss bridge consumes.  It needs the slice Christoffel symbols to be
differentiable at `x`, which the identity's own hypotheses do not supply: `ContDiffAt 2` of the
immersion makes the induced metric `C¹` only, so `∂h` can have a kink at `x`, and then both `pd3`
terms of `riemann3` are Lean's junk value `0` (see `scripts/checks/check_gauss_lowered_c3.py`). -/
lemma pd3_christoffel3 (h : Field3) (x : Coords3) (a d b c : Fin 3)
    (hgi : ∀ e : Fin 3, DifferentiableAt ℝ (fun y => ginv3 h y a e) x)
    (hT : ∀ e : Fin 3, DifferentiableAt ℝ (fun y =>
      pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
        - pd3 e (fun z => h z d b) y) x) :
    pd3 c (christoffel3 h a d b) x
      = (1 / 2 : ℝ) * ∑ e : Fin 3,
          (pd3 c (fun y => ginv3 h y a e) x *
              (pd3 d (fun z => h z e b) x + pd3 b (fun z => h z d e) x
                - pd3 e (fun z => h z d b) x)
            + ginv3 h x a e *
              pd3 c (fun y => pd3 d (fun z => h z e b) y
                + pd3 b (fun z => h z d e) y - pd3 e (fun z => h z d b) y) x) := by
  have hT' : ∀ e : Fin 3, DifferentiableAt ℝ (fun y => ginv3 h y a e *
      (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
        - pd3 e (fun z => h z d b) y)) x :=
    fun e => (hgi e).mul (hT e)
  have hsum : DifferentiableAt ℝ (fun y => ∑ e : Fin 3, ginv3 h y a e *
      (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
        - pd3 e (fun z => h z d b) y)) x := by
    have hAll := DifferentiableAt.sum (u := Finset.univ)
      (A := fun e y => ginv3 h y a e *
        (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
          - pd3 e (fun z => h z d b) y)) (fun e _ => hT' e)
    have hfun : (fun y : Coords3 => ∑ e : Fin 3, ginv3 h y a e *
        (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
          - pd3 e (fun z => h z d b) y))
        = ∑ e : Fin 3, fun y => ginv3 h y a e *
          (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
            - pd3 e (fun z => h z d b) y) := by
      funext y
      simp
    rw [hfun]
    exact hAll
  have hchain : pd3 c (fun y => (1 / 2 : ℝ) * ∑ e : Fin 3, ginv3 h y a e *
      (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
        - pd3 e (fun z => h z d b) y)) x
      = (1 / 2 : ℝ) * pd3 c (fun y => ∑ e : Fin 3, ginv3 h y a e *
        (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
          - pd3 e (fun z => h z d b) y)) x := by
    rw [pd3_mul (f := fun _ : Coords3 => (1 / 2 : ℝ))
      (g := fun y => ∑ e : Fin 3, ginv3 h y a e *
        (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
          - pd3 e (fun z => h z d b) y)) (hf := differentiableAt_const _) (hg := hsum)]
    have hc : pd3 c (fun _ : Coords3 => (1 / 2 : ℝ)) x = 0 := by
      simpa using pd3_const (a := c) (c := (1 / 2 : ℝ)) (x := x)
    rw [hc, zero_mul, zero_add]
  have hstep : pd3 c (fun y => ∑ e : Fin 3, ginv3 h y a e *
      (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
        - pd3 e (fun z => h z d b) y)) x
      = ∑ e : Fin 3,
          (pd3 c (fun y => ginv3 h y a e) x *
              (pd3 d (fun z => h z e b) x + pd3 b (fun z => h z d e) x
                - pd3 e (fun z => h z d b) x)
            + ginv3 h x a e *
              pd3 c (fun y => pd3 d (fun z => h z e b) y
                + pd3 b (fun z => h z d e) y - pd3 e (fun z => h z d b) y) x) := by
    rw [pd3_sum_finset (a := c)
      (F := fun e y => ginv3 h y a e *
        (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
          - pd3 e (fun z => h z d b) y)) (x := x) (hF := fun e _ => hT' e)]
    exact Finset.sum_congr rfl fun e _ => pd3_mul c _ _ x (hgi e) (hT e)
  have hdef : christoffel3 h a d b = fun y => (1 / 2 : ℝ) * ∑ e : Fin 3,
      ginv3 h y a e * (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
        - pd3 e (fun z => h z d b) y) := rfl
  rw [hdef, hchain, hstep]

lemma connD_symm_spacetime (hs : IsSpacetime U g) {ι : Coords3 → Coords} {x : Coords3} (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x) (a b : Fin 3) (A : Fin 4) :
    connD g ι a b A x = connD g ι b a A x := by
  simp only [connD]
  rw [pd3_jac34_comm a b ι A x hι]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
  rw [christoffel_symm_spacetime hs hx A D C]
  ring

lemma sum_metric_swap (hs : IsSpacetime U g) (ι : Coords3 → Coords) {x : Coords3}
    (hx : ι x ∈ U) (f j : Fin 4 → ℝ) :
    ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (f A * j B)
      = ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (j A * f B) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [metric_symm hs hx B A]
  ring

lemma gauss_secondFundForm (hs : IsSpacetime U g) (ι : Coords3 → Coords) (x : Coords3)
    (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x) (a b d : Fin 3) :
    2 * ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (connD g ι a b A x * jac34 ι x B d)
      = pd3 a (fun y => inducedMetric g ι y b d) x
        + pd3 b (fun y => inducedMetric g ι y a d) x
        - pd3 d (fun y => inducedMetric g ι y a b) x := by
  rw [pd3_inducedMetric_eq_connD hs ι x hx hι a b d,
    pd3_inducedMetric_eq_connD hs ι x hx hι b a d,
    pd3_inducedMetric_eq_connD hs ι x hx hι d a b]
  have hs1 : ∀ A : Fin 4, connD g ι b a A x = connD g ι a b A x :=
    fun A => connD_symm_spacetime hs hx hι b a A
  have hs2 : ∀ A : Fin 4, connD g ι d a A x = connD g ι a d A x :=
    fun A => connD_symm_spacetime hs hx hι d a A
  have hs3 : ∀ A : Fin 4, connD g ι d b A x = connD g ι b d A x :=
    fun A => connD_symm_spacetime hs hx hι d b A
  simp only [hs1, hs2, hs3, mul_add, Finset.sum_add_distrib]
  rw [sum_metric_swap hs ι hx (fun A => connD g ι a d A x) (fun B => jac34 ι x B b)]
  ring

lemma pd3_congr {a : Fin 3} {f f' : Coords3 → ℝ} {x : Coords3} (h : f =ᶠ[𝓝 x] f') :
    pd3 a f x = pd3 a f' x := by
  simp only [pd3]
  rw [h.fderiv_eq]

lemma inducedMetric_isUnit_det_slice {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) :
    IsUnit (inducedMetric g ι x).det := by
  have hJ : Function.Injective (Matrix.mulVec (jac34 ι x)) := by
    intro u v huv
    by_contra hne
    have hsub : u - v ≠ 0 := sub_ne_zero.2 hne
    have h0 := himm (u - v) hsub
    rw [Matrix.mulVec_sub, huv, sub_self] at h0
    exact h0 rfl
  have hG : IsUnit (g (ι x)).det := isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)
  have hsym : Matrix.transpose (g (ι x)) = g (ι x) :=
    isLorentzianMatrix_symm (hs.lorentzian (ι x) hx)
  have hnorm' := mulVec_transpose_mul_eq_zero hs ι n x hx hnorm
  have hunit' : dotProduct (n x) (Matrix.mulVec (g (ι x)) (n x)) = -1 := by
    rw [← gip_eq_dotProduct]
    exact hunit
  exact inducedMetric_isUnit_det hG hsym hJ hnorm' hunit' (inducedMetric_eq_mul g ι x)

lemma sum_ginv3_mul_inducedMetric {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (d e : Fin 3) :
    ∑ c : Fin 3, ginv3 (inducedMetric g ι) x c e * inducedMetric g ι x d c
      = if d = e then 1 else 0 := by
  have hh : IsUnit (inducedMetric g ι x).det :=
    inducedMetric_isUnit_det_slice hs ι n x hx himm hnorm hunit
  have h := Matrix.mul_nonsing_inv (inducedMetric g ι x) hh
  have hde := congrFun (congrFun h d) e
  simpa [ginv3, Matrix.mul_apply, Matrix.one_apply, mul_comm] using hde

lemma christoffel3_contract {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b d : Fin 3) :
    ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x d c
      = (1 / 2 : ℝ) * (pd3 a (fun y => inducedMetric g ι y d b) x
          + pd3 b (fun y => inducedMetric g ι y a d) x
          - pd3 d (fun y => inducedMetric g ι y a b) x) := by
  have h1 : ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x d c
      = (1 / 2 : ℝ) * ∑ c : Fin 3, (∑ e : Fin 3, ginv3 (inducedMetric g ι) x c e *
            (pd3 a (fun y => inducedMetric g ι y e b) x
              + pd3 b (fun y => inducedMetric g ι y a e) x
              - pd3 e (fun y => inducedMetric g ι y a b) x)) *
          inducedMetric g ι x d c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [christoffel3]
    ring
  have h2 : (1 / 2 : ℝ) * ∑ c : Fin 3, (∑ e : Fin 3, ginv3 (inducedMetric g ι) x c e *
          (pd3 a (fun y => inducedMetric g ι y e b) x
            + pd3 b (fun y => inducedMetric g ι y a e) x
            - pd3 e (fun y => inducedMetric g ι y a b) x)) *
        inducedMetric g ι x d c
      = (1 / 2 : ℝ) * ∑ e : Fin 3,
          (∑ c : Fin 3, ginv3 (inducedMetric g ι) x c e * inducedMetric g ι x d c) *
            (pd3 a (fun y => inducedMetric g ι y e b) x
              + pd3 b (fun y => inducedMetric g ι y a e) x
              - pd3 e (fun y => inducedMetric g ι y a b) x) := by
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => by ring
  have h3 : (1 / 2 : ℝ) * ∑ e : Fin 3,
        (∑ c : Fin 3, ginv3 (inducedMetric g ι) x c e * inducedMetric g ι x d c) *
          (pd3 a (fun y => inducedMetric g ι y e b) x
            + pd3 b (fun y => inducedMetric g ι y a e) x
            - pd3 e (fun y => inducedMetric g ι y a b) x)
      = (1 / 2 : ℝ) * (pd3 a (fun y => inducedMetric g ι y d b) x
          + pd3 b (fun y => inducedMetric g ι y a d) x
          - pd3 d (fun y => inducedMetric g ι y a b) x) := by
    have hdelta : ∀ e : Fin 3, (∑ c : Fin 3,
        ginv3 (inducedMetric g ι) x c e * inducedMetric g ι x d c) = if d = e then 1 else 0 :=
      fun e => sum_ginv3_mul_inducedMetric hs ι n x hx himm hnorm hunit d e
    simp only [hdelta]
    congr 1
    simp [Finset.sum_ite_eq]
  exact h1.trans (h2.trans h3)

theorem gauss_relation {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b d : Fin 3) :
    ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (connD g ι a b A x * jac34 ι x B d)
      = ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x c d := by
  have h2 := gauss_secondFundForm hs ι x hx hι a b d
  have hcc := christoffel3_contract hs ι n x hx himm hnorm hunit a b d
  have hsym1 : ∀ c : Fin 3, inducedMetric g ι x c d = inducedMetric g ι x d c :=
    fun c => inducedMetric_symm hs ι x hx c d
  have hR : (∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x c d)
      = (1 / 2 : ℝ) * (pd3 a (fun y => inducedMetric g ι y d b) x
          + pd3 b (fun y => inducedMetric g ι y a d) x
          - pd3 d (fun y => inducedMetric g ι y a b) x) := by
    rw [← hcc]
    exact Finset.sum_congr rfl fun c _ => by rw [hsym1 c]
  have hsym2 : pd3 a (fun y => inducedMetric g ι y b d) x
      = pd3 a (fun y => inducedMetric g ι y d b) x := by
    refine pd3_congr ?_
    have hcont : ContinuousAt ι x := ContDiffAt.continuousAt hι
    filter_upwards [hcont.eventually_mem (hs.isOpen.mem_nhds hx)] with y hy
    exact inducedMetric_symm hs ι y hy b d
  rw [hR, ← hsym2]
  linarith

lemma gauss_formula {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b : Fin 3) (A : Fin 4) :
    connD g ι a b A x
      = (∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * jac34 ι x A c)
        + secondFundForm g ι n x a b * n x A := by
  have hgdet : IsUnit (g (ι x)).det := isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)
  have hhdet : IsUnit (inducedMetric g ι x).det :=
    inducedMetric_isUnit_det_slice hs ι n x hx himm hnorm hunit
  set v : Fin 4 → ℝ := fun A => connD g ι a b A x with hv
  set cc : Fin 3 → ℝ := fun c => christoffel3 (inducedMetric g ι) c a b x with hcc
  -- the ambient metric contracted with the normal and the Jacobian columns
  have h1 : Matrix.mulVec (Matrix.transpose (jac34 ι x)) (Matrix.mulVec (g (ι x)) v)
      = Matrix.mulVec (inducedMetric g ι x) cc := by
    funext e
    have hgr := gauss_relation hs ι n x hx hι himm hnorm hunit a b e
    have hL : (∑ i : Fin 4, jac34 ι x i e * (∑ j : Fin 4, g (ι x) i j * v j))
        = ∑ j : Fin 4, ∑ i : Fin 4, g (ι x) j i * (v j * jac34 ι x i e) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [metric_symm hs hx j i]
      ring
    have hR : (∑ i : Fin 3,
          inducedMetric g ι x e i * christoffel3 (inducedMetric g ι) i a b x)
        = ∑ i : Fin 3,
            christoffel3 (inducedMetric g ι) i a b x * inducedMetric g ι x i e := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inducedMetric_symm hs ι x hx e i]
      ring
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hcc]
    rw [hL, hR, ← hgr]
  -- the induced inverse undoes the induced metric
  have h2 : Matrix.mulVec (ginv3 (inducedMetric g ι) x)
      (Matrix.mulVec (inducedMetric g ι x) cc) = cc := by
    rw [Matrix.mulVec_mulVec, ginv3,
      Matrix.nonsing_inv_mul (inducedMetric g ι x) hhdet, Matrix.one_mulVec]
  -- the explicit inverse of the ambient metric
  have h3 : ginv g (ι x)
      = jac34 ι x * ginv3 (inducedMetric g ι) x * Matrix.transpose (jac34 ι x)
        - Matrix.vecMulVec (n x) (n x) := by
    simpa [ginv3] using ginv_eq_inducedMetric_sub hs ι n x hx himm hnorm hunit
  have h4 : Matrix.mulVec (ginv g (ι x)) (Matrix.mulVec (g (ι x)) v) = v := by
    rw [Matrix.mulVec_mulVec, ginv,
      Matrix.nonsing_inv_mul (g (ι x)) hgdet, Matrix.one_mulVec]
  -- the normal component is minus the second fundamental form
  have hvn : dotProduct (n x) (Matrix.mulVec (g (ι x)) v)
      = - secondFundForm g ι n x a b := by
    rw [secondFundForm_eq_connD, neg_neg]
    have hL : (∑ i : Fin 4, n x i * (∑ j : Fin 4, g (ι x) i j * connD g ι a b j x))
        = ∑ j : Fin 4, ∑ i : Fin 4, g (ι x) j i * (connD g ι a b j x * n x i) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [metric_symm hs hx j i]
      ring
    simp only [dotProduct, Matrix.mulVec, hv]
    rw [hL]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hvec : (Matrix.mulVec (Matrix.vecMulVec (n x) (n x))
        (Matrix.mulVec (g (ι x)) v)) A
      = n x A * (dotProduct (n x) (Matrix.mulVec (g (ι x)) v)) := by
    rw [Matrix.vecMulVec_mulVec]
    simp
  -- the tangential part is the induced connection
  have hJ : (Matrix.mulVec
        (jac34 ι x * ginv3 (inducedMetric g ι) x * Matrix.transpose (jac34 ι x))
        (Matrix.mulVec (g (ι x)) v)) A
      = (Matrix.mulVec (jac34 ι x) cc) A := by
    have e1 : Matrix.mulVec (jac34 ι x) (Matrix.mulVec (ginv3 (inducedMetric g ι) x)
          (Matrix.mulVec (Matrix.transpose (jac34 ι x)) (Matrix.mulVec (g (ι x)) v)))
        = Matrix.mulVec
          (jac34 ι x * ginv3 (inducedMetric g ι) x * Matrix.transpose (jac34 ι x))
          (Matrix.mulVec (g (ι x)) v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [← e1, h1, h2]
  calc connD g ι a b A x
      = v A := by rw [hv]
    _ = (Matrix.mulVec (ginv g (ι x)) (Matrix.mulVec (g (ι x)) v)) A := by rw [h4]
    _ = (Matrix.mulVec (jac34 ι x * ginv3 (inducedMetric g ι) x * Matrix.transpose (jac34 ι x))
            (Matrix.mulVec (g (ι x)) v)) A
          - (Matrix.mulVec (Matrix.vecMulVec (n x) (n x))
              (Matrix.mulVec (g (ι x)) v)) A := by
          rw [h3, Matrix.sub_mulVec, Pi.sub_apply]
    _ = (Matrix.mulVec (jac34 ι x) cc) A
          - n x A * (dotProduct (n x) (Matrix.mulVec (g (ι x)) v)) := by
          rw [hJ, hvec]
    _ = (∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * jac34 ι x A c)
          + secondFundForm g ι n x a b * n x A := by
          rw [hvn]
          have hsum : (Matrix.mulVec (jac34 ι x) cc) A
              = ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * jac34 ι x A c := by
            simp only [Matrix.mulVec, dotProduct, hcc]
            exact Finset.sum_congr rfl fun c _ => by ring
          rw [hsum]
          ring

lemma gip_smul (g : MetricField) (x : Coords) (c : ℝ) (u v : Coords) :
    gip g x (c • u) v = c * gip g x u v := by
  simp only [gip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma gip_smul_right (g : MetricField) (x : Coords) (c : ℝ) (u v : Coords) :
    gip g x u (c • v) = c * gip g x u v := by
  simp only [gip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The second covariant derivative of the frame along the slice: `∇_c ∇_d J_b`, the covariant
derivative of `connD` itself.  This is the object the commutator identity is stated with; both the
Codazzi equation and the second-order Gauss identity are consequences of that identity, which is why
neither can be assembled without it. -/
noncomputable def connDD (g : MetricField) (ι : Coords3 → Coords) (c d b : Fin 3) (A : Fin 4)
    (x : Coords3) : ℝ :=
  pd3 c (fun y => connD g ι d b A y) x
    + ∑ F : Fin 4, Wmat g ι c x A F * connD g ι d b F x

/-- The second covariant derivative is the first one applied to the first: no new data enters, only
the chart derivative and the connection matrix. -/
lemma connDD_eq (g : MetricField) (ι : Coords3 → Coords) (c d b : Fin 3) (A : Fin 4)
    (x : Coords3) :
    connDD g ι c d b A x
      = pd3 c (fun y => connD g ι d b A y) x
        + ∑ F : Fin 4, Wmat g ι c x A F * connD g ι d b F x := rfl

/-- The derivative of the Jacobian in the slice direction `c`, as a `4 × 3` matrix. -/
noncomputable def Dmat (_g : MetricField) (ι : Coords3 → Coords) (c : Fin 3) (x : Coords3) :
    Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun A b => pd3 c (fun y => jac34 ι y A b) x

/-- The derivative of the connection matrix `Wmat g ι c` in the slice direction `a`. -/
noncomputable def dW (g : MetricField) (ι : Coords3 → Coords) (a c : Fin 3) (x : Coords3) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun A F => pd3 a (fun y => Wmat g ι c y A F) x

/-- The connection matrix of the slice is differentiable where the immersion is `C²`, the metric is
smooth and its value at the point is invertible. -/
lemma Wmat_differentiableAt {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hdet : (g (ι x)).det ≠ 0) (c : Fin 3) (A F : Fin 4) :
    DifferentiableAt ℝ (fun y => Wmat g ι c y A F) x := by
  have hιd : DifferentiableAt ℝ ι x := hι.differentiableAt (by norm_num)
  have hterm : ∀ E : Fin 4, DifferentiableAt ℝ
      (fun y => christoffel g A E F (ι y) * jac34 ι y E c) x :=
    fun E => (christoffel_comp_differentiableAt hs hx hιd hdet A E F).mul
      (jac34_differentiableAt hι E c)
  have hall := DifferentiableAt.sum (u := Finset.univ)
    (A := fun E y => christoffel g A E F (ι y) * jac34 ι y E c) (fun E _ => hterm E)
  have hfun : (fun y => Wmat g ι c y A F)
      = ∑ E : Fin 4, fun y => christoffel g A E F (ι y) * jac34 ι y E c := by
    funext y
    simp [Wmat, Matrix.of_apply]
  rw [hfun]
  exact hall

/-- `connD` in matrix form is `Dmat + Wmat * jac34`. -/
lemma connDMat_eq (g : MetricField) (ι : Coords3 → Coords) (c : Fin 3) (x : Coords3) :
    connDMat g ι c x = Dmat g ι c x + Wmat g ι c x * jac34 ι x := by
  ext A b
  simp only [connDMat, Dmat, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, connD_unfold]

/-- The derivative of `connD` in matrix form: the derivative acts on the Jacobian derivative, on the
connection matrix and on the Jacobian.  This is the product rule `connD = Dmat + Wmat * jac34`. -/
lemma pd3_connDMat_eq {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3}
    (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (g (ι x)).det ≠ 0) (a c : Fin 3) :
    (Matrix.of fun (A : Fin 4) (b : Fin 3) => pd3 a (fun y => connD g ι c b A y) x)
      = (Matrix.of fun (A : Fin 4) (b : Fin 3) => pd3 a (fun y => (Dmat g ι c y) A b) x)
        + dW g ι a c x * jac34 ι x + Wmat g ι c x * Dmat g ι a x := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by norm_num)
  ext A b
  simp only [Matrix.of_apply, Matrix.add_apply]
  have hcongr : (fun y => connD g ι c b A y)
      = fun y => (Dmat g ι c y) A b + (Wmat g ι c y * jac34 ι y) A b := by
    funext y
    simp only [Dmat, connD_unfold, Matrix.of_apply]
  have h1 : DifferentiableAt ℝ (fun y => (Dmat g ι c y) A b) x := by
    simpa [Dmat] using pd3_differentiableAt_of_contDiffAt c (jac34_contDiffAt hι A b)
  have h2 : DifferentiableAt ℝ (fun y => (Wmat g ι c y * jac34 ι y) A b) x := by
    have hsum := DifferentiableAt.sum (u := Finset.univ)
      (A := fun F y => Wmat g ι c y A F * jac34 ι y F b)
      (fun F _ => (Wmat_differentiableAt hs hx hι2 hdet c A F).mul
        (jac34_differentiableAt hι2 F b))
    have hfun : (fun y => (Wmat g ι c y * jac34 ι y) A b)
        = ∑ F : Fin 4, fun y => Wmat g ι c y A F * jac34 ι y F b := by
      funext y
      simp [Matrix.mul_apply]
    rwa [hfun]
  have hWJ : pd3 a (fun y => (Wmat g ι c y * jac34 ι y) A b) x
      = (dW g ι a c x * jac34 ι x) A b + (Wmat g ι c x * Dmat g ι a x) A b := by
    have hentry : (fun y => (Wmat g ι c y * jac34 ι y) A b)
        = fun y => ∑ F : Fin 4, Wmat g ι c y A F * jac34 ι y F b := by
      funext y
      simp [Matrix.mul_apply]
    have hdiff : ∀ F : Fin 4,
        DifferentiableAt ℝ (fun y => Wmat g ι c y A F * jac34 ι y F b) x :=
      fun F => (Wmat_differentiableAt hs hx hι2 hdet c A F).mul (jac34_differentiableAt hι2 F b)
    rw [hentry, pd3_sum_finset (a := a)
      (F := fun F y => Wmat g ι c y A F * jac34 ι y F b) (x := x) (hF := fun F _ => hdiff F)]
    rw [Finset.sum_congr rfl (fun F (_ : F ∈ (Finset.univ : Finset (Fin 4))) =>
      pd3_mul (a := a) (f := fun y => Wmat g ι c y A F) (g := fun y => jac34 ι y F b)
        (hf := Wmat_differentiableAt hs hx hι2 hdet c A F) (hg := jac34_differentiableAt hι2 F b))]
    rw [Finset.sum_add_distrib, Matrix.mul_apply, Matrix.mul_apply]
    simp only [dW, Dmat, Matrix.of_apply]
  rw [hcongr, pd3_add a _ _ x h1 h2, hWJ]
  ring

/-- The two orders of the derivative of the Jacobian derivative agree: mixed chart derivatives of a
`C²` field commute, and `∂_b ι` is `C²` because `ι` is `C³`. -/
lemma pd3_Dmat_comm {ι : Coords3 → Coords} {x : Coords3} (hι : ContDiffAt ℝ 3 ι x)
    (a d : Fin 3) :
    (Matrix.of fun (A : Fin 4) (b : Fin 3) => pd3 a (fun y => (Dmat g ι d y) A b) x)
      = (Matrix.of fun (A : Fin 4) (b : Fin 3) => pd3 d (fun y => (Dmat g ι a y) A b) x) := by
  ext A b
  simp only [Matrix.of_apply, Dmat]
  exact pd3_pd3_comm (a := a) (b := d) (f := fun z => jac34 ι z A b) x (jac34_contDiffAt hι A b)

/-- The curvature matrix of the pulled-back connection: the derivative of the connection matrix plus
its quadratic commutator. -/
noncomputable def curvW (g : MetricField) (ι : Coords3 → Coords) (a d : Fin 3) (x : Coords3) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  dW g ι a d x - dW g ι d a x
    + (Wmat g ι a x * Wmat g ι d x - Wmat g ι d x * Wmat g ι a x)

/-- The commutator of the second covariant derivative is the curvature matrix times the Jacobian.
This is `(∇_a ∇_d J_b - ∇_d ∇_a J_b)` computed in the frame: the second derivatives of the immersion
cancel against each other, the two cross terms of the product rule cancel, and the derivative and
quadratic parts of the connection's curvature remain. -/
lemma connDD_sub_eq_curvW {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (g (ι x)).det ≠ 0) (a d : Fin 3) :
    (Matrix.of fun (A : Fin 4) (b : Fin 3) => connDD g ι a d b A x)
        - (Matrix.of fun (A : Fin 4) (b : Fin 3) => connDD g ι d a b A x)
      = curvW g ι a d x * jac34 ι x := by
  have hconn : ∀ p q : Fin 3,
      (Matrix.of fun (A : Fin 4) (b : Fin 3) => connDD g ι p q b A x)
        = (Matrix.of fun (A : Fin 4) (b : Fin 3) => pd3 p (fun y => connD g ι q b A y) x)
          + Wmat g ι p x * connDMat g ι q x := by
    intro p q
    ext A b
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.of_apply, connDD_eq]
    rfl
  rw [hconn a d, hconn d a,
    pd3_connDMat_eq hs hx hι hdet a d, pd3_connDMat_eq hs hx hι hdet d a,
    connDMat_eq g ι d x, connDMat_eq g ι a x, pd3_Dmat_comm (g := g) hι a d, curvW]
  ext A b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add,
    Matrix.mul_assoc]
  ring

/-- The commutator of the second covariant derivative, entrywise. -/
lemma connDD_sub_eq_curvW_apply {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (g (ι x)).det ≠ 0) (a d b : Fin 3) (A : Fin 4) :
    connDD g ι a d b A x - connDD g ι d a b A x = (curvW g ι a d x * jac34 ι x) A b := by
  have h := congrFun (congrFun (connDD_sub_eq_curvW hs hx hι hdet a d) A) b
  simpa [Matrix.sub_apply] using h

end WeakCosmicCensorship
end

/-! ## from `GaussQuadratic` -/
section
open Set
open StrongCosmicCensorship
open scoped Matrix
namespace WeakCosmicCensorship
/-- The ambient pairing is additive in its first argument. -/
lemma gip_add_left (g : MetricField) (x : Coords) (u v w : Coords) :
    gip g x (u + v) w = gip g x u w + gip g x v w := by
  simp only [gip, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- The ambient pairing is additive in its second argument. -/
lemma gip_add_right (g : MetricField) (x : Coords) (u v w : Coords) :
    gip g x u (v + w) = gip g x u v + gip g x u w := by
  simp only [gip, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The ambient pairing is symmetric, because the metric is. -/
lemma gip_comm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g) (x : Coords)
    (hx : x ∈ U) (u v : Coords) : gip g x u v = gip g x v u := by
  simp only [gip]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [metric_symm hs hx a b]
  ring

/-- The unit normal is `g`-orthogonal to every Jacobian column. -/
lemma gip_normal_jac {U : Set Coords} {g : MetricField} (_hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (_hx : ι x ∈ U)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0) (b : Fin 3) :
    gip g (ι x) (n x) (fun A => jac34 ι x A b) = 0 := by
  simpa only [gip] using hnorm b

/-- Pairing a vector with a vector in the span of the frame, as a sum over the frame columns. -/
lemma gip_mulVec_right {U : Set Coords} {g : MetricField} (_hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (_hx : ι x ∈ U) (u : Coords) (Y : Fin 3 → ℝ) :
    gip g (ι x) u ((jac34 ι x).mulVec Y)
      = ∑ e : Fin 3, Y e * gip g (ι x) u (fun A => jac34 ι x A e) := by
  simp only [gip, Matrix.mulVec, dotProduct, Finset.mul_sum]
  set F : Fin 4 → Fin 4 → Fin 3 → ℝ := fun a b e => g (ι x) a b * u a * (jac34 ι x b e * Y e)
    with hF
  set G : Fin 3 → Fin 4 → Fin 4 → ℝ := fun e a b => Y e * (g (ι x) a b * u a * jac34 ι x b e)
    with hG
  calc (∑ a, ∑ b, ∑ e, F a b e)
      = ∑ b, ∑ a, ∑ e, F a b e := Finset.sum_comm
    _ = ∑ b, ∑ e, ∑ a, F a b e := by
          exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ e, ∑ b, ∑ a, F a b e := Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ b, F a b e := by
          exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ b, G e a b := by
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => ?_
          simp only [hF, hG]
          ring

/-- Two frame columns pair to the induced metric. -/
lemma gip_jac_cols {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (f e : Fin 3) :
    gip g (ι x) (fun A => jac34 ι x A f) (fun A => jac34 ι x A e)
      = inducedMetric g ι x e f := by
  simp only [gip, inducedMetric, Matrix.of_apply]
  set F : Fin 4 → Fin 4 → ℝ := fun a b => g (ι x) a b * jac34 ι x a f * jac34 ι x b e with hF
  set G : Fin 4 → Fin 4 → ℝ := fun a b => g (ι x) a b * jac34 ι x a e * jac34 ι x b f with hG
  calc (∑ a, ∑ b, F a b)
      = ∑ b, ∑ a, F a b := Finset.sum_comm (f := fun x y => F x y)
    _ = ∑ a, ∑ b, G a b := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          simp only [hF, hG]
          rw [metric_symm hs hx y x]
          ring

/-- Pairing a vector in the span of the frame with one frame column. -/
lemma gip_jac_mulVec_col {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (X : Fin 3 → ℝ) (f : Fin 3) :
    gip g (ι x) ((jac34 ι x).mulVec X) (fun A => jac34 ι x A f)
      = ∑ e : Fin 3, X e * inducedMetric g ι x e f := by
  rw [gip_comm hs (ι x) hx, gip_mulVec_right hs ι x hx]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [gip_jac_cols hs ι x hx f e]

/-- The quadratic content of the Gauss equation in frame form: the ambient pairing of two
covariant derivatives of the frame is the slice pairing of the two induced Christoffel columns
minus the product of the two second fundamental form entries.

Nothing is differentiated here, so `ContDiffAt ℝ 2` of the embedding suffices, which is what the
Gauss-curvature target assumes. -/
lemma gip_connD_connD {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (c a d b : Fin 3) :
    gip g (ι x) (fun A => connD g ι c a A x) (fun B => connD g ι d b B x)
      = (∑ e : Fin 3, ∑ f : Fin 3, christoffel3 (inducedMetric g ι) e c a x *
            inducedMetric g ι x e f * christoffel3 (inducedMetric g ι) f d b x)
        - secondFundForm g ι n x c a * secondFundForm g ι n x d b := by
  set X : Fin 3 → ℝ := fun e => christoffel3 (inducedMetric g ι) e c a x with hX
  set Y : Fin 3 → ℝ := fun f => christoffel3 (inducedMetric g ι) f d b x with hY
  set k1 : ℝ := secondFundForm g ι n x c a with hk1
  set k2 : ℝ := secondFundForm g ι n x d b with hk2
  have hv : (fun A => connD g ι c a A x) = (jac34 ι x).mulVec X + k1 • (n x) := by
    funext A
    have hmv : ((jac34 ι x).mulVec X) A = ∑ e : Fin 3, X e * jac34 ι x A e := by
      simp only [Matrix.mulVec]
      exact Finset.sum_congr rfl fun e _ => mul_comm _ _
    have hsl : (k1 • (n x)) A = k1 * n x A := rfl
    rw [Pi.add_apply, hmv, hsl, hk1, hX]
    exact gauss_formula hs ι n x hx hι himm hnorm hunit c a A
  have hw : (fun B => connD g ι d b B x) = (jac34 ι x).mulVec Y + k2 • (n x) := by
    funext B
    have hmv : ((jac34 ι x).mulVec Y) B = ∑ f : Fin 3, Y f * jac34 ι x B f := by
      simp only [Matrix.mulVec]
      exact Finset.sum_congr rfl fun f _ => mul_comm _ _
    have hsl : (k2 • (n x)) B = k2 * n x B := rfl
    rw [Pi.add_apply, hmv, hsl, hk2, hY]
    exact gauss_formula hs ι n x hx hι himm hnorm hunit d b B
  have hcross1 : gip g (ι x) ((jac34 ι x).mulVec X) (n x) = 0 := by
    rw [gip_comm hs (ι x) hx, gip_mulVec_right hs ι x hx]
    exact Finset.sum_eq_zero fun e _ => by
      rw [gip_normal_jac hs ι n x hx hnorm e, mul_zero]
  have hcross2 : gip g (ι x) (n x) ((jac34 ι x).mulVec Y) = 0 := by
    rw [gip_mulVec_right hs ι x hx]
    exact Finset.sum_eq_zero fun f _ => by
      rw [gip_normal_jac hs ι n x hx hnorm f, mul_zero]
  have hjj : gip g (ι x) ((jac34 ι x).mulVec X) ((jac34 ι x).mulVec Y)
      = ∑ e : Fin 3, ∑ f : Fin 3, X e * inducedMetric g ι x e f * Y f := by
    rw [gip_mulVec_right hs ι x hx]
    set F : Fin 3 → Fin 3 → ℝ := fun f e => Y f * (X e * inducedMetric g ι x e f) with hF
    set G : Fin 3 → Fin 3 → ℝ := fun e f => X e * inducedMetric g ι x e f * Y f with hG
    calc (∑ f, Y f * gip g (ι x) ((jac34 ι x).mulVec X) (fun A => jac34 ι x A f))
        = ∑ f, ∑ e, F f e := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [gip_jac_mulVec_col hs ι x hx X f, Finset.mul_sum]
      _ = ∑ e, ∑ f, F f e := Finset.sum_comm (f := fun x y => F x y)
      _ = ∑ e, ∑ f, G e f := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          simp only [hF, hG]
          ring
  rw [hv, hw, gip_add_left, gip_add_right, gip_add_right,
    gip_smul, gip_smul, gip_smul_right, gip_smul_right]
  rw [hjj, hcross1, hcross2, hunit, hX, hY]
  ring

end WeakCosmicCensorship

/-! ## from `Weingarten` -/
section
open Set Filter Topology
open StrongCosmicCensorship
open scoped Matrix
namespace WeakCosmicCensorship
variable {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {n : Coords3 → Coords}
  {x : Coords3}
end WeakCosmicCensorship
end

/-! ## from `PairExchange` -/
section
open Set StrongCosmicCensorship
namespace WeakCosmicCensorship
end WeakCosmicCensorship
end

/-! ## from `Symmetry` -/
section
open Filter Set Topology StrongCosmicCensorship
namespace WeakCosmicCensorship
end WeakCosmicCensorship
end

/-! ## from `PairChart` -/
section
open Set StrongCosmicCensorship
namespace WeakCosmicCensorship
end WeakCosmicCensorship
end

/-! ## from `GaussCodazzi` -/
section
open Set Filter Topology
open StrongCosmicCensorship
open scoped Matrix
namespace WeakCosmicCensorship
/-- The derivative of the connection matrix along a slice direction, expanded through the product
rule and the chain rule: the derivative acts on the ambient Christoffel symbol through the frame,
and on the frame column itself. -/
lemma dW_apply {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3}
    (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (g (ι x)).det ≠ 0) (a d : Fin 3) (A F : Fin 4) :
    dW g ι a d x A F
      = (∑ E : Fin 4,
          (∑ C : Fin 4, pd C (christoffel g A E F) (ι x) * jac34 ι x C a)
            * jac34 ι x E d)
        + ∑ E : Fin 4, christoffel g A E F (ι x) * pd3 a (fun y => jac34 ι y E d) x := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by norm_num)
  have hιd : DifferentiableAt ℝ ι x := hι.differentiableAt (by norm_num)
  have hG : ∀ E : Fin 4, DifferentiableAt ℝ (fun y => christoffel g A E F (ι y)) x :=
    fun E => christoffel_comp_differentiableAt hs hx hιd hdet A E F
  have hJ : ∀ E : Fin 4, DifferentiableAt ℝ (fun y => jac34 ι y E d) x :=
    fun E => jac34_differentiableAt hι2 E d
  show pd3 a (fun y => Wmat g ι d y A F) x
      = (∑ E : Fin 4,
          (∑ C : Fin 4, pd C (christoffel g A E F) (ι x) * jac34 ι x C a)
            * jac34 ι x E d)
        + ∑ E : Fin 4, christoffel g A E F (ι x) * pd3 a (fun y => jac34 ι y E d) x
  have hfun : (fun y => Wmat g ι d y A F)
      = fun y => ∑ E : Fin 4, christoffel g A E F (ι y) * jac34 ι y E d := by
    funext y
    rfl
  rw [hfun, pd3_sum_finset (a := a)
    (F := fun E y => christoffel g A E F (ι y) * jac34 ι y E d) (x := x)
    (hF := fun E _ => (hG E).mul (hJ E)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [pd3_mul (f := fun y => christoffel g A E F (ι y)) (g := fun y => jac34 ι y E d)
    (hf := hG E) (hg := hJ E),
    pd3_comp (a := a) (φ := christoffel g A E F) (ι := ι) (x := x)
      (hφ := christoffel_differentiableAt g
        (fun p q => ((hs.smooth p q).contDiffAt (hs.isOpen.mem_nhds hx)).of_le (by exact WithTop.coe_le_coe.mpr le_top))
        hdet A E F) (hι := hιd)]

/-- Rotating a triple sum over `Fin 4`: the outermost index moves to the innermost position. -/
lemma sum3_rotate_gc (f : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f a b c)
      = ∑ b : Fin 4, ∑ c : Fin 4, ∑ a : Fin 4, f a b c := by
  rw [Finset.sum_comm (f := fun a b => ∑ c : Fin 4, f a b c)]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- The product of two connection matrices, as a frame contraction: the first frame column carries
the `c` direction and the second the `d` direction, and the two ambient Christoffel symbols are
contracted in the middle index. -/
lemma Wmat_mul_apply (g : MetricField) (ι : Coords3 → Coords) (x : Coords3)
    (c d : Fin 3) (A F : Fin 4) :
    (Wmat g ι c x * Wmat g ι d x) A F
      = ∑ B : Fin 4, ∑ E : Fin 4, jac34 ι x B c * jac34 ι x E d *
          (∑ G : Fin 4,
            christoffel g A B G (ι x) * christoffel g G E F (ι x)) := by
  have hWc : ∀ k : Fin 4, Wmat g ι c x A k
      = ∑ D : Fin 4, christoffel g A D k (ι x) * jac34 ι x D c := fun k => rfl
  have hWd : ∀ k : Fin 4, Wmat g ι d x k F
      = ∑ C : Fin 4, christoffel g k C F (ι x) * jac34 ι x C d := fun k => rfl
  rw [Matrix.mul_apply]
  calc ∑ k : Fin 4, Wmat g ι c x A k * Wmat g ι d x k F
      = ∑ k : Fin 4,
          (∑ D : Fin 4, christoffel g A D k (ι x) * jac34 ι x D c)
            * (∑ C : Fin 4, christoffel g k C F (ι x) * jac34 ι x C d) :=
        Finset.sum_congr rfl fun k _ => by rw [hWc k, hWd k]
    _ = ∑ k : Fin 4, ∑ D : Fin 4, ∑ C : Fin 4,
          christoffel g A D k (ι x) * jac34 ι x D c
            * (christoffel g k C F (ι x) * jac34 ι x C d) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul_sum]
    _ = ∑ D : Fin 4, ∑ C : Fin 4, ∑ k : Fin 4,
          christoffel g A D k (ι x) * jac34 ι x D c
            * (christoffel g k C F (ι x) * jac34 ι x C d) :=
        sum3_rotate_gc (fun k D C =>
          christoffel g A D k (ι x) * jac34 ι x D c
            * (christoffel g k C F (ι x) * jac34 ι x C d))
    _ = ∑ B : Fin 4, ∑ E : Fin 4, jac34 ι x B c * jac34 ι x E d *
          (∑ G : Fin 4,
            christoffel g A B G (ι x) * christoffel g G E F (ι x)) := by
        refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun E _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun G _ => ?_
        ring

/-- Reindexing a fourfold sum by the permutation that swaps the first and third indices. -/
def perm13 (x : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (x.2.2.1, x.2.1, x.1, x.2.2.2)

def perm13Equiv : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4) where
  toFun := perm13
  invFun := perm13
  left_inv := by rintro ⟨a, b, c, d⟩; rfl
  right_inv := by rintro ⟨a, b, c, d⟩; rfl

lemma sum4_swap13 (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d)
      = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f c b a d := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv perm13Equiv _ _ (by intro x; rfl)

/-- Reversing the order of the two innermost summations. -/
lemma sum4_nest34 (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d)
      = ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, ∑ c : Fin 4, f a b c d := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact Finset.sum_comm

/-- The chart derivative of the pairing of `connD` with a vector field, expanded: the derivative
acts on the metric, on the connection and on the vector. -/
lemma pd3_gip_connD {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3}
    (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (g (ι x)).det ≠ 0) (V : Coords3 → Coords)
    (hV : ∀ B : Fin 4, DifferentiableAt ℝ (fun y => V y B) x) (p q r : Fin 3) :
    pd3 p (fun y => gip g (ι y) (fun A => connD g ι q r A y) (V y)) x
      = ∑ A : Fin 4, ∑ B : Fin 4,
          ((∑ E : Fin 4,
              (∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B
                + ∑ F : Fin 4, christoffel g F E B (ι x) * g (ι x) A F)
              * jac34 ι x E p)
            * connD g ι q r A x * V x B
          + g (ι x) A B * pd3 p (fun y => connD g ι q r A y) x * V x B
          + g (ι x) A B * connD g ι q r A x * pd3 p (fun y => V y B) x) := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by norm_num)
  have hιd : DifferentiableAt ℝ ι x := hι.differentiableAt (by norm_num)
  have hg : ∀ A B : Fin 4, DifferentiableAt ℝ (fun y => g (ι y) A B) x :=
    fun A B => (((hs.smooth A B).contDiffAt (hs.isOpen.mem_nhds hx)).differentiableAt
      (by norm_num)).comp x hιd
  have hconn : ∀ A : Fin 4, DifferentiableAt ℝ (fun y => connD g ι q r A y) x :=
    fun A => connD_differentiableAt hs hx hι hdet q r A
  have hgip : (fun y => gip g (ι y) (fun A => connD g ι q r A y) (V y))
      = fun y => ∑ A : Fin 4, ∑ B : Fin 4,
          g (ι y) A B * connD g ι q r A y * V y B := by
    funext y
    simp only [gip]
  rw [hgip]
  have hrow : ∀ A : Fin 4, DifferentiableAt ℝ
      (fun y => ∑ B : Fin 4, g (ι y) A B * connD g ι q r A y * V y B) x := by
    intro A
    exact DifferentiableAt.sum (u := Finset.univ)
      (A := fun B y => g (ι y) A B * connD g ι q r A y * V y B)
      (fun B _ => ((hg A B).mul (hconn A)).mul (hV B))
  rw [pd3_sum_finset (a := p)
    (F := fun A y => ∑ B : Fin 4, g (ι y) A B * connD g ι q r A y * V y B) (x := x)
    (hF := fun A _ => hrow A)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [pd3_sum_finset (a := p)
    (F := fun B y => g (ι y) A B * connD g ι q r A y * V y B) (x := x)
    (hF := fun B _ => ((hg A B).mul (hconn A)).mul (hV B))]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [pd3_mul (f := fun y => g (ι y) A B * connD g ι q r A y) (g := fun y => V y B)
      (hf := (hg A B).mul (hconn A)) (hg := hV B),
    pd3_mul (f := fun y => g (ι y) A B) (g := fun y => connD g ι q r A y)
      (hf := hg A B) (hg := hconn A),
    pd3_metric_eq_christoffel_spacetime hs ι x hx hιd A B p]
  ring

/-- The covariant derivative of the pairing: the pairing of `connDD` with a vector field is the
chart derivative of the pairing of `connD` with it, minus the pairing of `connD` with the covariant
derivative of the vector.  This is the Leibniz rule for the connection, and its proof is exactly
metric compatibility. -/
lemma gip_connDD_eq {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3}
    (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (g (ι x)).det ≠ 0) (V : Coords3 → Coords)
    (hV : ∀ B : Fin 4, DifferentiableAt ℝ (fun y => V y B) x) (p q r : Fin 3) :
    gip g (ι x) (fun A => connDD g ι p q r A x) (V x)
      = pd3 p (fun y => gip g (ι y) (fun A => connD g ι q r A y) (V y)) x
        - gip g (ι x) (fun A => connD g ι q r A x)
            (fun B => pd3 p (fun y => V y B) x
              + ∑ C : Fin 4, ∑ D : Fin 4,
                  christoffel g B C D (ι x) * jac34 ι x C p * V x D) := by
  have hI : (fun A : Fin 4 => connDD g ι p q r A x)
      = fun A => pd3 p (fun y => connD g ι q r A y) x
          + ∑ F : Fin 4, Wmat g ι p x A F * connD g ι q r F x := by
    funext A
    exact connDD_eq g ι p q r A x
  have hIsum : (fun A : Fin 4 => pd3 p (fun y => connD g ι q r A y) x
        + ∑ F : Fin 4, Wmat g ι p x A F * connD g ι q r F x)
      = (fun A => pd3 p (fun y => connD g ι q r A y) x)
        + (fun A => ∑ F : Fin 4, Wmat g ι p x A F * connD g ι q r F x) := rfl
  rw [hI, hIsum, gip_add_left, pd3_gip_connD hs hx hι hdet V hV p q r]
  -- the residual index identity: the connection matrix contracted with the frame is the
  -- metric-compatibility derivative, and the frame contraction of the quadratic part is the
  -- Christoffel symbol contracted with the frame on the same index
  have hres : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
        ((∑ F : Fin 4, Wmat g ι p x A F * connD g ι q r F x) * V x B))
      + (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
          (connD g ι q r A x *
            (∑ C : Fin 4, ∑ D : Fin 4,
              christoffel g B C D (ι x) * jac34 ι x C p * V x D)))
      = ∑ A : Fin 4, ∑ B : Fin 4,
          (∑ E : Fin 4,
            (∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B
              + ∑ F : Fin 4, christoffel g F E B (ι x) * g (ι x) A F)
            * jac34 ι x E p) * connD g ι q r A x * V x B := by
    have h1 : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
          ((∑ F : Fin 4, Wmat g ι p x A F * connD g ι q r F x) * V x B))
        = ∑ A : Fin 4, ∑ B : Fin 4, ∑ F : Fin 4, ∑ E : Fin 4,
            g (ι x) A B * ((christoffel g A E F (ι x) * jac34 ι x E p)
              * connD g ι q r F x) * V x B := by
      simp only [Wmat, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
        Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun E _ => by ring
    have h2 : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
          (connD g ι q r A x *
            (∑ C : Fin 4, ∑ D : Fin 4,
              christoffel g B C D (ι x) * jac34 ι x C p * V x D)))
        = ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
            g (ι x) A B * (connD g ι q r A x *
              (christoffel g B C D (ι x) * jac34 ι x C p * V x D)) := by
      simp only [Finset.mul_sum]
    have hFX : (∑ A : Fin 4, ∑ B : Fin 4, ∑ F : Fin 4, ∑ E : Fin 4,
          g (ι x) A B * ((christoffel g A E F (ι x) * jac34 ι x E p)
            * connD g ι q r F x) * V x B)
        = ∑ A : Fin 4, ∑ B : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
            christoffel g F E A (ι x) * g (ι x) F B
              * jac34 ι x E p * connD g ι q r A x * V x B := by
      rw [sum4_swap13 (f := fun A B F E =>
        g (ι x) A B * ((christoffel g A E F (ι x) * jac34 ι x E p)
          * connD g ι q r F x) * V x B)]
      rw [sum4_nest34]
      exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
        Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F _ => by ring
    have hFY : (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          g (ι x) A B * (connD g ι q r A x *
            (christoffel g B C D (ι x) * jac34 ι x C p * V x D)))
        = ∑ A : Fin 4, ∑ B : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
            christoffel g F E B (ι x) * g (ι x) A F
              * jac34 ι x E p * connD g ι q r A x * V x B := by
      rw [sum4_swap (f := fun A B C D =>
        g (ι x) A B * (connD g ι q r A x *
          (christoffel g B C D (ι x) * jac34 ι x C p * V x D)))]
      rw [sum4_swap13 (f := fun A B C D =>
        g (ι x) C D * (connD g ι q r C x *
          (christoffel g D A B (ι x) * jac34 ι x A p * V x B)))]
      exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
        Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F _ => by ring
    have hXYc :
        (∑ A : Fin 4, ∑ B : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
            christoffel g F E A (ι x) * g (ι x) F B
              * jac34 ι x E p * connD g ι q r A x * V x B)
        + (∑ A : Fin 4, ∑ B : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
            christoffel g F E B (ι x) * g (ι x) A F
              * jac34 ι x E p * connD g ι q r A x * V x B)
        = ∑ A : Fin 4, ∑ B : Fin 4,
            (∑ E : Fin 4,
              (∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B
                + ∑ F : Fin 4, christoffel g F E B (ι x) * g (ι x) A F)
              * jac34 ι x E p) * connD g ι q r A x * V x B := by
      have hbody : ∀ A B E : Fin 4,
          (∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B
              * jac34 ι x E p * connD g ι q r A x * V x B)
            + (∑ F : Fin 4, christoffel g F E B (ι x) * g (ι x) A F
                * jac34 ι x E p * connD g ι q r A x * V x B)
          = (∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B
              + ∑ F : Fin 4, christoffel g F E B (ι x) * g (ι x) A F)
              * jac34 ι x E p * connD g ι q r A x * V x B := by
        intro A B E
        simp only [add_mul, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun E _ => ?_
      exact hbody A B E
    rw [h1, h2, hFX, hFY]
    exact hXYc
  -- split the pairing of `connD` with the covariant derivative of the vector
  have hDVsplit : (fun B : Fin 4 => pd3 p (fun y => V y B) x
        + ∑ C : Fin 4, ∑ D : Fin 4,
            christoffel g B C D (ι x) * jac34 ι x C p * V x D)
      = (fun B : Fin 4 => pd3 p (fun y => V y B) x)
        + (fun B => ∑ C : Fin 4, ∑ D : Fin 4,
            christoffel g B C D (ι x) * jac34 ι x C p * V x D) := rfl
  rw [hDVsplit, gip_add_right]
  simp only [gip, mul_assoc, Finset.sum_add_distrib] at hres ⊢
  linarith [hres]

/-- The pairing of the first covariant derivative of the frame with a frame column is the induced
Christoffel symbol contracted with the induced metric, near the point.  The Gauss second-fundamental-
form identity is normal-free, and only the invertibility of the induced metric is needed to identify
its right-hand side with the Christoffel contraction; the immersion may degenerate away from the
point. -/
lemma gauss_gip_connD_jac {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3}
    (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (inducedMetric g ι x).det ≠ 0) (a b d : Fin 3) :
    (fun y => gip g (ι y) (fun A => connD g ι a b A y) (fun A => jac34 ι y A d))
      =ᶠ[𝓝 x] fun y => ∑ e : Fin 3,
        christoffel3 (inducedMetric g ι) e a b y * inducedMetric g ι y e d := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by norm_num)
  have hu : ∀ᶠ y in 𝓝 x, ι y ∈ U :=
    hι2.continuousAt.preimage_mem_nhds (hs.isOpen.mem_nhds hx)
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 ι y :=
    (hι.eventually (by simp)).mono fun y hy => hy.of_le (by norm_num)
  have hcomp : ∀ p q : Fin 3, ContinuousAt (fun y => inducedMetric g ι y p q) x :=
    fun p q => (inducedMetric_contDiffAt hs hx hι p q).continuousAt
  have hM : ContinuousAt (fun y => (inducedMetric g ι y : Fin 3 → Fin 3 → ℝ)) x :=
    continuousAt_pi' fun p => continuousAt_pi' fun q => hcomp p q
  have hdetc : ContinuousAt (fun y => (inducedMetric g ι y).det) x :=
    (continuous_id.matrix_det).continuousAt.comp hM
  have hdet' : ∀ᶠ y in 𝓝 x, (inducedMetric g ι y).det ≠ 0 := hdetc.eventually_ne hdet
  filter_upwards [hu, hev, hdet'] with y hy hcy hdy
  have h2 := gauss_secondFundForm hs ι y hy hcy a b d
  have hcc := sum_christoffel3_mul_metric (h := inducedMetric g ι) (x := y)
    (isUnit_iff_ne_zero.mpr hdy)
    (fun p q => inducedMetric_symm hs ι y hy p q) a b d
  have hsymd : pd3 a (fun z => inducedMetric g ι z b d) y
      = pd3 a (fun z => inducedMetric g ι z d b) y := by
    refine pd3_congr (a := a) (x := y) ?_
    filter_upwards [hcy.continuousAt.preimage_mem_nhds (hs.isOpen.mem_nhds hy)] with z hz
    exact inducedMetric_symm hs ι z hz b d
  rw [hsymd] at h2
  have hgip : gip g (ι y) (fun A => connD g ι a b A y) (fun A => jac34 ι y A d)
      = ∑ A : Fin 4, ∑ B : Fin 4,
          g (ι y) A B * (connD g ι a b A y * jac34 ι y B d) := by
    simp only [gip, mul_assoc]
  rw [hgip]
  linarith [h2, hcc]

/-- Metric compatibility of the induced connection with the symmetry of the induced metric assumed
only near the point.  The identity at the point needs symmetry there, which is supplied from the
symmetry near it; the derivative of `h` then sees only the values of `h` near the point. -/
lemma pd3_metric_eq_christoffel3' {h : Field3} {x : Coords3}
    (hdet : IsUnit (h x).det)
    (hsym : ∀ᶠ z in 𝓝 x, ∀ a b : Fin 3, h z a b = h z b a)
    (hsymx : ∀ a b : Fin 3, h x a b = h x b a) (a b c : Fin 3) :
    pd3 a (fun z => h z b c) x
      = ∑ e : Fin 3, christoffel3 h e a b x * h x e c
        + ∑ e : Fin 3, christoffel3 h e a c x * h x b e := by
  have hbc : pd3 a (fun z => h z c b) x = pd3 a (fun z => h z b c) x := by
    refine pd3_congr (a := a) (x := x) ?_
    filter_upwards [hsym] with z hz
    exact hz c b
  have h2 : ∑ e : Fin 3, christoffel3 h e a c x * h x b e
      = ∑ e : Fin 3, christoffel3 h e a c x * h x e b :=
    Finset.sum_congr rfl fun e _ => by rw [hsymx b e]
  rw [sum_christoffel3_mul_metric hdet hsymx a b c, h2,
    sum_christoffel3_mul_metric hdet hsymx a c b, hbc]
  ring

/-- The derivative of the pairing of `connD` with a frame column, in the induced Christoffel form:
the derivative acts on the induced Christoffel symbol and on the induced metric, and metric
compatibility replaces the derivative of the induced metric by two Christoffel contractions. -/
lemma pd3_gauss_gip {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3}
    (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (inducedMetric g ι x).det ≠ 0) (a b c d : Fin 3) :
    pd3 c (fun y => gip g (ι y) (fun A => connD g ι a b A y) (fun A => jac34 ι y A d)) x
      = ∑ e : Fin 3,
          pd3 c (fun y => christoffel3 (inducedMetric g ι) e a b y) x * inducedMetric g ι x e d
        + ∑ e : Fin 3, christoffel3 (inducedMetric g ι) e a b x *
            ((∑ f : Fin 3, christoffel3 (inducedMetric g ι) f c e x * inducedMetric g ι x f d)
              + ∑ f : Fin 3, christoffel3 (inducedMetric g ι) f c d x * inducedMetric g ι x e f) := by
  have hu : ∀ᶠ y in 𝓝 x, ι y ∈ U :=
    (hι.of_le (by norm_num) : ContDiffAt ℝ 2 ι x).continuousAt.preimage_mem_nhds
      (hs.isOpen.mem_nhds hx)
  have hsym : ∀ᶠ z in 𝓝 x, ∀ p q : Fin 3,
      inducedMetric g ι z p q = inducedMetric g ι z q p := by
    filter_upwards [hu] with z hz
    exact fun p q => inducedMetric_symm hs ι z hz p q
  have hΓD : ∀ e : Fin 3,
      DifferentiableAt ℝ (fun y => christoffel3 (inducedMetric g ι) e a b y) x :=
    fun e => christoffel3_inducedMetric_differentiableAt hs hx hι hdet e a b
  have hhD : ∀ e : Fin 3,
      DifferentiableAt ℝ (fun y => inducedMetric g ι y e d) x :=
    fun e => (inducedMetric_contDiffAt hs hx hι e d).differentiableAt (by norm_num)
  rw [pd3_congr (a := c) (x := x) (gauss_gip_connD_jac hs hx hι hdet a b d)]
  rw [pd3_sum_finset (ι := Fin 3) (s := Finset.univ) (a := c)
    (F := fun e y => christoffel3 (inducedMetric g ι) e a b y * inducedMetric g ι y e d) (x := x)
    (hF := fun e _ => (hΓD e).mul (hhD e))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [pd3_mul (a := c) (f := fun y => christoffel3 (inducedMetric g ι) e a b y)
      (g := fun y => inducedMetric g ι y e d) (hf := hΓD e) (hg := hhD e),
    pd3_metric_eq_christoffel3' (h := inducedMetric g ι) (x := x)
      (isUnit_iff_ne_zero.mpr hdet) hsym
      (fun p q => inducedMetric_symm hs ι x hx p q) c e d]

/-- The pairing of the second covariant derivative of the frame with a frame column, expanded: the
Leibniz rule for the connection, the derivative of the Gauss relation, and the quadratic identity.
The connection terms of the derivative of the induced metric cancel against the quadratic part of the
pairing of two first derivatives, and what remains is the derivative of the induced Christoffel
symbol plus two Christoffel contractions plus the product of the two second fundamental forms. -/
lemma gauss_connDD_pair {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {n : Coords3 → Coords} {x : Coords3}
    (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (p q r s : Fin 3) :
    gip g (ι x) (fun A => connDD g ι p q r A x) (fun A => jac34 ι x A s)
      = (∑ e : Fin 3,
          pd3 p (fun y => christoffel3 (inducedMetric g ι) e q r y) x
            * inducedMetric g ι x e s)
        + (∑ e : Fin 3, ∑ f : Fin 3,
            christoffel3 (inducedMetric g ι) e q r x *
              christoffel3 (inducedMetric g ι) f p e x * inducedMetric g ι x f s)
        + secondFundForm g ι n x q r * secondFundForm g ι n x p s := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by norm_num)
  have hhdet : IsUnit (inducedMetric g ι x).det :=
    inducedMetric_isUnit_det_slice hs ι n x hx himm hnorm hunit
  have hgdet : (g (ι x)).det ≠ 0 :=
    (isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)).ne_zero
  have hV : ∀ B : Fin 4, DifferentiableAt ℝ (fun y => jac34 ι y B s) x :=
    fun B => jac34_differentiableAt hι2 B s
  have hconn : (fun B => pd3 p (fun y => jac34 ι y B s) x
        + ∑ C : Fin 4, ∑ D : Fin 4,
            christoffel g B C D (ι x) * jac34 ι x C p * jac34 ι x D s)
      = fun B => connD g ι p s B x := by
    funext B
    rfl
  have hLeib := gip_connDD_eq hs hx hι hgdet (fun y B => jac34 ι y B s) hV p q r
  rw [hconn] at hLeib
  have hderiv := pd3_gauss_gip hs hx hι hhdet.ne_zero q r p s
  have hquad := gip_connD_connD hs ι n x hx hι2 himm hnorm hunit q r p s
  have hC : (∑ e : Fin 3, christoffel3 (inducedMetric g ι) e q r x *
        (∑ f : Fin 3, christoffel3 (inducedMetric g ι) f p s x * inducedMetric g ι x e f))
      = ∑ e : Fin 3, ∑ f : Fin 3,
          christoffel3 (inducedMetric g ι) e q r x * inducedMetric g ι x e f
            * christoffel3 (inducedMetric g ι) f p s x := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  have hB : (∑ e : Fin 3, christoffel3 (inducedMetric g ι) e q r x *
        (∑ f : Fin 3, christoffel3 (inducedMetric g ι) f p e x * inducedMetric g ι x f s))
      = ∑ e : Fin 3, ∑ f : Fin 3,
          christoffel3 (inducedMetric g ι) e q r x * christoffel3 (inducedMetric g ι) f p e x
            * inducedMetric g ι x f s := by
    simp only [Finset.mul_sum, mul_assoc]
  have hfactor : (∑ e : Fin 3, christoffel3 (inducedMetric g ι) e q r x *
        ((∑ f : Fin 3, christoffel3 (inducedMetric g ι) f p e x * inducedMetric g ι x f s)
          + ∑ f : Fin 3, christoffel3 (inducedMetric g ι) f p s x * inducedMetric g ι x e f))
      = (∑ e : Fin 3, christoffel3 (inducedMetric g ι) e q r x *
          (∑ f : Fin 3, christoffel3 (inducedMetric g ι) f p e x * inducedMetric g ι x f s))
        + ∑ e : Fin 3, christoffel3 (inducedMetric g ι) e q r x *
            (∑ f : Fin 3, christoffel3 (inducedMetric g ι) f p s x * inducedMetric g ι x e f) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => mul_add _ _ _
  have harith : ∀ (u v w z : ℝ), u + (v + w) - (w - z) = u + v + z := by
    intro u v w z
    ring
  calc gip g (ι x) (fun A => connDD g ι p q r A x) (fun A => jac34 ι x A s)
      = pd3 p (fun y => gip g (ι y) (fun A => connD g ι q r A y) (fun A => jac34 ι y A s)) x
          - gip g (ι x) (fun A => connD g ι q r A x) (fun B => connD g ι p s B x) := hLeib
    _ = ((∑ e : Fin 3,
            pd3 p (fun y => christoffel3 (inducedMetric g ι) e q r y) x
              * inducedMetric g ι x e s)
          + ∑ e : Fin 3, christoffel3 (inducedMetric g ι) e q r x *
              ((∑ f : Fin 3, christoffel3 (inducedMetric g ι) f p e x
                  * inducedMetric g ι x f s)
                + ∑ f : Fin 3, christoffel3 (inducedMetric g ι) f p s x
                    * inducedMetric g ι x e f))
        - ((∑ e : Fin 3, ∑ f : Fin 3,
              christoffel3 (inducedMetric g ι) e q r x * inducedMetric g ι x e f
                * christoffel3 (inducedMetric g ι) f p s x)
            - secondFundForm g ι n x q r * secondFundForm g ι n x p s) := by
        rw [hderiv, hquad]
    _ = (∑ e : Fin 3,
            pd3 p (fun y => christoffel3 (inducedMetric g ι) e q r y) x
              * inducedMetric g ι x e s)
          + (∑ e : Fin 3, ∑ f : Fin 3,
              christoffel3 (inducedMetric g ι) e q r x * christoffel3 (inducedMetric g ι) f p e x
                * inducedMetric g ι x f s)
          + secondFundForm g ι n x q r * secondFundForm g ι n x p s := by
        rw [hfactor, hB, hC]
        exact harith _ _ _ _

/-- The four-cycle of a fivefold index tuple that moves the first index to the last place. -/
def perm15b (x : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (x.2.2.1, x.2.1, x.2.2.2.1, x.2.2.2.2, x.1)

def perm15bEquiv : (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃
    (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) where
  toFun := perm15b
  invFun := fun x => (x.2.2.2.2, x.2.1, x.1, x.2.2.1, x.2.2.2.1)
  left_inv := by rintro ⟨a, b, c, d, e⟩; rfl
  right_inv := by rintro ⟨a, b, c, d, e⟩; rfl

/-- Reordering five nested sums by the four-cycle `(a,b,c,d,e) ↦ (c,b,d,e,a)`. -/
lemma sum5_swap13 (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ e : Fin 4, f a b c d e)
      = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ e : Fin 4, f e b a c d := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv perm15bEquiv _ _ (by intro x; rfl)

/-- The curvature matrix of the pulled-back connection is the ambient Riemann tensor contracted
with two frame columns, `curvW a d A F = Σ_{B,E} J^B_a J^E_d R^A{}_{FBE}`.

The proof differentiates the connection matrix once more.  The terms in which the derivative acts
on the frame cancel between the two orders of the commutator, because mixed chart derivatives
commute and the embedding is `C³`; the terms in which it acts on the ambient Christoffel symbol
produce the derivative half of the chart Riemann tensor, and the quadratic part of the connection
matrices produces its quadratic half. -/
lemma curvW_eq_riemann {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3}
    (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (g (ι x)).det ≠ 0) (a d : Fin 3) (A F : Fin 4) :
    curvW g ι a d x A F
      = ∑ B : Fin 4, ∑ E : Fin 4,
          jac34 ι x B a * jac34 ι x E d * riemann g A F B E (ι x) := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by norm_num)
  -- the derivative of the frame cancels between the two orders
  have hcancel : (∑ E : Fin 4,
        christoffel g A E F (ι x) * pd3 a (fun y => jac34 ι y E d) x)
      = ∑ E : Fin 4,
          christoffel g A E F (ι x) * pd3 d (fun y => jac34 ι y E a) x := by
    refine Finset.sum_congr rfl fun E _ => ?_
    congr 1
    exact pd3_jac34_comm a d ι E x hι2
  -- the derivative half, first order
  have hfirst : (∑ E : Fin 4,
        (∑ C : Fin 4, pd C (christoffel g A E F) (ι x) * jac34 ι x C a)
          * jac34 ι x E d)
      = ∑ B : Fin 4, ∑ E : Fin 4,
          jac34 ι x B a * jac34 ι x E d * pd B (christoffel g A E F) (ι x) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (f := fun E C =>
      pd C (christoffel g A E F) (ι x) * jac34 ι x C a * jac34 ι x E d)]
    refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun E _ => ?_
    ring
  -- the derivative half, second order
  have hsecond : (∑ E : Fin 4,
        (∑ C : Fin 4, pd C (christoffel g A E F) (ι x) * jac34 ι x C d)
          * jac34 ι x E a)
      = ∑ B : Fin 4, ∑ E : Fin 4,
          jac34 ι x B a * jac34 ι x E d * pd E (christoffel g A B F) (ι x) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (f := fun E C =>
      pd C (christoffel g A E F) (ι x) * jac34 ι x C d * jac34 ι x E a)]
    conv_rhs => rw [Finset.sum_comm (f := fun B E =>
      jac34 ι x B a * jac34 ι x E d * pd E (christoffel g A B F) (ι x))]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  -- the quadratic half with the two connection matrices swapped
  have hquad2 : (∑ B : Fin 4, ∑ E : Fin 4,
        jac34 ι x B d * jac34 ι x E a *
          (∑ G : Fin 4,
            christoffel g A B G (ι x) * christoffel g G E F (ι x)))
      = ∑ B : Fin 4, ∑ E : Fin 4,
          jac34 ι x B a * jac34 ι x E d *
            (∑ G : Fin 4,
              christoffel g A E G (ι x) * christoffel g G B F (ι x)) := by
    rw [Finset.sum_comm (f := fun B E =>
      jac34 ι x B d * jac34 ι x E a *
        (∑ G : Fin 4, christoffel g A B G (ι x) * christoffel g G E F (ι x)))]
    refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun E _ => ?_
    ring_nf
  have hcv : curvW g ι a d x A F
      = (dW g ι a d x A F - dW g ι d a x A F)
        + ((Wmat g ι a x * Wmat g ι d x) A F
          - (Wmat g ι d x * Wmat g ι a x) A F) := by
    simp only [curvW, Matrix.add_apply, Matrix.sub_apply]
  rw [hcv, dW_apply hs hx hι hdet a d A F, dW_apply hs hx hι hdet d a A F,
    Wmat_mul_apply g ι x a d A F, Wmat_mul_apply g ι x d a A F,
    hcancel, hfirst, hsecond, hquad2]
  simp only [riemann, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- The Gauss equation for a hypersurface, in frame components and with both sides lowered: the
ambient Riemann tensor contracted with four frame columns equals the intrinsic curvature of the
induced metric plus the quadratic term of the second fundamental form.

The proof pairs the commutator of the second covariant derivative with a frame column.  The pairing
of the second covariant derivative is evaluated by `gauss_connDD_pair`, its two instances are
subtracted, and the result is recognised, through the definition of `riemann3` and the symmetry of
the induced metric, as the intrinsic curvature plus the second fundamental form term; the curvature
matrix of the commutator is `curvW`, and `curvW_eq_riemann` identifies it with the ambient Riemann
tensor. -/
theorem gauss_c3_main {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 3 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = (∑ e : Fin 3, inducedMetric g ι x a e * riemann3 (inducedMetric g ι) e b c d x)
        + secondFundForm g ι n x a c * secondFundForm g ι n x b d
        - secondFundForm g ι n x a d * secondFundForm g ι n x b c := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by norm_num)
  have hgdet : (g (ι x)).det ≠ 0 :=
    (isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)).ne_zero
  -- the ambient pairing against a frame column, split at the metric
  have hsplit : ∀ u : Fin 4 → ℝ, gip g (ι x) u (fun D => jac34 ι x D a)
      = ∑ A : Fin 4, u A * (∑ D : Fin 4, g (ι x) A D * jac34 ι x D a) := by
    intro u
    simp only [gip]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun D _ => by ring
  -- the difference of the two pairings
  have hdiff : gip g (ι x) (fun A => connDD g ι c d b A x) (fun D => jac34 ι x D a)
        - gip g (ι x) (fun A => connDD g ι d c b A x) (fun D => jac34 ι x D a)
      = ∑ A : Fin 4, (connDD g ι c d b A x - connDD g ι d c b A x)
          * (∑ D : Fin 4, g (ι x) A D * jac34 ι x D a) := by
    rw [hsplit (fun A => connDD g ι c d b A x),
      hsplit (fun A => connDD g ι d c b A x), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun A _ => (sub_mul _ _ _).symm
  have hcurv : ∀ A : Fin 4, connDD g ι c d b A x - connDD g ι d c b A x
      = ∑ F : Fin 4, curvW g ι c d x A F * jac34 ι x F b := by
    intro A
    rw [connDD_sub_eq_curvW_apply hs hx hι hgdet c d b A, Matrix.mul_apply]
  -- the commutator pairing expanded into the ambient Riemann tensor
  have hH : gip g (ι x) (fun A => connDD g ι c d b A x) (fun D => jac34 ι x D a)
        - gip g (ι x) (fun A => connDD g ι d c b A x) (fun D => jac34 ι x D a)
      = ∑ A : Fin 4, ∑ F : Fin 4, ∑ D : Fin 4, ∑ B : Fin 4, ∑ E : Fin 4,
          (jac34 ι x B c * jac34 ι x E d * riemann g A F B E (ι x))
            * jac34 ι x F b * (g (ι x) A D * jac34 ι x D a) := by
    rw [hdiff]
    simp only [hcurv]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [curvW_eq_riemann hs hx hι hgdet c d A F]
    simp only [Finset.sum_mul, Finset.mul_sum]
  -- the fivefold sum is the ambient side of the identity
  have hT : (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
        riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
          * jac34 ι x C c * jac34 ι x D d)
      = ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4, ∑ E : Fin 4,
          (g (ι x) A E * riemann g E B C D (ι x))
            * jac34 ι x A a * jac34 ι x B b * jac34 ι x C c * jac34 ι x D d := by
    simp only [riemannLower, Finset.sum_mul, mul_assoc]
  -- the commutator pairing, with the induced metric symmetry, in the order of `hT`
  have hSH : (∑ A : Fin 4, ∑ F : Fin 4, ∑ D : Fin 4, ∑ B : Fin 4, ∑ E : Fin 4,
        (jac34 ι x B c * jac34 ι x E d * riemann g A F B E (ι x))
          * jac34 ι x F b * (g (ι x) A D * jac34 ι x D a))
      = ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4, ∑ E : Fin 4,
          (g (ι x) A E * riemann g E B C D (ι x))
            * jac34 ι x A a * jac34 ι x B b * jac34 ι x C c * jac34 ι x D d := by
    rw [sum5_swap13 (f := fun u v w z t =>
      (jac34 ι x z c * jac34 ι x t d * riemann g u v z t (ι x))
        * jac34 ι x v b * (g (ι x) u w * jac34 ι x w a))]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun t _ => ?_
    rw [metric_symm hs hx p t]
    ring
  -- the contracted identity
  have hA1 : (∑ e : Fin 3,
        pd3 c (fun y => christoffel3 (inducedMetric g ι) e d b y) x
          * inducedMetric g ι x e a)
      = ∑ e : Fin 3, inducedMetric g ι x a e
          * pd3 c (fun y => christoffel3 (inducedMetric g ι) e d b y) x := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [inducedMetric_symm hs ι x hx a e]
    ring
  have hA2 : (∑ e : Fin 3,
        pd3 d (fun y => christoffel3 (inducedMetric g ι) e c b y) x
          * inducedMetric g ι x e a)
      = ∑ e : Fin 3, inducedMetric g ι x a e
          * pd3 d (fun y => christoffel3 (inducedMetric g ι) e c b y) x := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [inducedMetric_symm hs ι x hx a e]
    ring
  have hB1 : (∑ e : Fin 3, ∑ f : Fin 3,
        christoffel3 (inducedMetric g ι) e d b x
          * christoffel3 (inducedMetric g ι) f c e x * inducedMetric g ι x f a)
      = ∑ e : Fin 3, ∑ f : Fin 3, inducedMetric g ι x a e
          * christoffel3 (inducedMetric g ι) e c f x
            * christoffel3 (inducedMetric g ι) f d b x := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    rw [inducedMetric_symm hs ι x hx a e]
    ring
  have hB2 : (∑ e : Fin 3, ∑ f : Fin 3,
        christoffel3 (inducedMetric g ι) e c b x
          * christoffel3 (inducedMetric g ι) f d e x * inducedMetric g ι x f a)
      = ∑ e : Fin 3, ∑ f : Fin 3, inducedMetric g ι x a e
          * christoffel3 (inducedMetric g ι) e d f x
            * christoffel3 (inducedMetric g ι) f c b x := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    rw [inducedMetric_symm hs ι x hx a e]
    ring
  have hK1 : secondFundForm g ι n x d b * secondFundForm g ι n x c a
      = secondFundForm g ι n x a c * secondFundForm g ι n x b d := by
    rw [secondFundForm_symm hs ι n x hx hι2 d b,
      secondFundForm_symm hs ι n x hx hι2 c a]
    ring
  have hK2 : secondFundForm g ι n x c b * secondFundForm g ι n x d a
      = secondFundForm g ι n x a d * secondFundForm g ι n x b c := by
    rw [secondFundForm_symm hs ι n x hx hι2 c b,
      secondFundForm_symm hs ι n x hx hι2 d a]
    ring
  have hgroup : ∀ p q r s u v : ℝ, p + q + r - (s + u + v) = (p - s) + (q - u) + (r - v) := by
    intro p q r s u v
    ring
  have hval : gip g (ι x) (fun A => connDD g ι c d b A x) (fun D => jac34 ι x D a)
        - gip g (ι x) (fun A => connDD g ι d c b A x) (fun D => jac34 ι x D a)
      = (∑ e : Fin 3, inducedMetric g ι x a e * riemann3 (inducedMetric g ι) e b c d x)
        + secondFundForm g ι n x a c * secondFundForm g ι n x b d
        - secondFundForm g ι n x a d * secondFundForm g ι n x b c := by
    rw [gauss_connDD_pair hs hx hι himm hnorm hunit c d b a,
      gauss_connDD_pair hs hx hι himm hnorm hunit d c b a]
    rw [hA1, hA2, hB1, hB2, hK1, hK2]
    simp only [riemann3, mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, mul_assoc]
    linarith
  rw [hT, ← hSH, ← hH]
  exact hval

end WeakCosmicCensorship
end

/-! ## from `Hamiltonian` -/
section
open Set StrongCosmicCensorship
namespace WeakCosmicCensorship
end WeakCosmicCensorship
end

/-! ## from `Momentum` -/
section
open Set StrongCosmicCensorship
namespace WeakCosmicCensorship
end WeakCosmicCensorship
end


namespace WeakCosmicCensorship

/-- The Gauss equation for a hypersurface, with both sides lowered, at the third-order regularity
the intrinsic term needs. -/
theorem _root_.solution (U : Set Coords) (g : MetricField) (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 3 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = (∑ e : Fin 3, inducedMetric g ι x a e * riemann3 (inducedMetric g ι) e b c d x)
        + secondFundForm g ι n x a c * secondFundForm g ι n x b d
        - secondFundForm g ι n x a d * secondFundForm g ι n x b c :=
  gauss_c3_main hs ι n x hx hι himm hnorm hunit a b c d

end WeakCosmicCensorship
