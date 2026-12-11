-- Prove2me | solution 1 for MFInterchange.collective_su_kernel
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T04:10:31.759011+00:00
-- url     : https://prove2.me/submissions/b0350629-e8be-417f-bb35-c3f2e0b6a19d

/- Includes Basso et al. and Tau Ceti/PaperLib mathematical infrastructure, Apache 2.0. -/
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

noncomputable section
set_option maxHeartbeats 3200000
section
section
open scoped Kronecker
namespace Matrix
def kroneckerSum {m n R : Type*} [Semiring R] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) : Matrix (m × n) (m × n) R :=
  A ⊗ₖ 1 + 1 ⊗ₖ B
section KroneckerSum
variable {m n R : Type*} [Semiring R] [DecidableEq m] [DecidableEq n]
theorem kroneckerSum_def (A : Matrix m m R) (B : Matrix n n R) :
    kroneckerSum A B = A ⊗ₖ 1 + 1 ⊗ₖ B := by rfl
end KroneckerSum
section KroneckerCommutation
theorem submatrix_prodComm_kronecker_of_commute {R m n p q : Type*} [Mul R]
    (A : Matrix m n R) (B : Matrix p q R) (hcomm : ∀ i j k l, Commute (A i j) (B k l)) :
    (A ⊗ₖ B).submatrix (Equiv.prodComm p m) (Equiv.prodComm q n) = B ⊗ₖ A := by
  ext ⟨ip, im⟩ ⟨jq, jn⟩; exact (hcomm im jn ip jq).eq
@[simp, grind =]
theorem submatrix_swap_kronecker {R m n p q : Type*} [CommMagma R]
    (A : Matrix m n R) (B : Matrix p q R) :
    (A ⊗ₖ B).submatrix Prod.swap Prod.swap = B ⊗ₖ A :=
  submatrix_prodComm_kronecker_of_commute A B fun _ _ _ _ ↦ Commute.all _ _
theorem submatrix_prodComm_kronecker {R m n p q : Type*} [CommMagma R]
    (A : Matrix m n R) (B : Matrix p q R) :
    (A ⊗ₖ B).submatrix (Equiv.prodComm p m) (Equiv.prodComm q n) = B ⊗ₖ A :=
  submatrix_swap_kronecker A B
end KroneckerCommutation
end Matrix
namespace Matrix
section KroneckerSumCalculus
theorem commute_kronecker_one_one_kronecker {R m n : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) :
    Commute (A ⊗ₖ (1 : Matrix n n R)) ((1 : Matrix m m R) ⊗ₖ B) := by
  rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
end KroneckerSumCalculus
end Matrix
end
end
section
section
open NormedSpace
open scoped ComplexOrder Matrix Matrix.Norms.Operator MatrixOrder
namespace Matrix
protected theorem linftyOpCompleteSpace {R p q : Type*} [NormedAddCommGroup R]
    [CompleteSpace R] [Fintype p] [Fintype q] :
    @CompleteSpace (Matrix p q R)
      (Matrix.linftyOpNormedAddCommGroup (m := p) (n := q) (α := R)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (p → q → R))
namespace Norms.Operator
attribute [scoped instance] Matrix.linftyOpCompleteSpace
end Norms.Operator
section EntrySeries
variable {R : Type*} [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R]
theorem exp_series_hasSum_exp_apply {l : Type*} [Fintype l] [DecidableEq l]
    (M : Matrix l l R) (i j : l) :
    HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (M^k) i j) (exp M i j) := by
  let e := Matrix.entryLinearMap ℚ R i j
  have he : Continuous e := continuous_id.matrix_elem i j
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) M).map e.toAddMonoidHom he
  refine h.congr (fun k ↦ ?_)
  simp [e]
theorem exp_apply_eq_of_forall_pow_apply_eq {p q : Type*}
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (M : Matrix p p R) (N : Matrix q q R) (i j : p) (u v : q)
    (hp : ∀ k : ℕ, (M ^ k) i j = (N ^ k) u v) : exp M i j = exp N u v := by
  have h := exp_series_hasSum_exp_apply M i j
  simp only [hp] at h
  exact h.unique (exp_series_hasSum_exp_apply N u v)
end EntrySeries
variable {n : Type*} [Fintype n] [DecidableEq n] {𝕂 : Type*} [RCLike 𝕂]
end Matrix
end
end
section
section
noncomputable section
open NormedSpace
open scoped ComplexOrder Kronecker MatrixOrder
namespace Matrix
section SiteSplit
variable {ι : Type*} {α : ι → Type*} [DecidableEq ι]
def piSplitRight (i : ι) (α : ι → Type*) :
    (∀ j, α j) ≃ (∀ j : {j : ι // j ≠ i}, α j) × α i :=
  (Equiv.piSplitAt i α).trans (Equiv.prodComm _ _)
theorem piSplitRight_def (i : ι) (α : ι → Type*) :
    piSplitRight i α = (Equiv.piSplitAt i α).trans (Equiv.prodComm _ _) := by rfl
@[simp, grind =] theorem piSplitRight_apply_fst (i : ι) (σ : ∀ j, α j) :
    (piSplitRight i α σ).1 = fun j : {j : ι // j ≠ i} ↦ σ j.1 := by rfl
@[simp, grind =] theorem piSplitRight_apply_snd (i : ι) (σ : ∀ j, α j) :
    (piSplitRight i α σ).2 = σ i := by rfl
@[simp, grind =] theorem piSplitRight_symm_apply_self (i : ι)
    (τ : ∀ j : {j : ι // j ≠ i}, α j) (a : α i) :
    (piSplitRight i α).symm (τ, a) i = a := by simp [piSplitRight_def]
@[simp, grind =] theorem piSplitRight_symm_apply_ne {i j : ι} (hj : j ≠ i)
    (τ : ∀ k : {k : ι // k ≠ i}, α k) (a : α i) :
    (piSplitRight i α).symm (τ, a) j = τ ⟨j, hj⟩ := by simp [piSplitRight_def, hj]
def sitePerm {R : Type*} (i : ι) (X : Matrix (∀ j, α j) (∀ j, α j) R) :
    Matrix ((∀ j : {j : ι // j ≠ i}, α j) × α i)
      ((∀ j : {j : ι // j ≠ i}, α j) × α i) R :=
  X.submatrix (piSplitRight i α).symm (piSplitRight i α).symm
@[simp, grind =] theorem sitePerm_apply {R : Type*} (i : ι)
    (X : Matrix (∀ j, α j) (∀ j, α j) R) (p q : (∀ j : {j : ι // j ≠ i}, α j) × α i) :
    sitePerm i X p q = X ((piSplitRight i α).symm p) ((piSplitRight i α).symm q) := by rfl
private lemma sitePerm_injective {R : Type*} (i : ι) :
    Function.Injective (sitePerm (R := R) (α := α) i) := by
  intro X Y h
  ext x y
  simpa only [sitePerm_apply, Equiv.symm_apply_apply] using
    congrFun (congrFun h (piSplitRight i α x)) (piSplitRight i α y)
theorem sitePerm_mul {R : Type*} [NonUnitalNonAssocSemiring R] [Fintype ι] [∀ j, Fintype (α j)]
    (i : ι) (X Y : Matrix (∀ j, α j) (∀ j, α j) R) :
    sitePerm i (X * Y) = sitePerm i X * sitePerm i Y := by
  ext p q; simp only [sitePerm_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (piSplitRight i α).symm _).symm
end SiteSplit
section SiteSplitAnalysis
variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [RCLike 𝕜]
private lemma exp_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : n ≃ m) (X : Matrix m m 𝕜) :
    exp (X.submatrix e e) = (exp X).submatrix e e := by
  ext p q
  refine exp_apply_eq_of_forall_pow_apply_eq (X.submatrix e e) X p q (e p) (e q) fun k ↦ ?_
  have hpow : (X.submatrix e e) ^ k = (X ^ k).submatrix e e := by
    induction k with
    | zero => ext a b; simp [submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]; ext a b; simp only [submatrix_apply, Matrix.mul_apply]
      exact Equiv.sum_comp e fun j ↦ (X ^ k) (e a) j * X j (e b)
  rw [hpow, submatrix_apply]
private lemma exp_kronecker_one {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m m 𝕜) :
    exp (A ⊗ₖ (1 : Matrix n n 𝕜)) = exp A ⊗ₖ (1 : Matrix n n 𝕜) := by
  have hpow (k : ℕ) :
      (A ⊗ₖ (1 : Matrix n n 𝕜)) ^ k = (A ^ k) ⊗ₖ (1 : Matrix n n 𝕜) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih, ← mul_kronecker_mul, Matrix.mul_one]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have hsum := exp_series_hasSum_exp_apply
    (A ⊗ₖ (1 : Matrix n n 𝕜)) (i₁, i₂) (j₁, j₂)
  simp_rw [hpow, kronecker_apply, Matrix.one_apply] at hsum ⊢
  by_cases hij : i₂ = j₂ <;>
    simp only [hij, ↓reduceIte, mul_one, mul_zero, smul_zero] at hsum ⊢
  · exact hsum.unique (exp_series_hasSum_exp_apply A i₁ j₁)
  · exact hsum.unique hasSum_zero
private lemma exp_one_kronecker {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (B : Matrix n n 𝕜) :
    exp ((1 : Matrix m m 𝕜) ⊗ₖ B) = (1 : Matrix m m 𝕜) ⊗ₖ exp B := by
  rw [← submatrix_prodComm_kronecker B (1 : Matrix m m 𝕜), exp_submatrix_equiv,
    exp_kronecker_one, submatrix_prodComm_kronecker]
@[simp] theorem exp_sitePerm (i : ι) (X : Matrix (∀ j, α j) (∀ j, α j) 𝕜) :
    exp (sitePerm i X) = sitePerm i (exp X) := exp_submatrix_equiv (piSplitRight i α).symm X
end SiteSplitAnalysis
section SubsystemLift
variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ j, DecidableEq (α j)]
def subsystemLift [MulZeroOneClass R] (i : ι) (A : Matrix (α i) (α i) R) :
    Matrix (∀ j, α j) (∀ j, α j) R :=
  ((1 : Matrix (∀ j : {j : ι // j ≠ i}, α j) (∀ j : {j : ι // j ≠ i}, α j) R) ⊗ₖ
    A).submatrix (piSplitRight i α) (piSplitRight i α)
theorem subsystemLift_def [MulZeroOneClass R] (i : ι) (A : Matrix (α i) (α i) R) :
    subsystemLift i A =
      ((1 : Matrix (∀ j : {j : ι // j ≠ i}, α j) (∀ j : {j : ι // j ≠ i}, α j) R) ⊗ₖ
        A).submatrix (piSplitRight i α) (piSplitRight i α) := by rfl
@[simp, grind =] theorem subsystemLift_apply [MulZeroOneClass R] (i : ι)
    (A : Matrix (α i) (α i) R) (σ τ : ∀ j, α j) :
    subsystemLift i A σ τ = if ∀ j, j ≠ i → σ j = τ j then A (σ i) (τ i) else 0 := by
  have hfun : ((fun j : {j : ι // j ≠ i} ↦ σ j.1) = (fun j : {j : ι // j ≠ i} ↦ τ j.1)) ↔
      ∀ j, j ≠ i → σ j = τ j := by
    simp [funext_iff]
  simp [subsystemLift_def, Matrix.one_apply, hfun]
@[simp] theorem sitePerm_subsystemLift_self [MulZeroOneClass R] (i : ι)
    (A : Matrix (α i) (α i) R) :
    sitePerm i (subsystemLift i A) =
      (1 : Matrix (∀ j : {j : ι // j ≠ i}, α j)
        (∀ j : {j : ι // j ≠ i}, α j) R) ⊗ₖ A := by
  ext p q; simp [sitePerm_apply, subsystemLift_def]
@[simp] theorem subsystemLift_zero [MulZeroOneClass R] (i : ι) :
    subsystemLift i (0 : Matrix (α i) (α i) R) = 0 := by ext; simp
@[simp] theorem subsystemLift_one [MulZeroOneClass R] (i : ι) :
    subsystemLift i (1 : Matrix (α i) (α i) R) = 1 := by
  ext σ τ; simp only [subsystemLift_apply, Matrix.one_apply]
  by_cases h : ∀ j, j ≠ i → σ j = τ j
  · by_cases hi : σ i = τ i
    · have hst : σ = τ := funext fun j ↦ if hj : j = i then hj.symm ▸ hi else h j hj
      subst hst; simp
    · simp [hi, show σ ≠ τ from fun heq ↦ hi (congrFun heq i)]
  · simp [h, show σ ≠ τ from fun heq ↦ h fun j _ ↦ congrFun heq j]
@[simp] theorem subsystemLift_add [NonAssocSemiring R] (i : ι) (A B : Matrix (α i) (α i) R) :
    subsystemLift i (A + B) = subsystemLift i A + subsystemLift i B := by
  ext σ τ; by_cases h : ∀ j, j ≠ i → σ j = τ j <;> [simp [eq_true h]; simp [eq_false h]]
@[simp] theorem subsystemLift_smul {S : Type*} [MulZeroOneClass R] [SMulZeroClass S R]
    (i : ι) (c : S) (A : Matrix (α i) (α i) R) :
    subsystemLift i (c • A) = c • subsystemLift i A := by
  ext σ τ; by_cases h : ∀ j, j ≠ i → σ j = τ j <;> [simp [eq_true h]; simp [eq_false h]]
@[simp] theorem subsystemLift_mul [Semiring R] [∀ j, Fintype (α j)] (i : ι)
    (A B : Matrix (α i) (α i) R) :
    subsystemLift i (A * B) = subsystemLift i A * subsystemLift i B := by
  apply sitePerm_injective i; simp only [sitePerm_mul, sitePerm_subsystemLift_self]
  ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
  by_cases h : τ₁ = τ₂ <;> simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, h]
end SubsystemLift
section MultiKronecker
variable {ι R : Type*} {α : ι → Type*}
section PiKronecker
variable [Fintype ι]
def piKronecker [CommMonoid R] (M : ∀ i, Matrix (α i) (α i) R) :
    Matrix (∀ i, α i) (∀ i, α i) R := of fun σ τ ↦ ∏ i, M i (σ i) (τ i)
@[simp, grind =] theorem piKronecker_apply [CommMonoid R] (M : ∀ i, Matrix (α i) (α i) R)
    (σ τ : ∀ i, α i) : piKronecker M σ τ = ∏ i, M i (σ i) (τ i) := by rfl
@[simp] theorem piKronecker_one [CommMonoidWithZero R] [∀ i, DecidableEq (α i)] :
    piKronecker (fun i ↦ (1 : Matrix (α i) (α i) R)) = 1 := by
  classical
  ext σ τ; by_cases h : σ = τ
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    simpa [piKronecker_apply, Matrix.one_apply, h] using
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
theorem piKronecker_mul [DecidableEq ι] [CommSemiring R] [∀ i, Fintype (α i)]
    (M N : ∀ i, Matrix (α i) (α i) R) :
    piKronecker M * piKronecker N = piKronecker (fun i ↦ M i * N i) := by
  ext σ τ; simp only [Matrix.mul_apply, piKronecker_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i k ↦ M i (σ i) k * N i k (τ i)).symm
@[simp] theorem piKronecker_conjTranspose [CommMonoid R] [StarMul R]
    (M : ∀ i, Matrix (α i) (α i) R) :
    (piKronecker M)ᴴ = piKronecker (fun i ↦ (M i)ᴴ) := by ext σ τ; simp [star_prod]
theorem sitePerm_piKronecker [DecidableEq ι] [CommMonoid R] (i : ι)
    (M : ∀ j, Matrix (α j) (α j) R) :
    sitePerm i (piKronecker M) =
      piKronecker (fun j : {j : ι // j ≠ i} ↦ M j.1) ⊗ₖ M i := by
  ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
  simp only [sitePerm_apply, piKronecker_apply, kronecker_apply]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, piSplitRight_symm_apply_self,
    piSplitRight_symm_apply_self, mul_comm]; congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [piSplitRight_symm_apply_ne j.2, piSplitRight_symm_apply_ne j.2]
private lemma piKronecker_eq_one_of_isEmpty [CommMonoidWithZero R] [∀ i, DecidableEq (α i)]
    [IsEmpty ι] (M : ∀ i, Matrix (α i) (α i) R) : piKronecker M = 1 := by
  ext σ τ; simp [show σ = τ from funext fun i ↦ (IsEmpty.false i).elim, Matrix.one_apply]
end PiKronecker
section MultiKroneckerSum
variable [Fintype ι] [DecidableEq ι] [∀ j, DecidableEq (α j)]
def multiKroneckerSum [NonAssocSemiring R] (U : ∀ i, Matrix (α i) (α i) R) :
    Matrix (∀ i, α i) (∀ i, α i) R := ∑ i, subsystemLift i (U i)
theorem multiKroneckerSum_def [NonAssocSemiring R] (U : ∀ i, Matrix (α i) (α i) R) :
    multiKroneckerSum U = ∑ i, subsystemLift i (U i) := by rfl
private lemma sitePerm_subsystemLift_of_ne [MulZeroOneClass R] {i k : ι} (hk : k ≠ i)
    (A : Matrix (α k) (α k) R) :
    sitePerm i (subsystemLift k A) =
      subsystemLift (ι := {j : ι // j ≠ i}) ⟨k, hk⟩ A ⊗ₖ
        (1 : Matrix (α i) (α i) R) := by
  ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
  simp only [sitePerm_apply, subsystemLift_apply, kronecker_apply, Matrix.one_apply]
  by_cases ha : a₁ = a₂
  · subst ha
    have hiff : (∀ j, j ≠ k → (piSplitRight i α).symm (τ₁, a₁) j =
          (piSplitRight i α).symm (τ₂, a₁) j) ↔
        ∀ j : {j : ι // j ≠ i}, j ≠ ⟨k, hk⟩ → τ₁ j = τ₂ j :=
      ⟨fun h j hjk ↦ by simpa [j.2] using h j.1 (fun heq ↦ hjk (Subtype.ext heq)),
       fun h j hjk ↦ if hji : j = i then by subst hji; simp else by
         simpa [hji] using h ⟨j, hji⟩ (fun heq ↦ hjk (congrArg Subtype.val heq))⟩
    by_cases hcond : ∀ j : {j : ι // j ≠ i}, j ≠ ⟨k, hk⟩ → τ₁ j = τ₂ j
    · simp only [eq_true hcond, eq_true (hiff.mpr hcond), ↓reduceIte,
        piSplitRight_symm_apply_ne hk, mul_one]
    · simp only [eq_false hcond, eq_false (mt hiff.mp hcond), ↓reduceIte, zero_mul]
  · simp [ha, eq_false fun h : ∀ j, j ≠ k → (piSplitRight i α).symm (τ₁, a₁) j =
      (piSplitRight i α).symm (τ₂, a₂) j ↦ ha (by simpa using h i hk.symm)]
theorem sitePerm_multiKroneckerSum [Semiring R] (i : ι) (U : ∀ j, Matrix (α j) (α j) R) :
    sitePerm i (multiKroneckerSum U) =
      kroneckerSum (multiKroneckerSum (fun j : {j : ι // j ≠ i} ↦ U j.1)) (U i) := by
  rw [multiKroneckerSum_def, kroneckerSum_def, multiKroneckerSum_def,
    show sitePerm i (∑ k, subsystemLift k (U k)) =
      ∑ k, sitePerm i (subsystemLift k (U k)) by ext p q; simp [Matrix.sum_apply],
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sitePerm_subsystemLift_self, add_comm,
    show (∑ j : {j : ι // j ≠ i}, subsystemLift j (U j.1)) ⊗ₖ
        (1 : Matrix (α i) (α i) R) =
      ∑ j : {j : ι // j ≠ i}, subsystemLift j (U j.1) ⊗ₖ (1 : Matrix (α i) (α i) R) by
      ext p q; simp [Matrix.sum_apply, Finset.sum_mul]]
  congr 1; exact (Finset.sum_bij (fun j _ ↦ j.1)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, Finset.ne_of_mem_erase hk⟩, Finset.mem_univ _, rfl⟩)
    fun j _ ↦ (sitePerm_subsystemLift_of_ne j.2 (U j.1)).symm).symm
end MultiKroneckerSum
section ExpLog
variable {𝕜 : Type*} [RCLike 𝕜]
theorem exp_kroneckerSum {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m m 𝕜) (B : Matrix n n 𝕜) :
    exp (kroneckerSum A B) = exp A ⊗ₖ exp B := by
  rw [kroneckerSum_def, Matrix.exp_add_of_commute _ _ (commute_kronecker_one_one_kronecker A B),
    exp_kronecker_one, exp_one_kronecker, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
theorem exp_multiKroneckerSum [Fintype ι] [DecidableEq ι] [∀ j, Fintype (α j)]
    [∀ j, DecidableEq (α j)] (U : ∀ i, Matrix (α i) (α i) 𝕜) :
    exp (multiKroneckerSum U) = piKronecker (fun i ↦ exp (U i)) := by
  induction hn : Fintype.card ι generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    rw [show multiKroneckerSum U = 0 by simp [multiKroneckerSum_def],
      NormedSpace.exp_zero, piKronecker_eq_one_of_isEmpty]
  | succ n ih =>
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    apply sitePerm_injective i₀
    rw [← exp_sitePerm, sitePerm_multiKroneckerSum, exp_kroneckerSum,
      ih _ (by rw [Fintype.card_subtype_compl, hn]; simp), sitePerm_piKronecker]
end ExpLog
end MultiKronecker
end Matrix
end
end
end

/-! GeneratorCoordinates -/
section
/-! Coordinate changes between the mission's eigendecomposition and the
spectral-calculus, energy-subtype formula used by the Formal Papers proof. -/

namespace HeisenbergPort
open Matrix
open scoped Matrix
variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]

theorem specProj_cfc {H : Matrix d d ℂ} (hH : H.IsHermitian) (E : ℝ) :
    MFHeisGibbs.specProj hH E = cfc (Set.indicator {E} (1 : ℝ → ℝ)) H := by
  classical
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, MFHeisGibbs.specProj]
  have hd : (fun i => if hH.eigenvalues i = E then (1 : ℂ) else 0) =
      RCLike.ofReal ∘ (Set.indicator {E} (1 : ℝ → ℝ)) ∘ hH.eigenvalues := by
    funext i
    by_cases h : hH.eigenvalues i = E <;> simp [h, Function.comp_def]
  rw [hd]
  rfl

theorem bohrFrequencies_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    MFHeisGibbs.bohrFreqs hH =
      Finset.univ.image (fun p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH =>
        (p.1 : ℝ) - (p.2 : ℝ)) := by
  classical
  ext w
  simp only [MFHeisGibbs.bohrFreqs, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists, Subtype.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

theorem bohrComponent_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : Matrix d d ℂ) (w : ℝ) :
    MFHeisGibbs.bohrComp hH A w =
      ∑ p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH,
        if (p.1 : ℝ) - (p.2 : ℝ) = w then
          cfc (Set.indicator {(p.1 : ℝ)} (1 : ℝ → ℝ)) H * A *
            cfc (Set.indicator {(p.2 : ℝ)} (1 : ℝ → ℝ)) H else 0 := by
  classical
  let levels := MFHeisGibbs.specFinset hH
  let f (x y : ℝ) : Matrix d d ℂ :=
    if x - y = w then cfc (Set.indicator {x} (1 : ℝ → ℝ)) H * A *
      cfc (Set.indicator {y} (1 : ℝ → ℝ)) H else 0
  simp only [MFHeisGibbs.bohrComp, specProj_cfc, Fintype.sum_prod_type]
  change (∑ x ∈ levels, ∑ y ∈ levels, f x y) = ∑ x : levels, ∑ y : levels, f x y
  rw [Finset.sum_coe_sort levels (fun x : ℝ => ∑ y : levels, f x y)]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort levels (f x)).symm

theorem daviesGen_action {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : k → Matrix d d ℂ)
    (β : ℝ) (X : Matrix d d ℂ) :
    DaviesMFHeis.daviesGen hH (DaviesMFHeis.metropolis β) A X =
      ∑ w ∈ MFHeisGibbs.bohrFreqs hH, (min 1 (Real.exp (-β * w)) : ℝ) •
        ∑ j, let B := MFHeisGibbs.bohrComp hH (A j) w
             Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B)) := by
  classical
  simp [DaviesMFHeis.daviesGen, DaviesMFHeis.metropolis, DaviesMFHeis.dissipator,
    LinearMap.sum_apply, mul_assoc, neg_mul, Complex.coe_smul]

end HeisenbergPort
end

/-! Papers.arxiv_2607_21798.EnergyNormalization -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Energy conventions in the mean-field Heisenberg model

The energies in Appendix A.3.3 refer to the Hamiltonian in Eq. (1.1). Section 2
uses a shifted and rescaled energy. The following identities compare their Gibbs
weights and the Metropolis factors in Definition 2.5 on common spin sectors.
-/

namespace Papers.arxiv_2607_21798

section

/-- Energy in a spin-`s` sector from the last display of Appendix A.3.3. -/
noncomputable def pairEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  3 / 8 - s * (s + 1) / (2 * (n : ℕ))

/-- Shifted and rescaled energy in Proposition 2.3 and Remark 2.4. -/
noncomputable def workingEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  -(s * (s + 1)) / (n : ℕ)

/-- Formula for the working sector energy. -/
theorem workingEnergy_def (n : ℕ+) (s : ℝ) :
    workingEnergy n s = -(s * (s + 1)) / (n : ℕ) := rfl

/-- Working energy gap between adjacent spin sectors. -/
theorem workingEnergy_sub_succ (n : ℕ+) (s : ℝ) :
    workingEnergy n s - workingEnergy n (s + 1) = 2 * (s + 1) / (n : ℕ) := by
  simp only [workingEnergy]
  ring

/-- Exact relation between the sector energy conventions. -/
theorem pairEnergy_eq (n : ℕ+) (s : ℝ) :
    pairEnergy n s = 3 / 8 + workingEnergy n s / 2 := by
  have hn : (n : ℕ) ≠ 0 := n.ne_zero
  unfold pairEnergy workingEnergy
  field_simp
  ring

/-- The additive shift disappears from a Bohr frequency. -/
theorem pairEnergy_sub (n : ℕ+) (s t : ℝ) :
    pairEnergy n s - pairEnergy n t = (workingEnergy n s - workingEnergy n t) / 2 := by
  rw [pairEnergy_eq, pairEnergy_eq]
  ring

/-- The unnormalized Gibbs weights differ by a sector-independent factor at matched temperatures. -/
theorem pairEnergy_boltzmann (n : ℕ+) (β s : ℝ) :
    Real.exp (-β * pairEnergy n s) =
      Real.exp (-β * (3 / 8)) * Real.exp (-(β / 2) * workingEnergy n s) := by
  rw [← Real.exp_add, pairEnergy_eq]
  congr 1
  ring

/-- Equality of each Metropolis coefficient after matching the inverse temperatures. -/
theorem pairEnergy_metropolis (n : ℕ+) (β s t : ℝ) :
    min 1 (Real.exp (-β * (pairEnergy n s - pairEnergy n t))) =
      min 1 (Real.exp (-(β / 2) * (workingEnergy n s - workingEnergy n t))) := by
  rw [pairEnergy_sub]
  ring_nf

/-- For two qubits the spin-zero to spin-one level spacing distinguishes the conventions. -/
theorem two_qubit_level_spacings :
    pairEnergy 2 0 - pairEnergy 2 1 = 1 / 2 ∧ workingEnergy 2 0 - workingEnergy 2 1 = 1 := by
  norm_num [pairEnergy, workingEnergy]

end

end Papers.arxiv_2607_21798
end

/-! Papers.arxiv_2607_21798.SpinBohr -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Bohr components under the two Hamiltonian conventions

The calculations use the same spin-space projectors on both sides, as in Proposition 2.3
and Appendix A.3.3. They apply to any family of matrices assigned to those sectors. In
particular, the regrouping of degenerate Bohr frequencies does not require a simple spectrum.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]

/-- Distinct differences of sector energies. An ordered pair indexes target then source. -/
noncomputable def sectorFrequencies (energy : ι → ℝ) : Finset ℝ :=
  Finset.univ.image (fun p : ι × ι ↦ energy p.1 - energy p.2)

/-- The component of a jump at a given Bohr frequency in a spin-sector decomposition. -/
noncomputable def sectorComponent (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) : Matrix d d ℂ :=
  ∑ p : ι × ι, if energy p.1 - energy p.2 = ω then P p.1 * J * P p.2 else 0

/-- Definition 2.5 evaluated using sector energies and projectors, including the loss term. -/
noncomputable def sectorDavies (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ ω ∈ sectorFrequencies energy, (min 1 (Real.exp (-β * ω)) : ℝ) •
    ∑ k, let B := sectorComponent energy P (J k) ω
         Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B))

/-- Passing to Eq. (1.1) halves the set of distinct working frequencies bijectively. -/
theorem sectorFrequencies_pair (n : ℕ+) (s : ι → ℝ) :
    sectorFrequencies (pairEnergy n ∘ s) =
      (sectorFrequencies (workingEnergy n ∘ s)).image (· / 2) := by
  unfold sectorFrequencies
  rw [Finset.image_image]
  apply Finset.image_congr
  intro p _
  exact pairEnergy_sub n _ _

/-- The jumps have identical components at corresponding frequencies. -/
theorem sectorComponent_pair (n : ℕ+) (s : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) :
    sectorComponent (pairEnergy n ∘ s) P J (ω / 2) =
      sectorComponent (workingEnergy n ∘ s) P J ω := by
  have half_eq (x y : ℝ) : x / 2 = y / 2 ↔ x = y := by constructor <;> intro h <;> linarith
  simp only [sectorComponent, Function.comp_apply, pairEnergy_sub, half_eq]

/-- With the common spectral projectors, Eq. (1.1) at `β` and the working Hamiltonian at
`β/2` give exactly the same Heisenberg-picture Davies map on each observable. -/
theorem sectorDavies_pair (n : ℕ+) (s : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    sectorDavies (pairEnergy n ∘ s) P J β X =
      sectorDavies (workingEnergy n ∘ s) P J (β / 2) X := by
  unfold sectorDavies
  rw [sectorFrequencies_pair, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro ω _
    simp only [sectorComponent_pair, show -β * (ω / 2) = -(β / 2) * ω by ring]
  · intro x _ y _ h
    linarith [show x / 2 = y / 2 from h]

/-- Frequency filtering is complex-linear in the jump operator. -/
theorem sectorComponent_sum_smul (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (z : a → ℂ) (J : a → Matrix d d ℂ) (ω : ℝ) :
    sectorComponent energy P (∑ k, z k • J k) ω =
      ∑ k, z k • sectorComponent energy P (J k) ω := by
  classical
  simp only [sectorComponent, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : energy p.1 - energy p.2 = ω
  · simp [hp, Finset.mul_sum, Finset.sum_mul]
  · simp [hp]

private theorem sandwich_unitary [DecidableEq a] (U : Matrix.unitaryGroup a ℂ)
    (J : a → Matrix d d ℂ) (X : Matrix d d ℂ) :
    ∑ k, (∑ b, U k b • J b)ᴴ * X * (∑ b, U k b • J b) = ∑ b, (J b)ᴴ * X * J b := by
  classical
  have hU (b c : a) : ∑ k, U k b * (starRingEnd ℂ) (U k c) = if c = b then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose, mul_comm] using
      congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) c) b
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
    Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  calc
    _ = ∑ c, (if c = b then (1 : ℂ) else 0) • ((J c)ᴴ * X * J b) := by
      apply Finset.sum_congr rfl
      intro c _
      exact congrArg (fun z : ℂ ↦ z • ((J c)ᴴ * X * J b)) (hU b c)
    _ = _ := by simp [ite_smul]

/-- Lemma E.1. A unitary rotation of the jump labels preserves the full Davies generator. -/
theorem sectorDavies_unitary [DecidableEq a] (U : Matrix.unitaryGroup a ℂ)
    (energy : ι → ℝ) (P : ι → Matrix d d ℂ) (J : a → Matrix d d ℂ) (β : ℝ)
    (X : Matrix d d ℂ) :
    sectorDavies energy P (fun k ↦ ∑ b, U k b • J b) β X = sectorDavies energy P J β X := by
  classical
  unfold sectorDavies
  apply Finset.sum_congr rfl
  intro ω _
  apply congrArg (fun M : Matrix d d ℂ ↦ (min 1 (Real.exp (-β * ω)) : ℝ) • M)
  simp only [sectorComponent_sum_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  let T := fun b ↦ sectorComponent energy P (J b) ω
  have h := sandwich_unitary U T (1 : Matrix d d ℂ)
  simp only [mul_one] at h
  have hx := sandwich_unitary U T X
  exact congrArg₂ (· - ·) hx
    (congrArg (fun M : Matrix d d ℂ ↦ (1 / 2 : ℂ) • (M * X + X * M)) h)

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.DaviesSymmetry -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Covariance of the frequency-resolved Davies generator

Appendix B, Proposition B.2, expands the gain term through the unfiltered jump twirl.
This argument keeps all ordered pairs at a given frequency, including resonances.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]

private abbrev Papers_arxiv_2607_21798_DaviesSymmetry_Mat (d : Type*) := Matrix d d ℂ

private theorem gain_expansion (E : ι → ℝ) (P : ι → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) (J : a → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d)
    (ω : ℝ) (X : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) :
    let D := (Finset.univ : Finset (ι × ι)).filter (fun p ↦ E p.1 - E p.2 = ω)
    ∑ k, (sectorComponent E P (J k) ω)ᴴ * X * sectorComponent E P (J k) ω =
      ∑ q ∈ D, ∑ p ∈ D, (P p.2)ᴴ * (∑ k, (J k)ᴴ * ((P p.1)ᴴ * X * P q.1) * J k) * P q.2 := by
  classical
  intro D
  have hc (k : a) : sectorComponent E P (J k) ω = ∑ p ∈ D, P p.1 * J k * P p.2 := by
    simp only [D, Finset.sum_filter, sectorComponent]
  simp only [hc, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]

private theorem gain_covariant (φ : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d ≃⋆ₐ[ℂ] Papers_arxiv_2607_21798_DaviesSymmetry_Mat d)
    (E : ι → ℝ) (P : ι → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) (J : a → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) (hP : ∀ i, φ (P i) = P i)
    (hT : ∀ Y : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d, φ (∑ k, (J k)ᴴ * Y * J k) = ∑ k, (J k)ᴴ * φ Y * J k)
    (ω : ℝ) (X : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) :
    φ (∑ k, (sectorComponent E P (J k) ω)ᴴ * X * sectorComponent E P (J k) ω) =
      ∑ k, (sectorComponent E P (J k) ω)ᴴ * φ X * sectorComponent E P (J k) ω := by
  have hpstar (i : ι) : φ (P i)ᴴ = (P i)ᴴ := by
    simp only [← Matrix.star_eq_conjTranspose, map_star, hP]
  rw [gain_expansion, gain_expansion, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [map_mul, hP, hpstar, hT]

/-- Proposition B.2 in a common spectral resolution. If conjugation fixes each sector projector
and commutes with the jump twirl, it commutes with every term of the Davies generator. -/
theorem sectorDavies_covariant (φ : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix d d ℂ)
    (E : ι → ℝ) (P : ι → Matrix d d ℂ) (J : a → Matrix d d ℂ)
    (hP : ∀ i, φ (P i) = P i)
    (hT : ∀ Y : Matrix d d ℂ, φ (∑ k, (J k)ᴴ * Y * J k) = ∑ k, (J k)ᴴ * φ Y * J k)
    (β : ℝ) (X : Matrix d d ℂ) :
    φ (sectorDavies E P J β X) = sectorDavies E P J β (φ X) := by
  classical
  unfold sectorDavies
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro ω _
  have hgain := gain_covariant φ E P J hP hT ω X
  have hloss := gain_covariant φ E P J hP hT ω 1
  simp only [map_one, mul_one] at hloss
  simp only [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  rw [← algebraMap_smul ℂ (min 1 (Real.exp (-β * ω))), map_smul]
  simp only [map_sub, map_smul, map_add, map_mul, hgain, hloss, algebraMap_smul]

end Papers.arxiv_2607_21798
end
end

/-! variational.SpectralCalculus -/
section
/-
Includes results of the Tau Ceti contributors, Copyright (c) 2026, and PaperLib.
Released under the Apache 2.0 license.
-/
/-! # Spectral projector facts needed by the finite Davies generator

The trace and functional-calculus multiplication formulas are from TauCeti's
`Analysis.Matrix.FunctionalCalculus`. Projector absorption and resolution of
the identity are from PaperLib's `Analysis.Matrix.MatrixPinching.Pinching`.
-/

section
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

theorem IsHermitian.mul_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    A * cfc f A = cfc (fun x ↦ x * f x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]

/-- Multiplying the functional calculus by its Hermitian matrix on the right multiplies the
scalar function by the identity. -/
theorem IsHermitian.cfc_mul (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A * A = cfc (fun x ↦ f x * x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]

theorem IsHermitian.trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : 𝕜) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  rfl

end Matrix

namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]

/-- Spectral projector $P_A(\mu) = \mathbf{1}_{\{\mu\}}(A)$ of a square matrix $A$ onto its
$\mu$-eigenspace, defined via the real continuous functional calculus. When $A$ is not Hermitian or
$\mu \notin \mathrm{spec}_{\mathbb{R}}(A)$, this evaluates to $0$. -/
noncomputable def eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) : Matrix d d 𝕜 :=
  cfc (Set.indicator {μ} 1) A

/-- Definitional unfolding of `PaperLib.Matrix.eigenspaceProj` via `cfc`. -/
theorem eigenspaceProj_def (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ = cfc (Set.indicator {μ} 1) A := by rfl

/-- Spectral projections are Hermitian. -/
theorem isHermitian_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ).IsHermitian :=
  (cfc_predicate (Set.indicator {μ} (1 : ℝ → ℝ)) A : IsSelfAdjoint _).isHermitian

/-- Conjugate-transpose invariance $(P_A(\mu))^* = P_A(\mu)$ of the spectral projector. -/
@[simp, grind =]
theorem eigenspaceProj_conjTranspose (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ)ᴴ = eigenspaceProj A μ :=
  (isHermitian_eigenspaceProj A μ).eq

/-- If $X$ commutes with $A$, then $X$ commutes with every spectral projector $P_A(\mu)$. -/
theorem commute_eigenspaceProj_of_commute {A X : Matrix d d 𝕜} (hX : Commute A X) (μ : ℝ) :
    Commute (eigenspaceProj A μ) X :=
  hX.cfc_real _

/-- Left eigenvalue absorption $A P_A(\mu) = \mu P_A(\mu)$ for a Hermitian matrix $A$. -/
theorem IsHermitian.mul_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    A * eigenspaceProj A μ = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.mul_cfc, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]

/-- Right eigenvalue absorption $P_A(\mu) A = \mu P_A(\mu)$ for a Hermitian matrix $A$. -/
theorem IsHermitian.eigenspaceProj_mul {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    eigenspaceProj A μ * A = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.cfc_mul, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]

/-- Every Hermitian matrix $A$ commutes with its spectral projectors $P_A(\mu)$. -/
theorem IsHermitian.commute_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    Commute A (eigenspaceProj A μ) := by
  rw [commute_iff_eq, IsHermitian.mul_eigenspaceProj hA, IsHermitian.eigenspaceProj_mul hA]

/-- Resolution of the identity over any finite superset $s \supseteq \mathrm{spec}_{\mathbb{R}}(A)$
for a Hermitian matrix $A$. -/
theorem IsHermitian.sum_eigenspaceProj_of_subset_spectrum {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) {s : Finset ℝ} (hs : spectrum ℝ A ⊆ ↑s) :
    ∑ μ ∈ s, eigenspaceProj A μ = 1 := by
  simp only [eigenspaceProj_def]
  rw [← cfc_sum (fun μ ↦ Set.indicator {μ} (1 : ℝ → ℝ)) A s
      (fun μ _ ↦ A.finite_real_spectrum.continuousOn _),
    ← cfc_one ℝ A hA.isSelfAdjoint]
  refine cfc_congr fun x hx ↦ ?_
  rw [Finset.sum_apply, Finset.sum_eq_single x]
  · simp
  · intro μ _ hμx
    exact Set.indicator_of_notMem (by simp [hμx.symm]) 1
  · intro hx'
    exact False.elim (hx' (hs hx))

end PaperLib.Matrix
end
end

/-! Papers.arxiv_2607_21798.DaviesGenerator -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The Davies generator of a Hermitian matrix

The finite set of distinct energies and the canonical spectral projections implement
Definition 2.5 without any choice of basis within a degenerate eigenspace.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]

/-- The set of distinct energies of a Hamiltonian. -/
noncomputable def energyLevels (H : Matrix d d ℂ) (hH : H.IsHermitian) : Finset ℝ :=
  Finset.univ.image hH.eigenvalues

/-- The energy labels used in the frequency sum are precisely the real spectrum. -/
theorem energyLevels_eq_spectrum (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    (energyLevels H hH : Set ℝ) = spectrum ℝ H := by
  simp [energyLevels, hH.spectrum_real_eq_range_eigenvalues]

/-- The spectral projections in Definition 2.5 resolve the identity. -/
theorem sum_energyLevel_projectors (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    ∑ μ ∈ energyLevels H hH, PaperLib.Matrix.eigenspaceProj H μ = 1 :=
  PaperLib.Matrix.IsHermitian.sum_eigenspaceProj_of_subset_spectrum hH
    (energyLevels_eq_spectrum H hH).ge

/-- The Heisenberg-picture Davies generator with the Metropolis rates specified in Section 2. -/
noncomputable def hamiltonianDavies (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorDavies (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H (μ : ℝ)) J β X

/-- The Davies generator as a complex-linear operator on observables. -/
noncomputable def daviesLinearMap (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun := hamiltonianDavies H hH J β
  map_add' X Y := by
    unfold hamiltonianDavies sectorDavies
    simp only [mul_add, add_mul, smul_add, add_add_add_comm, add_sub_add_comm,
      Finset.sum_add_distrib]
  map_smul' c X := by
    unfold hamiltonianDavies sectorDavies
    simp only [RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_comm _ c,
      ← smul_sub, Finset.smul_sum]

/-- Evaluation of the linear operator reproduces the frequency sum in Definition 2.5. -/
theorem daviesLinearMap_apply (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    daviesLinearMap H hH J β X = hamiltonianDavies H hH J β X := by
  unfold daviesLinearMap
  rfl

/-- The identity observable is fixed under the time evolution generated by Definition 2.5. -/
theorem hamiltonianDavies_one (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) : hamiltonianDavies H hH J β 1 = 0 := by
  have h (B : Matrix d d ℂ) :
      Bᴴ * 1 * B - (1 / 2 : ℂ) • (Bᴴ * B * 1 + 1 * (Bᴴ * B)) = 0 := by
    rw [mul_one, mul_one, one_mul, ← two_smul ℂ, smul_smul]
    norm_num
  simp only [hamiltonianDavies, sectorDavies, h, Finset.sum_const_zero, smul_zero]

/-- At a zero Hamiltonian all jumps have the single frequency zero. -/
theorem hamiltonianDavies_zero_hamiltonian [Nonempty d] (J : a → Matrix d d ℂ) (β : ℝ)
    (X : Matrix d d ℂ) :
    hamiltonianDavies 0 Matrix.isHermitian_zero J β X =
      ∑ k, ((J k)ᴴ * X * J k - (1 / 2 : ℂ) • ((J k)ᴴ * J k * X + X * ((J k)ᴴ * J k))) := by
  classical
  have hE : energyLevels (0 : Matrix d d ℂ) Matrix.isHermitian_zero = {0} := by
    rw [energyLevels, (Matrix.isHermitian_zero (n := d) (α := ℂ)).eigenvalues_eq_zero_iff.mpr rfl]
    exact Finset.image_const Finset.univ_nonempty 0
  have hP : PaperLib.Matrix.eigenspaceProj (0 : Matrix d d ℂ) 0 = 1 := by
    simpa [hE] using sum_energyLevel_projectors (0 : Matrix d d ℂ) Matrix.isHermitian_zero
  unfold hamiltonianDavies sectorDavies
  rw [hE]
  have hz (x : ({0} : Finset ℝ)) : (x : ℝ) = 0 := Finset.mem_singleton.mp x.property
  let _ : Unique ({0} : Finset ℝ) :=
    { default := ⟨0, Finset.mem_singleton_self 0⟩, uniq := fun x ↦ Subtype.ext (hz x) }
  have hf : sectorFrequencies (fun x : ({0} : Finset ℝ) ↦ (x : ℝ)) = {0} := by
    simp only [sectorFrequencies, hz, sub_self, Finset.image_const Finset.univ_nonempty]
  have hc (B : Matrix d d ℂ) : sectorComponent (fun x : ({0} : Finset ℝ) ↦ (x : ℝ))
      (fun x ↦ PaperLib.Matrix.eigenspaceProj (0 : Matrix d d ℂ) x.val) B 0 = B := by
    simp [sectorComponent, hz, hP]
  rw [hf, Finset.sum_singleton]
  simp only [hc, mul_zero, Real.exp_zero, min_self, one_smul]

/-- Lemma E.1 for the actual spectral resolution of an arbitrary Hermitian Hamiltonian. -/
theorem hamiltonianDavies_unitary [DecidableEq a] (U : Matrix.unitaryGroup a ℂ)
    (H : Matrix d d ℂ) (hH : H.IsHermitian) (J : a → Matrix d d ℂ) (β : ℝ)
    (X : Matrix d d ℂ) :
    hamiltonianDavies H hH (fun k ↦ ∑ b, U k b • J b) β X = hamiltonianDavies H hH J β X :=
  sectorDavies_unitary U _ _ _ _ _

/-- Proposition B.2. Each unitary symmetry of the Hamiltonian and the jump twirl intertwines
its Davies map. Applying the statement to each representative gives the group version. -/
theorem hamiltonianDavies_covariant (U : Matrix.unitaryGroup d ℂ) (H : Matrix d d ℂ)
    (hH : H.IsHermitian) (J : a → Matrix d d ℂ) (β : ℝ) (hU : Commute H U.val)
    (hT : ∀ Y : Matrix d d ℂ,
      U.val * (∑ k, (J k)ᴴ * Y * J k) * U.valᴴ = ∑ k, (J k)ᴴ * (U.val * Y * U.valᴴ) * J k)
    (X : Matrix d d ℂ) :
    U.val * hamiltonianDavies H hH J β X * U.valᴴ =
      hamiltonianDavies H hH J β (U.val * X * U.valᴴ) := by
  unfold hamiltonianDavies
  apply sectorDavies_covariant (Unitary.conjStarAlgAut ℂ _ U) _ _ _ _ hT
  intro μ
  change U.val * PaperLib.Matrix.eigenspaceProj H (μ : ℝ) * U.valᴴ = _
  rw [← (PaperLib.Matrix.commute_eigenspaceProj_of_commute hU (μ : ℝ)).eq, mul_assoc]
  have hu : U.val * U.valᴴ = 1 := U.property.2
  rw [hu, mul_one]

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.ThermalBohr -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Gibbs weights and Bohr components

The positive exponential of the Hamiltonian weights the KMS pairing. Frequency filtering
preserves the modular commutation law even if several pairs of energies have the same gap.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]

/-- The unnormalized positive Gibbs weight obtained by real functional calculus. -/
noncomputable def thermalWeight (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  cfc (fun x : ℝ ↦ Real.exp (-β * x)) H

/-- The trace partition function, counting energy multiplicities. -/
noncomputable def thermalPartition (H : Matrix d d ℂ) (β : ℝ) : ℝ :=
  (thermalWeight H β).trace.re

/-- The normalized Gibbs density at inverse temperature β. -/
noncomputable def thermalDensity (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  (thermalPartition H β)⁻¹ • thermalWeight H β

/-- The KMS pairing with the Gibbs state. The two half weights together supply one
partition function in the denominator. -/
noncomputable def gibbsKMS (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) : ℂ :=
  (thermalWeight H (β / 2) * Xᴴ * thermalWeight H (β / 2) * Y).trace / thermalPartition H β

/-- A positive-size Hilbert space has strictly positive partition function. -/
theorem thermalPartition_pos [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < thermalPartition H β := by
  rw [thermalPartition, thermalWeight, hH.trace_cfc]
  change 0 < (∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)).re
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Hermiticity of the Gibbs weight. -/
theorem thermalWeight_isHermitian (H : Matrix d d ℂ) (β : ℝ) :
    (thermalWeight H β).IsHermitian :=
  (cfc_predicate (fun x : ℝ ↦ Real.exp (-β * x)) H : IsSelfAdjoint _)

/-- Thermal weights add their inverse temperatures under multiplication. -/
theorem thermalWeight_mul (H : Matrix d d ℂ) (β γ : ℝ) :
    thermalWeight H β * thermalWeight H γ = thermalWeight H (β + γ) := by
  unfold thermalWeight
  rw [← cfc_mul _ _ H (H.finite_real_spectrum.continuousOn _)
    (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

private theorem thermalWeight_mul_projector (H : Matrix d d ℂ) (β μ : ℝ) :
    thermalWeight H β * PaperLib.Matrix.eigenspaceProj H μ =
      Real.exp (-β * μ) • PaperLib.Matrix.eigenspaceProj H μ := by
  rw [thermalWeight, PaperLib.Matrix.eigenspaceProj_def, ← cfc_mul _ _ H
    (H.finite_real_spectrum.continuousOn _) (H.finite_real_spectrum.continuousOn _),
    ← cfc_const_mul _ _ H (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  by_cases hx : x = μ <;> simp [hx]

private theorem projector_mul_thermalWeight (H : Matrix d d ℂ) (β μ : ℝ) :
    PaperLib.Matrix.eigenspaceProj H μ * thermalWeight H β =
      Real.exp (-β * μ) • PaperLib.Matrix.eigenspaceProj H μ := by
  have h := congrArg Matrix.conjTranspose (thermalWeight_mul_projector H β μ)
  simpa only [Matrix.conjTranspose_mul, (thermalWeight_isHermitian H β).eq,
    PaperLib.Matrix.eigenspaceProj_conjTranspose, Matrix.conjTranspose_smul,
    star_trivial] using h

/-- In a Bohr component the left and right energy differ by exactly ω. -/
theorem thermalWeight_mul_component (H : Matrix d d ℂ) (hH : H.IsHermitian) (β ω : ℝ)
    (J : Matrix d d ℂ) :
    let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
    let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
    thermalWeight H β * sectorComponent E P J ω =
      Real.exp (-β * ω) • (sectorComponent E P J ω * thermalWeight H β) := by
  intro E P
  unfold sectorComponent
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · change (p.1 : ℝ) - (p.2 : ℝ) = ω at h
    simp only [P, ← mul_assoc, thermalWeight_mul_projector, Matrix.smul_mul]
    rw [mul_assoc _ _ (thermalWeight H β), projector_mul_thermalWeight, Matrix.mul_smul, smul_smul]
    rw [← Real.exp_add, ← h]
    congr 2
    ring
  · simp

/-- Negation preserves the finite set of Bohr frequencies. -/
theorem neg_mem_sectorFrequencies (E : ι → ℝ) (ω : ℝ) :
    -ω ∈ sectorFrequencies E ↔ ω ∈ sectorFrequencies E := by
  classical
  simp only [sectorFrequencies, Finset.mem_image, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨⟨x, y⟩, h⟩ <;> refine ⟨(y, x), ?_⟩ <;> dsimp at * <;> linarith

omit [DecidableEq d] in
/-- Taking an adjoint reverses the energy difference in a filtered jump. -/
theorem sectorComponent_adjoint (E : ι → ℝ) (P : ι → Matrix d d ℂ)
    (hP : ∀ u, (P u).IsHermitian) (J : Matrix d d ℂ) (ω : ℝ) :
    (sectorComponent E P J ω)ᴴ = sectorComponent E P Jᴴ (-ω) := by
  classical
  unfold sectorComponent
  rw [Matrix.conjTranspose_sum]
  refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ ?_
  rintro ⟨x, y⟩
  dsimp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  by_cases h : E x - E y = ω
  · have h' : E y - E x = -ω := by linarith
    simp only [h, h', ite_true, Matrix.conjTranspose_mul, (hP _).eq, mul_assoc]
  · have h' : E y - E x ≠ -ω := by intro he; apply h; linarith
    simp [h, h']

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.BohrOrthogonality -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Orthogonal frequency decomposition

Frequency components add back to the original observable and are mutually orthogonal in
the thermal KMS pairing. These facts refer to the whole component at each distinct frequency.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Frequency projection for an arbitrary observable, using the full Hamiltonian eigenspaces. -/
noncomputable def bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (ω : ℝ)
    (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorComponent (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H μ.val) X ω

/-- All distinct differences between energy levels of a Hermitian Hamiltonian. -/
noncomputable abbrev bohrFrequencies (H : Matrix d d ℂ) (hH : H.IsHermitian) :=
  sectorFrequencies (fun μ : energyLevels H hH ↦ (μ : ℝ))

/-- The sum of all Bohr components is the original operator. -/
theorem sum_bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (X : Matrix d d ℂ) :
    ∑ ω ∈ bohrFrequencies H hH, bohrComponent H hH ω X = X := by
  classical
  let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
  let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
  have hmem (p : energyLevels H hH × energyLevels H hH) :
      E p.1 - E p.2 ∈ sectorFrequencies E :=
    Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  have hsum : ∑ μ, P μ = 1 := by
    rw [Finset.sum_coe_sort]
    exact sum_energyLevel_projectors H hH
  change ∑ ω ∈ sectorFrequencies E, ∑ p : energyLevels H hH × energyLevels H hH,
    (if E p.1 - E p.2 = ω then P p.1 * X * P p.2 else 0) = X
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, hmem, ite_true, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul, mul_one]

/-- Filtering an observable at frequency ω produces an eigenoperator of the commutator
with H, with eigenvalue ω. -/
theorem hamiltonian_commutator_bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (ω : ℝ) (X : Matrix d d ℂ) :
    H * bohrComponent H hH ω X - bohrComponent H hH ω X * H = ω • bohrComponent H hH ω X := by
  unfold bohrComponent sectorComponent
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · rw [← mul_assoc, ← mul_assoc, PaperLib.Matrix.IsHermitian.mul_eigenspaceProj hH,
      mul_assoc _ _ H, PaperLib.Matrix.IsHermitian.eigenspaceProj_mul hH]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← sub_smul]
    exact congrArg (· • _) (by exact_mod_cast h : ((p.1 : ℝ) : ℂ) - ((p.2 : ℝ) : ℂ) = (ω : ℂ))
  · simp

private theorem kms_commutator_symm (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    (X Y : Matrix d d ℂ) :
    gibbsKMS H β (H * X - X * H) Y = gibbsKMS H β X (H * Y - Y * H) := by
  let R := thermalWeight H (β / 2)
  have hc : Commute R H := by
    unfold R thermalWeight
    exact (Commute.refl H).cfc_real _
  unfold gibbsKMS
  congr 1
  change (R * (H * X - X * H)ᴴ * R * Y).trace = (R * Xᴴ * R * (H * Y - Y * H)).trace
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hH.eq, mul_sub, sub_mul,
    Matrix.trace_sub, mul_assoc]
  congr 1
  · rw [← mul_assoc H R, ← hc.eq, mul_assoc]
  · calc
      _ = (H * (R * (Xᴴ * (R * Y)))).trace := by
        rw [← mul_assoc R H, hc.eq, mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm H]; simp only [mul_assoc]

/-- Eigenspaces of the Hamiltonian commutator at distinct frequencies are KMS orthogonal. -/
theorem gibbsKMS_orthogonal_of_commutator (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    {ω ν : ℝ} (hne : ω ≠ ν) (X Y : Matrix d d ℂ)
    (hX : H * X - X * H = ω • X) (hY : H * Y - Y * H = ν • Y) :
    gibbsKMS H β X Y = 0 := by
  have h := kms_commutator_symm H hH β X Y
  rw [hX, hY] at h
  let g := gibbsKMS H β X Y
  have hh : (ω : ℂ) * g = (ν : ℂ) * g := by
    simpa only [g, gibbsKMS, Matrix.conjTranspose_smul, star_trivial, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_div_assoc] using h
  exact (mul_eq_zero.mp (show ((ω : ℂ) - ν) * g = 0 by rw [sub_mul, hh, sub_self])).resolve_left
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))

/-- Different Bohr frequencies are perpendicular in the physical KMS inner product. -/
theorem gibbsKMS_bohrComponent_orthogonal (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    {ω ν : ℝ} (hne : ω ≠ ν) (X Y : Matrix d d ℂ) :
    gibbsKMS H β (bohrComponent H hH ω X) (bohrComponent H hH ν Y) = 0 :=
  gibbsKMS_orthogonal_of_commutator H hH β hne _ _
    (hamiltonian_commutator_bohrComponent ..) (hamiltonian_commutator_bohrComponent ..)

/-- The weighted sum of square norms with unit weights is the original KMS square norm. -/
theorem gibbsKMS_bohrComponent_sum (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    (X Y : Matrix d d ℂ) :
    ∑ ω ∈ bohrFrequencies H hH, gibbsKMS H β (bohrComponent H hH ω X) (bohrComponent H hH ω Y) =
      gibbsKMS H β X Y := by
  classical
  conv_rhs => rw [← sum_bohrComponent H hH X, ← sum_bohrComponent H hH Y]
  simp only [gibbsKMS, Matrix.conjTranspose_sum, Finset.mul_sum, Finset.sum_mul,
    Matrix.trace_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω hω
  symm
  apply Finset.sum_eq_single ω
  · intro ν _ hne
    exact gibbsKMS_bohrComponent_orthogonal H hH β hne.symm X Y
  · exact fun h ↦ (h hω).elim

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.DaviesDivergence -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The adjoint-pairing condition in Lemma 2.6

Left and right multiplication have different KMS adjoints on a frequency component.
Relabeling the second contribution pairs the jump with its adjoint at the opposite
frequency. This is the step that requires symmetry of the jump data.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d : Type*} [Fintype d]

private abbrev Papers_arxiv_2607_21798_DaviesDivergence_Mat (d : Type*) := Matrix d d ℂ

private def sandwichTrace (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := (R * Xᴴ * R * Y).trace

private theorem sandwichTrace_sub_left (R X Y Z : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) :
    sandwichTrace R (X - Y) Z = sandwichTrace R X Z - sandwichTrace R Y Z := by
  simp only [sandwichTrace, Matrix.conjTranspose_sub, mul_sub, sub_mul, Matrix.trace_sub]

private theorem sandwichTrace_left (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (r : ℝ)
    (h : Bᴴ * R = r • (R * Bᴴ)) :
    sandwichTrace R (B * X) Y = (r : ℂ) * sandwichTrace R X (Bᴴ * Y) := by
  unfold sandwichTrace
  rw [Matrix.conjTranspose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc Bᴴ R Y, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.real_smul, mul_assoc]

private theorem sandwichTrace_right (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (t : ℝ)
    (h : R * Bᴴ = t • (Bᴴ * R)) :
    sandwichTrace R (X * B) Y = (t : ℂ) * sandwichTrace R X (Y * Bᴴ) := by
  unfold sandwichTrace
  rw [Matrix.conjTranspose_mul, ← mul_assoc R Bᴴ, h]
  simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_assoc]
  rw [Matrix.trace_mul_comm Bᴴ]
  simp only [mul_assoc]

private noncomputable def rate (β ω : ℝ) : ℝ := min 1 (Real.exp (-β * ω))
private noncomputable def evenRate (β ω : ℝ) : ℝ := Real.exp (-β * |ω| / 2)

private theorem rate_factor {β : ℝ} (hβ : 0 ≤ β) (ω : ℝ) :
    evenRate β ω * Real.exp (-β * ω / 2) = rate β ω := by
  unfold evenRate rate
  rcases le_total 0 ω with hω | hω
  · rw [abs_of_nonneg hω, ← Real.exp_add,
      min_eq_right (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) hω))]
    congr 1
    ring
  · rw [abs_of_nonpos hω, ← Real.exp_add,
      min_eq_left (Real.one_le_exp_iff.mpr
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hβ) hω))]
    convert Real.exp_zero using 2; ring

private theorem rate_factor_reverse {β : ℝ} (hβ : 0 ≤ β) (ω : ℝ) :
    evenRate β ω * Real.exp (β * ω / 2) = rate β (-ω) := by
  simpa [evenRate] using rate_factor hβ (-ω)

private def forwardTerm (B Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := Bᴴ * (B * Y - Y * B)
private def reverseTerm (B Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := (Y * B - B * Y) * Bᴴ

private theorem trace_adjoint_pair (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) {β ω : ℝ} (hβ : 0 ≤ β)
    (hl : Bᴴ * R = Real.exp (-β * ω / 2) • (R * Bᴴ))
    (hr : R * Bᴴ = Real.exp (β * ω / 2) • (Bᴴ * R)) :
    (evenRate β ω : ℂ) * sandwichTrace R (B * X - X * B) (B * Y - Y * B) =
      (rate β ω : ℂ) * sandwichTrace R X (forwardTerm B Y) +
      (rate β (-ω) : ℂ) * sandwichTrace R X (reverseTerm B Y) := by
  rw [sandwichTrace_sub_left, sandwichTrace_left _ _ _ _ _ hl,
    sandwichTrace_right _ _ _ _ _ hr, mul_sub, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, rate_factor hβ, rate_factor_reverse hβ]
  unfold forwardTerm reverseTerm sandwichTrace
  rw [show Y * B - B * Y = -(B * Y - Y * B) by abel, neg_mul, mul_neg, Matrix.trace_neg, mul_neg]
  rfl

private theorem trace_forward_add_reverse (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) :
    sandwichTrace R X (forwardTerm B Y) + sandwichTrace R X (reverseTerm Bᴴ Y) =
      -2 * sandwichTrace R X
        (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
  have h : forwardTerm B Y + reverseTerm Bᴴ Y =
      (-2 : ℂ) • (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
    simp only [forwardTerm, reverseTerm, Matrix.conjTranspose_conjTranspose, mul_sub, sub_mul,
      mul_assoc, smul_sub, smul_smul]
    module
  unfold sandwichTrace
  rw [← Matrix.trace_add, ← mul_add, h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

variable {ι a : Type*} [Fintype ι] [Fintype a]

private theorem sum_reversed_terms (E : ι → ℝ) (B : ℝ → a → Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (β : ℝ) :
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β (-ω) : ℂ) * sandwichTrace R X (reverseTerm (B ω k) Y) =
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β ω : ℂ) * sandwichTrace R X (reverseTerm (B ω k)ᴴ Y) := by
  apply Finset.sum_equiv (Equiv.neg ℝ) (fun ω ↦ (neg_mem_sectorFrequencies E ω).symm)
  intro ω _
  apply Fintype.sum_equiv q
  intro k
  simp only [Equiv.neg_apply, hq, Matrix.conjTranspose_conjTranspose]

private theorem weighted_commutator_sum (E : ι → ℝ) (B : ℝ → a → Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) {β : ℝ} (hβ : 0 ≤ β)
    (hl : ∀ ω k, (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ))
    (hr : ∀ ω k, R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R)) :
    ∑ ω ∈ sectorFrequencies E, ∑ k, (evenRate β ω : ℂ) *
      sandwichTrace R (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) =
      -2 * sandwichTrace R X (∑ ω ∈ sectorFrequencies E, rate β ω •
        ∑ k, ((B ω k)ᴴ * Y * B ω k -
          (1 / 2 : ℂ) • ((B ω k)ᴴ * B ω k * Y + Y * ((B ω k)ᴴ * B ω k)))) := by
  simp_rw [trace_adjoint_pair R _ X Y hβ (hl _ _) (hr _ _)]
  simp only [Finset.sum_add_distrib]
  rw [sum_reversed_terms E B q hq R X Y β, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← mul_add, trace_forward_add_reverse]
  simp only [sandwichTrace, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul]
  apply Finset.sum_congr rfl
  intro ω _
  apply Finset.sum_congr rfl
  intro k _
  ring

variable [DecidableEq d]

/-- Lemma 2.6 with adjoint pairing of the jump labels. The bilinear identity specializes
to the Dirichlet form by taking the same observable twice. -/
theorem gibbsKMS_davies_divergence (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X Y : Matrix d d ℂ) :
    let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
    let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
    let B := fun ω k ↦ sectorComponent E P (J k) ω
    gibbsKMS H β X (-hamiltonianDavies H hH J β Y) =
      (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
        (Real.exp (-β * |ω| / 2) : ℂ) *
          gibbsKMS H β (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) := by
  intro E P B
  let R := thermalWeight H (β / 2)
  have hq (ω : ℝ) (k : a) : B (-ω) (q k) = (B ω k)ᴴ := by
    change sectorComponent E P (J (q k)) (-ω) = _
    rw [hJ]
    exact (sectorComponent_adjoint E P
      (fun μ ↦ PaperLib.Matrix.isHermitian_eigenspaceProj H μ.val) (J k) ω).symm
  have hl (ω : ℝ) (k : a) :
      (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ) := by
    have he := congrArg Matrix.conjTranspose (thermalWeight_mul_component H hH (β / 2) ω (J k))
    rw [show -(β / 2) * ω = -β * ω / 2 by ring] at he
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_trivial,
      (thermalWeight_isHermitian H _).eq] using he
  have hr (ω : ℝ) (k : a) :
      R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R) := by
    rw [hl, smul_smul, ← Real.exp_add]
    rw [show β * ω / 2 + -β * ω / 2 = 0 by ring, Real.exp_zero, one_smul]
  have h := weighted_commutator_sum E B q hq R X Y hβ hl hr
  change (∑ ω ∈ sectorFrequencies E, ∑ k, _ * _) =
    -2 * sandwichTrace R X (hamiltonianDavies H hH J β Y) at h
  unfold gibbsKMS
  change _ / _ = (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
    (evenRate β ω : ℂ) * (sandwichTrace R _ _ / _)
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  rw [h, mul_neg, Matrix.trace_neg]
  unfold sandwichTrace
  ring

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.GibbsGeometry -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The geometry of the physical KMS inner product

The half-density trace formula, faithfulness and invariance under Hamiltonian symmetries
are used throughout the paper. All matrix exponentials here are finite-dimensional.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The real functional calculus gives a positive Gibbs weight at every inverse temperature. -/
theorem thermalWeight_nonneg (H : Matrix d d ℂ) (β : ℝ) : 0 ≤ thermalWeight H β :=
  cfc_nonneg fun _ _ ↦ Real.exp_nonneg _

/-- The Hermitian Gibbs weight has a real trace equal to the partition function. -/
theorem trace_thermalWeight {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (thermalWeight H β).trace = (thermalPartition H β : ℂ) := by
  rw [thermalPartition, thermalWeight, hH.trace_cfc]
  change (∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)) =
    (((∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)).re : ℝ) : ℂ)
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

/-- Normalization of the Gibbs state on a nonempty Hilbert space. -/
theorem trace_thermalDensity [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (thermalDensity H β).trace = 1 := by
  rw [thermalDensity, Matrix.trace_smul, Complex.real_smul, trace_thermalWeight hH,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (thermalPartition_pos hH β).ne', Complex.ofReal_one]

/-- The positive square root of the Gibbs density includes the square root of the partition
function in the denominator. -/
theorem sqrt_thermalDensity [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    CFC.sqrt (thermalDensity H β) =
      (Real.sqrt (thermalPartition H β))⁻¹ • thermalWeight H (β / 2) := by
  apply CFC.sqrt_unique
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, thermalWeight_mul, add_halves,
      ← mul_inv, Real.mul_self_sqrt (thermalPartition_pos hH β).le]
    rfl
  · exact smul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (thermalWeight_nonneg _ _)

/-- The KMS pairing is exactly the original trace formula with two positive square roots. -/
theorem gibbsKMS_eq_trace_sqrt [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X Y : Matrix d d ℂ) :
    gibbsKMS H β X Y =
      (CFC.sqrt (thermalDensity H β) * Xᴴ * CFC.sqrt (thermalDensity H β) * Y).trace := by
  simp only [sqrt_thermalDensity hH, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (thermalPartition_pos hH β).le]
  simp only [gibbsKMS, Complex.ofReal_inv, div_eq_inv_mul]

/-- The KMS matrix weight is invertible for every finite inverse temperature. -/
theorem thermalWeight_mul_neg {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    thermalWeight H β * thermalWeight H (-β) = 1 := by
  rw [thermalWeight_mul, add_neg_cancel, thermalWeight]
  simpa only [neg_zero, zero_mul, Real.exp_zero] using cfc_const_one ℝ H hH.isSelfAdjoint

/-- The square norm for the KMS form is the squared Hilbert–Schmidt norm after
sandwiching by quarter weights, divided by the partition function. -/
theorem gibbsKMS_self_eq_hilbertSchmidt (H : Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    let Q := thermalWeight H (β / 4)
    gibbsKMS H β X X = ((Q * X * Q)ᴴ * (Q * X * Q)).trace / thermalPartition H β := by
  intro Q
  have hQQ : Q * Q = thermalWeight H (β / 2) := by
    rw [thermalWeight_mul, show β / 4 + β / 4 = β / 2 by ring]
  have hQ : Qᴴ = Q := (thermalWeight_isHermitian H _).eq
  rw [gibbsKMS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ, ← hQQ]
  congr 1
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm Q]
  simp only [mul_assoc]

/-- Nonnegativity of the square KMS norm. -/
theorem gibbsKMS_self_nonneg [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : 0 ≤ (gibbsKMS H β X X).re := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, Complex.div_ofReal_re]
  apply div_nonneg _ (thermalPartition_pos hH β).le
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1

/-- Faithfulness of the KMS inner product at finite temperature. -/
theorem gibbsKMS_self_eq_zero_iff [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : gibbsKMS H β X X = 0 ↔ X = 0 := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, div_eq_zero_iff, or_iff_left
    (Complex.ofReal_ne_zero.mpr (thermalPartition_pos hH β).ne'),
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
  constructor
  · intro h
    let Q := thermalWeight H (β / 4)
    let V := thermalWeight H (-(β / 4))
    have h₁ : Q * V = 1 := thermalWeight_mul_neg hH _
    have h₂ : V * Q = 1 := by simpa only [neg_neg] using thermalWeight_mul_neg hH (-(β / 4))
    have hh := congrArg (fun A : Matrix d d ℂ ↦ V * A * V) h
    change V * (Q * X * Q) * V = V * 0 * V at hh
    simpa only [← mul_assoc, h₂, one_mul, mul_zero, zero_mul, mul_assoc X Q V, h₁,
      mul_one] using hh
  · rintro rfl
    simp

/-- Observation A.5. A unitary commuting with the density preserves its KMS pairing. -/
theorem kmsTrace_unitary_of_commute (ρ : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ)
    (h : Commute ρ U.val) (X Y : Matrix d d ℂ) :
    let R := CFC.sqrt ρ
    (R * (U.val * X * U.valᴴ)ᴴ * R * (U.val * Y * U.valᴴ)).trace =
      (R * Xᴴ * R * Y).trace := by
  intro R
  have hR : Commute R U.val := by
    unfold R CFC.sqrt
    exact h.cfcₙ_nnreal _
  have hU : U.valᴴ * U.val = 1 := U.property.1
  have hconj : U.valᴴ * (R * U.val) = R := by rw [hR.eq, ← mul_assoc, hU, one_mul]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
  rw [← mul_assoc R U.val, hR.eq, mul_assoc, Matrix.trace_mul_comm U.val]
  have hh (A : Matrix d d ℂ) : U.valᴴ * (R * (U.val * A)) = R * A := by
    rw [← mul_assoc R U.val, ← mul_assoc, hconj]
  simp only [mul_assoc, hU, mul_one, hh]

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.DaviesEnergy -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Energy estimates for a thermal Davies map

Adjoint pairing proves detailed balance and nonnegativity of the Dirichlet form.
For an observable conserved by the Hamiltonian, dropping the bounded Metropolis factor
and using orthogonality removes the frequency sum.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix ComplexConjugate

variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]

/-- Swapping the two arguments of the Gibbs KMS inner product conjugates its value. -/
theorem gibbsKMS_conj (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) :
    conj (gibbsKMS H β X Y) = gibbsKMS H β Y X := by
  simp only [gibbsKMS, map_div₀, Complex.conj_ofReal]
  congr 1
  change star _ = _
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul, (thermalWeight_isHermitian H _).eq,
    Matrix.conjTranspose_conjTranspose, mul_assoc]
  let R := thermalWeight H (β / 2)
  change (Yᴴ * (R * (X * R))).trace = (R * (Yᴴ * (R * X))).trace
  rw [← mul_assoc R X R, Matrix.trace_mul_cycle']

/-- The real Dirichlet energy is a sum of nonnegative, frequency-resolved KMS norms. -/
theorem daviesEnergy_eq (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ) :
    (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re =
      (1 / 2 : ℝ) * ∑ ω ∈ bohrFrequencies H hH, ∑ k,
        let B := bohrComponent H hH ω (J k)
        Real.exp (-β * |ω| / 2) * (gibbsKMS H β (B * X - X * B) (B * X - X * B)).re := by
  have h := congrArg Complex.re (gibbsKMS_davies_divergence H hH J q hJ hβ X X)
  change _ = ((1 / 2 : ℂ) * ∑ ω ∈ bohrFrequencies H hH, ∑ k, _).re at h
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num] at h
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, bohrComponent] using h

/-- Nonnegativity of the Dirichlet energy for an adjoint-paired family. -/
theorem daviesEnergy_nonneg [Nonempty d] (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ) :
    0 ≤ (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re := by
  rw [daviesEnergy_eq H hH J q hJ hβ]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Real.exp_nonneg _) (gibbsKMS_self_nonneg hH _ _))

/-- Corrected Lemma 2.6 implies KMS detailed balance for the same finite jump family. -/
theorem daviesKMS_symmetric (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X Y : Matrix d d ℂ) :
    gibbsKMS H β X (-hamiltonianDavies H hH J β Y) =
      gibbsKMS H β (-hamiltonianDavies H hH J β X) Y := by
  rw [← gibbsKMS_conj H β Y, gibbsKMS_davies_divergence H hH J q hJ hβ,
    gibbsKMS_davies_divergence H hH J q hJ hβ]
  simp only [map_mul, map_div₀, map_one, map_ofNat, map_sum, Complex.conj_ofReal, gibbsKMS_conj]

/-- If an observable commutes with the Hamiltonian, its commutator commutes with filtering. -/
theorem bohrComponent_commutator (H : Matrix d d ℂ) (hH : H.IsHermitian) {X : Matrix d d ℂ}
    (hX : Commute H X) (J : Matrix d d ℂ) (ω : ℝ) :
    bohrComponent H hH ω J * X - X * bohrComponent H hH ω J =
      bohrComponent H hH ω (J * X - X * J) := by
  have hc := PaperLib.Matrix.commute_eigenspaceProj_of_commute hX
  unfold bohrComponent sectorComponent
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · simp only [mul_sub, sub_mul, mul_assoc]
    rw [(hc (p.2 : ℝ)).eq, ← mul_assoc X, ← (hc (p.1 : ℝ)).eq, mul_assoc]
  · simp

/-- An upper bound for the Dirichlet energy of a conserved observable. This removes the
frequency sum without assuming any absence of resonances. -/
theorem daviesEnergy_le_of_commute [Nonempty d] (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) {X : Matrix d d ℂ} (hX : Commute H X) :
    (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re ≤
      (1 / 2 : ℝ) * ∑ k, (gibbsKMS H β (J k * X - X * J k) (J k * X - X * J k)).re := by
  rw [daviesEnergy_eq H hH J q hJ hβ, Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro k _
  let A := J k * X - X * J k
  have hp := congrArg Complex.re (gibbsKMS_bohrComponent_sum H hH β A A)
  rw [Complex.re_sum] at hp
  refine le_trans (Finset.sum_le_sum fun ω _ ↦ ?_) hp.le
  dsimp only
  rw [bohrComponent_commutator H hH hX]
  apply mul_le_of_le_one_left (gibbsKMS_self_nonneg hH _ _)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (abs_nonneg _)) (by norm_num)

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.DaviesKernel -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Fixed observables and local jumps

Every filtered contribution to zero Dirichlet energy vanishes separately. Summing
the filters then recovers commutation with the original jumps.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d a : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a]

/-- A zero squared KMS norm forces the original matrix to vanish. -/
theorem gibbsKMS_self_re_eq_zero_iff {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : (gibbsKMS H β X X).re = 0 ↔ X = 0 := by
  rw [← gibbsKMS_self_eq_zero_iff hH β X, ← Complex.ofReal_eq_zero,
    Complex.conj_eq_iff_re.mp (gibbsKMS_conj H β X X)]

/-- In an adjoint-paired Davies dynamics, zero energy forces commutation with every
frequency component, including degenerate and zero frequencies. -/
theorem commute_bohrComponent_of_zero_energy (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ)
    (hX : (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re = 0)
    {ω : ℝ} (hω : ω ∈ bohrFrequencies H hH) (k : a) : Commute (bohrComponent H hH ω (J k)) X := by
  let C (ν : ℝ) (u : a) := bohrComponent H hH ν (J u) * X - X * bohrComponent H hH ν (J u)
  let w (ν : ℝ) (u : a) := Real.exp (-β * |ν| / 2) * (gibbsKMS H β (C ν u) (C ν u)).re
  have hw (ν : ℝ) (u : a) : 0 ≤ w ν u :=
    mul_nonneg (Real.exp_nonneg _) (gibbsKMS_self_nonneg hH _ _)
  rw [daviesEnergy_eq H hH J q hJ hβ] at hX
  change 1 / 2 * ∑ ν ∈ bohrFrequencies H hH, ∑ u, w ν u = 0 at hX
  have hsum := (mul_eq_zero.mp hX).resolve_left (by norm_num)
  have hν := (Finset.sum_eq_zero_iff_of_nonneg
    (fun ν _ ↦ Finset.sum_nonneg (fun u _ ↦ hw ν u))).mp hsum ω hω
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ hw ω u)).mp hν k (Finset.mem_univ _)
  have hC := (mul_eq_zero.mp hk).resolve_left (Real.exp_pos _).ne'
  exact sub_eq_zero.mp ((gibbsKMS_self_re_eq_zero_iff hH β (C ω k)).mp hC)

/-- Every observable fixed by an adjoint-paired thermal generator commutes with the
unfiltered jump operators. -/
theorem commute_jump_of_davies_eq_zero (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ)
    (hX : hamiltonianDavies H hH J β X = 0) (k : a) : Commute (J k) X := by
  have hz : (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re = 0 := by
    simp [hX, gibbsKMS]
  rw [← sum_bohrComponent H hH (J k)]
  exact Commute.sum_left _ _ _ (fun ω hω ↦ commute_bohrComponent_of_zero_energy
    H hH J q hJ hβ X hz hω k)

end Papers.arxiv_2607_21798
end
end


namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
theorem missionDavies_eq {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (J : k → Matrix d d ℂ) (β : ℝ) :
    daviesGen hH (metropolis β) J = daviesLinearMap H hH J β := by
  apply LinearMap.ext
  intro X
  rw [HeisenbergPort.daviesGen_action, HeisenbergPort.bohrFrequencies_subtype, daviesLinearMap_apply]
  have levels : energyLevels H hH = specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [specFinset]
  unfold hamiltonianDavies
  rw [levels]
  simp only [sectorDavies, sectorFrequencies, sectorComponent,
    PaperLib.Matrix.eigenspaceProj_def, HeisenbergPort.bohrComponent_subtype]

end DaviesMissionPort

namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
theorem eigenspaceProj_mul_eigenspaceProj_of_ne (A : Matrix d d 𝕜) {μ ν : ℝ} (h : μ ≠ ν) :
    eigenspaceProj A μ * eigenspaceProj A ν = 0 := by
  rw [eigenspaceProj_def, eigenspaceProj_def,
    ← _root_.cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),
    ← cfc_zero ℝ A]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx, h]

end PaperLib.Matrix

namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
/-- Zero is a Bohr frequency of any Hermitian Hamiltonian on a nonempty state space. -/
theorem zero_mem_bohr {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : Matrix d d ℂ) (hH : H.IsHermitian) : 0 ∈ bohrFrequencies H hH := by
  let j := Classical.arbitrary d
  let μ : energyLevels H hH := ⟨hH.eigenvalues j, by
    change hH.eigenvalues j ∈ (energyLevels H hH : Set ℝ)
    rw [energyLevels_eq_spectrum]
    exact hH.eigenvalues_mem_spectrum_real j⟩
  exact Finset.mem_image.mpr ⟨(μ, μ), Finset.mem_univ _, sub_self _⟩

/-- A jump commuting with the Hamiltonian has only its zero-frequency component. -/
theorem commuting_bohr_eq {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : Matrix d d ℂ) (hH : H.IsHermitian) (A : Matrix d d ℂ) (h : Commute H A) (ω : ℝ) :
    bohrComponent H hH ω A = if ω = 0 then A else 0 := by
  classical
  have hn {ν : ℝ} (hν : ν ≠ 0) : bohrComponent H hH ν A = 0 := by
    unfold bohrComponent sectorComponent
    apply Finset.sum_eq_zero
    intro p _
    split_ifs with hp
    · change (p.1 : ℝ) - p.2 = ν at hp
      have hne : (p.1 : ℝ) ≠ p.2 := by intro he; rw [he, sub_self] at hp; exact hν hp.symm
      rw [(PaperLib.Matrix.commute_eigenspaceProj_of_commute h _).eq, mul_assoc,
        PaperLib.Matrix.eigenspaceProj_mul_eigenspaceProj_of_ne H hne, mul_zero]
    · rfl
  split_ifs with hw
  · subst ω
    calc
      _ = ∑ ν ∈ bohrFrequencies H hH, bohrComponent H hH ν A := by
        symm
        exact Finset.sum_eq_single 0 (fun i _ hi ↦ hn hi) (fun h ↦ (h (zero_mem_bohr H hH)).elim)
      _ = A := sum_bohrComponent H hH A
  · exact hn hw


end DaviesMissionPort
/- Excerpted from PaperLib.LinearAlgebra.Matrix.GellMann at
94fff692b0dbcb180cc59e69209efff65358e7d3, Apache-2.0. The general
generator, trace expansion and completeness results are included below. -/


open scoped ComplexConjugate Matrix

namespace Matrix

/-! ### 1. $\mathfrak{su}(N)$ Generator Families -/

section SUNGeneratorFamily

/-- A family `T : ι → Matrix m m ℂ` is an **`𝔰𝔲(N)` generator family** if
`Fintype.card ι + 1 = Fintype.card m ^ 2`, each `T a` is Hermitian and traceless,
`(T a * T a).trace = 2` for all `a`, and `(T a * T b).trace = 0` whenever `a ≠ b`. -/
def IsSUNGeneratorFamily {m ι : Type*} [Fintype m] [Fintype ι] (T : ι → Matrix m m ℂ) : Prop :=
  Fintype.card ι + 1 = Fintype.card m ^ 2 ∧
    (∀ a, (T a).IsHermitian) ∧
    (∀ a, (T a).trace = 0) ∧
    (∀ a, (T a * T a).trace = 2) ∧
    (∀ a b, a ≠ b → (T a * T b).trace = 0)

/-- Definitional equality for `Matrix.IsSUNGeneratorFamily`. -/
theorem isSUNGeneratorFamily_def {m ι : Type*} [Fintype m] [Fintype ι]
    (T : ι → Matrix m m ℂ) :
    IsSUNGeneratorFamily T =
      (Fintype.card ι + 1 = Fintype.card m ^ 2 ∧
        (∀ a, (T a).IsHermitian) ∧
        (∀ a, (T a).trace = 0) ∧
        (∀ a, (T a * T a).trace = 2) ∧
        (∀ a b, a ≠ b → (T a * T b).trace = 0)) := by
  rfl

/-- Characterization of `Matrix.IsSUNGeneratorFamily`. -/
theorem isSUNGeneratorFamily_iff {m ι : Type*} [Fintype m] [Fintype ι]
    (T : ι → Matrix m m ℂ) :
    IsSUNGeneratorFamily T ↔
      Fintype.card ι + 1 = Fintype.card m ^ 2 ∧
        (∀ a, (T a).IsHermitian) ∧
        (∀ a, (T a).trace = 0) ∧
        (∀ a, (T a * T a).trace = 2) ∧
        (∀ a b, a ≠ b → (T a * T b).trace = 0) := by
  rfl

namespace IsSUNGeneratorFamily

variable {m ι : Type*} [Fintype m] [Fintype ι] {T : ι → Matrix m m ℂ}

/-- Cardinality relation `|ι| + 1 = |m| ^ 2` for an `𝔰𝔲(N)` generator family. -/
theorem card_add_one (hT : IsSUNGeneratorFamily T) :
    Fintype.card ι + 1 = Fintype.card m ^ 2 := by
  exact hT.1

/-- Each generator `T a` in an `𝔰𝔲(N)` generator family is Hermitian. -/
theorem isHermitian (hT : IsSUNGeneratorFamily T) (a : ι) : (T a).IsHermitian := by
  exact hT.2.1 a

/-- Each generator `T a` in an `𝔰𝔲(N)` generator family is traceless. -/
@[simp]
theorem trace_eq_zero (hT : IsSUNGeneratorFamily T) (a : ι) : (T a).trace = 0 := by
  exact hT.2.2.1 a

/-- Self-product trace normalization `(T a * T a).trace = 2`. -/
@[simp]
theorem trace_mul_self (hT : IsSUNGeneratorFamily T) (a : ι) : (T a * T a).trace = 2 := by
  exact hT.2.2.2.1 a

/-- Orthogonality `(T a * T b).trace = 0` for distinct indices `a ≠ b`. -/
theorem trace_mul_of_ne (hT : IsSUNGeneratorFamily T) {a b : ι} (hab : a ≠ b) :
    (T a * T b).trace = 0 := by
  exact hT.2.2.2.2 a b hab

/-- Unified orthogonality formula `(T a * T b).trace = if a = b then 2 else 0`. -/
theorem trace_mul_eq_ite [DecidableEq ι] (hT : IsSUNGeneratorFamily T) (a b : ι) :
    (T a * T b).trace = if a = b then 2 else 0 := by
  split_ifs with h
  · subst h
    exact hT.trace_mul_self a
  · exact hT.trace_mul_of_ne h

end IsSUNGeneratorFamily

end SUNGeneratorFamily

/-! ### 3. Bloch / Frobenius Expansion and Structure Constants -/

section BlochExpansion

/-- When two square matrices `X` and `B` over `ℂ` are Hermitian, the trace `(X * B).trace` is
real (`(X * B).trace.im = 0`). -/
theorem IsHermitian.im_trace_mul_eq_zero {m : Type*} [Fintype m]
    {X B : Matrix m m ℂ} (hX : X.IsHermitian) (hB : B.IsHermitian) :
    (X * B).trace.im = 0 := by
  have hconj : star (X * B).trace = (X * B).trace := by
    calc star (X * B).trace = ((X * B)ᴴ).trace := (Matrix.trace_conjTranspose _).symm
      _ = (Bᴴ * Xᴴ).trace := by rw [conjTranspose_mul]
      _ = (B * X).trace := by rw [hB.eq, hX.eq]
      _ = (X * B).trace := Matrix.trace_mul_comm B X
  have him : -(X * B).trace.im = (X * B).trace.im := by
    simpa [Complex.star_def, Complex.conj_im] using congrArg Complex.im hconj
  linarith

/-- When two square matrices `X` and `B` over `ℂ` are Hermitian, `(X * B).trace` equals the
coercion of its real part. -/
theorem IsHermitian.coe_re_trace_mul {m : Type*} [Fintype m]
    {X B : Matrix m m ℂ} (hX : X.IsHermitian) (hB : B.IsHermitian) :
    (((X * B).trace.re : ℝ) : ℂ) = (X * B).trace := by
  apply Complex.ext
  · rfl
  · simp [hX.im_trace_mul_eq_zero hB]

namespace IsSUNGeneratorFamily

private lemma card_pos_of_isSUN {m ι : Type*} [Fintype m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) : 0 < Fintype.card m := by
  have hsq : 0 < Fintype.card m ^ 2 := by
    rw [← hT.card_add_one]
    exact Nat.succ_pos _
  exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hsq

private lemma card_cast_ne_zero {m ι : Type*} [Fintype m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) : (Fintype.card m : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_pos_of_isSUN hT))

variable {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
  {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T)

include hT in
/-- The family `Option.elim' (1 : Matrix m m ℂ) T : Option ι → Matrix m m ℂ` is linearly
independent over `ℂ`. -/
theorem linearIndependent_option :
    LinearIndependent ℂ (Option.elim' (1 : Matrix m m ℂ) T) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum x hx
  rcases x with _ | b
  · have htr := congrArg Matrix.trace hsum
    rw [Matrix.trace_sum, Matrix.trace_zero] at htr
    have hcollapse : ∑ y ∈ s, (g y • Option.elim' (1 : Matrix m m ℂ) T y).trace =
        g none * (Fintype.card m : ℂ) := by
      rw [Finset.sum_eq_single none]
      · simp
      · rintro (_ | a) _ hne
        · exact absurd rfl hne
        · simp [hT.trace_eq_zero a]
      · intro hnmem
        exact absurd hx hnmem
    rw [hcollapse] at htr
    exact (mul_eq_zero.mp htr).resolve_right (card_cast_ne_zero hT)
  · have hmul := congrArg (fun M ↦ (M * T b).trace) hsum
    rw [Matrix.sum_mul, Matrix.trace_sum, Matrix.zero_mul, Matrix.trace_zero] at hmul
    have hcollapse : ∑ y ∈ s, ((g y • Option.elim' (1 : Matrix m m ℂ) T y) * T b).trace =
        g (some b) * 2 := by
      rw [Finset.sum_eq_single (some b)]
      · simp [hT.trace_mul_self b]
      · rintro (_ | a) _ hne
        · simp [hT.trace_eq_zero b]
        · have hab : a ≠ b := fun h ↦ hne (congrArg some h)
          simp [hT.trace_mul_of_ne hab]
      · intro hnmem
        exact absurd hx hnmem
    rw [hcollapse] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (by norm_num)

/-- The canonical basis of `Matrix m m ℂ` indexed by `Option ι`, sending `none ↦ 1` and
`some a ↦ T a`. -/
noncomputable def basis : Module.Basis (Option ι) ℂ (Matrix m m ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank hT.linearIndependent_option <| by
    rw [Fintype.card_option, hT.card_add_one, Module.finrank_matrix, Module.finrank_self,
      mul_one, sq]

/-- Underlying function of `IsSUNGeneratorFamily.basis`. -/
theorem coe_basis : ⇑hT.basis = Option.elim' (1 : Matrix m m ℂ) T := by
  exact coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- Evaluation of `IsSUNGeneratorFamily.basis` at `none` is the identity matrix. -/
@[simp]
theorem basis_none : hT.basis none = 1 := by
  rw [coe_basis]
  rfl

/-- Evaluation of `IsSUNGeneratorFamily.basis` at `some a` is `T a`. -/
@[simp]
theorem basis_some (a : ι) : hT.basis (some a) = T a := by
  rw [coe_basis]
  rfl

end IsSUNGeneratorFamily

/-- **Bloch / Frobenius expansion**: any square matrix `X : Matrix m m ℂ` expands uniquely in
the `Option ι` basis attached to an `𝔰𝔲(N)` generator family `T` as
`X = (|m|⁻¹ * X.trace) • 1 + 2⁻¹ • ∑ a, (X * T a).trace • T a`. -/
theorem bloch_expansion {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) (X : Matrix m m ℂ) :
    X = ((Fintype.card m : ℂ)⁻¹ * X.trace) • (1 : Matrix m m ℂ) +
      (2⁻¹ : ℂ) • ∑ a, (X * T a).trace • T a := by
  classical
  let b := hT.basis
  have hsum : X = b.repr X none • (1 : Matrix m m ℂ) + ∑ a : ι, b.repr X (some a) • T a := by
    have hr := (b.sum_repr X).symm
    rw [Fintype.sum_option] at hr
    simpa [b] using hr
  have hnone : b.repr X none = (Fintype.card m : ℂ)⁻¹ * X.trace := by
    have htr := congrArg Matrix.trace hsum
    have hsum0 : (∑ a : ι, b.repr X (some a) • T a).trace = 0 := by
      simp [hT.trace_eq_zero]
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hsum0, add_zero, smul_eq_mul] at htr
    have hm : (Fintype.card m : ℂ) ≠ 0 := IsSUNGeneratorFamily.card_cast_ne_zero hT
    rw [htr, mul_comm (b.repr X none), inv_mul_cancel_left₀ hm]
  have hsome : ∀ a : ι, b.repr X (some a) = (2⁻¹ : ℂ) * (X * T a).trace := by
    intro a
    have hmul := congrArg (fun M ↦ (M * T a).trace) hsum
    have h1 : ((b.repr X none • (1 : Matrix m m ℂ)) * T a).trace = 0 := by
      simp [hT.trace_eq_zero a]
    have h2 : ((∑ c : ι, b.repr X (some c) • T c) * T a).trace = b.repr X (some a) * 2 := by
      rw [Matrix.sum_mul, Matrix.trace_sum, Finset.sum_eq_single a]
      · simp [hT.trace_mul_self a]
      · intro c _ hca
        simp [hT.trace_mul_of_ne hca]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    rw [Matrix.add_mul, Matrix.trace_add, h1, h2, zero_add] at hmul
    rw [hmul, mul_comm (b.repr X (some a)), inv_mul_cancel_left₀ (by norm_num : (2 : ℂ) ≠ 0)]
  calc X = b.repr X none • (1 : Matrix m m ℂ) + ∑ a : ι, b.repr X (some a) • T a := hsum
    _ = ((Fintype.card m : ℂ)⁻¹ * X.trace) • (1 : Matrix m m ℂ) +
          ∑ a : ι, ((2⁻¹ : ℂ) * (X * T a).trace) • T a := by
        simp_rw [hnone, hsome]
    _ = ((Fintype.card m : ℂ)⁻¹ * X.trace) • (1 : Matrix m m ℂ) +
          (2⁻¹ : ℂ) • ∑ a, (X * T a).trace • T a := by
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [smul_smul]

/-- **Bloch trace product formula**:
`(Y * Z).trace = |m|⁻¹ * Y.trace * Z.trace + 2⁻¹ * ∑ a, (Y * T a).trace * (T a * Z).trace`. -/
theorem trace_mul_eq_bloch {m ι : Type*} [Fintype m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) (Y Z : Matrix m m ℂ) :
    (Y * Z).trace =
      (Fintype.card m : ℂ)⁻¹ * Y.trace * Z.trace +
        (2⁻¹ : ℂ) * ∑ a, (Y * T a).trace * (T a * Z).trace := by
  classical
  have hY := bloch_expansion hT Y
  conv_lhs => rw [hY]
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc]

end BlochExpansion

section Completeness

private lemma trace_single_apply {m : Type*} [Fintype m] [DecidableEq m]
    (i j : m) (c : ℂ) :
    (Matrix.single i j c).trace = if i = j then c else 0 := by
  by_cases h : i = j
  · subst h
    simp [Matrix.trace]
  · simp [Matrix.trace, h]

private lemma trace_single_mul_single {m : Type*} [Fintype m] [DecidableEq m]
    (i j k l : m) (a b : ℂ) :
    (Matrix.single i j a * Matrix.single k l b).trace = if j = k ∧ i = l then a * b else 0 := by
  by_cases hjk : j = k
  · subst hjk
    rw [Matrix.single_mul_single_same, trace_single_apply]
    by_cases hil : i = l <;> simp [hil]
  · rw [Matrix.single_mul_single_of_ne a i j k hjk b, Matrix.trace_zero]
    simp [hjk]



private lemma trace_single_mul_left {m : Type*} [Fintype m] [DecidableEq m]
    (j l : m) (M : Matrix m m ℂ) :
    (Matrix.single j l (1 : ℂ) * M).trace = M l j := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_eq_single j]
  · rw [Matrix.single_mul_apply_same, one_mul]
  · intro r _ hrj
    exact Matrix.single_mul_apply_of_ne (1 : ℂ) j l r r hrj M
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma trace_mul_single_right {m : Type*} [Fintype m] [DecidableEq m]
    (k i : m) (M : Matrix m m ℂ) :
    (M * Matrix.single k i (1 : ℂ)).trace = M i k := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro r _ hri
    exact Matrix.mul_single_apply_of_ne (1 : ℂ) k i r r hri M
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma sum_entry_mul_entry_eq {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) (i j k l : m) :
    ∑ a : ι, T a i k * T a l j =
      2 * ((if l = k ∧ j = i then 1 else 0) -
        (Fintype.card m : ℂ)⁻¹ *
          ((if j = l then 1 else 0) * (if k = i then 1 else 0))) := by
  let Y : Matrix m m ℂ := Matrix.single j l 1
  let Z : Matrix m m ℂ := Matrix.single k i 1
  have hbl := trace_mul_eq_bloch hT Y Z
  have hYZ : (Y * Z).trace = if l = k ∧ j = i then (1 : ℂ) else 0 := by
    simpa [Y, Z] using trace_single_mul_single j l k i (1 : ℂ) (1 : ℂ)
  have hY_tr : Y.trace = if j = l then 1 else 0 := by
    simpa [Y] using trace_single_apply j l (1 : ℂ)
  have hZ_tr : Z.trace = if k = i then 1 else 0 := by
    simpa [Z] using trace_single_apply k i (1 : ℂ)
  have hsum : ∑ a : ι, (Y * T a).trace * (T a * Z).trace = ∑ a : ι, T a i k * T a l j := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [trace_single_mul_left j l (T a), trace_mul_single_right k i (T a), mul_comm]
  rw [hYZ, hY_tr, hZ_tr, hsum] at hbl
  have hsub := eq_sub_of_add_eq' hbl.symm
  have h2 : (2 : ℂ) * (2⁻¹ : ℂ) = 1 := by norm_num
  calc ∑ a : ι, T a i k * T a l j
      = 2 * ((2⁻¹ : ℂ) * ∑ a : ι, T a i k * T a l j) := by
        rw [← mul_assoc, h2, one_mul]
    _ = 2 * ((if l = k ∧ j = i then (1 : ℂ) else 0) -
          (Fintype.card m : ℂ)⁻¹ *
            ((if j = l then 1 else 0) * (if k = i then 1 else 0))) := by
        rw [hsub, mul_assoc ((Fintype.card m : ℂ)⁻¹)]

/-- **$\mathfrak{su}(N)$ completeness identity**: for any `X : Matrix m m ℂ`,
`∑ a, T a * X * T a = 2 • (X.trace • 1 - |m|⁻¹ • X)`. -/
theorem sum_mul_mul_eq_of_isSUNGeneratorFamily {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) (X : Matrix m m ℂ) :
    ∑ a, T a * X * T a =
      (2 : ℂ) • (X.trace • (1 : Matrix m m ℂ) - (Fintype.card m : ℂ)⁻¹ • X) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, smul_eq_mul]
  have hlhs : (∑ a : ι, ∑ l : m, (∑ k : m, T a i k * X k l) * T a l j) =
      ∑ k : m, ∑ l : m, X k l * (∑ a : ι, T a i k * T a l j) := by
    simp_rw [Finset.sum_mul]
    have hswap : ∀ a : ι, (∑ l : m, ∑ k : m, T a i k * X k l * T a l j) =
        ∑ k : m, ∑ l : m, T a i k * X k l * T a l j := fun a ↦ Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hlhs]
  have hstep : ∀ k l : m, X k l * (∑ a : ι, T a i k * T a l j) =
      2 * (X k l * (if l = k ∧ j = i then (1 : ℂ) else 0)) -
        2 * (Fintype.card m : ℂ)⁻¹ *
          (X k l * ((if j = l then (1 : ℂ) else 0) * (if k = i then (1 : ℂ) else 0))) := by
    intro k l
    rw [sum_entry_mul_entry_eq hT i j k l]
    ring
  simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hterm1 : (∑ k : m, ∑ l : m, X k l * (if l = k ∧ j = i then (1 : ℂ) else 0)) =
      X.trace * (if i = j then 1 else 0) := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, and_true, mul_ite, mul_one, mul_zero, mul_one]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk
        simp [hlk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    · have hji : j ≠ i := fun h ↦ hij h.symm
      simp [hij, hji]
  have hterm2 : (∑ k : m, ∑ l : m,
      X k l * ((if j = l then (1 : ℂ) else 0) * (if k = i then (1 : ℂ) else 0))) = X i j := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        simp [Ne.symm hlj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · intro k _ hki
      simp [hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hterm1, hterm2]
  ring

/-- **Quadratic Casimir identity**: summing the squares of the generators of an `𝔰𝔲(N)`
generator family gives `∑ a, T a ^ 2 = (2 * (|m| - |m|⁻¹)) • 1`. -/
theorem sum_sq_eq_of_isSUNGeneratorFamily {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) :
    ∑ a, T a ^ 2 =
      (2 * ((Fintype.card m : ℂ) - (Fintype.card m : ℂ)⁻¹)) • (1 : Matrix m m ℂ) := by
  have h := sum_mul_mul_eq_of_isSUNGeneratorFamily hT (1 : Matrix m m ℂ)
  simp only [Matrix.mul_one, ← sq, Matrix.trace_one] at h
  rw [h]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

end Completeness
end Matrix


open MFInterchange Matrix
namespace InterchangePort

theorem generator_family {d : ℕ} (hd : 0 < d) (G : GellMann d) :
    Matrix.IsSUNGeneratorFamily G.gm := by
  refine ⟨?_, G.herm, G.traceless, fun a => ?_, fun a b h => ?_⟩
  · simp only [Fintype.card_fin]
    have := pow_pos hd 2
    omega
  · simpa using G.orth a a
  · simpa [h] using G.orth a b

/-- PaperLib gives the complete local twirl for the mission's full family of
traceless jumps. Adding the identity component cancels its last term. -/
theorem gm_twirl {d : ℕ} (hd : 0 < d) (G : GellMann d)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    ∑ a, G.gm a * X * G.gm a =
      (2 : ℂ) • (X.trace • (1 : Matrix (Fin d) (Fin d) ℂ) - (d : ℂ)⁻¹ • X) := by
  simpa using Matrix.sum_mul_mul_eq_of_isSUNGeneratorFamily (generator_family hd G) X

end InterchangePort


open MFInterchange Matrix Finset
namespace InterchangePort

/-- Keep all coordinates except one fixed in both matrix indices. -/
def siteBlock {d m : ℕ} (i : Fin (m+1)) (X : Op d (m+1))
    (x y : Fin m → Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b => X (i.insertNth a x) (i.insertNth b y)

private theorem siteOp_insert {d m : ℕ} (i : Fin (m+1)) (A : Matrix (Fin d) (Fin d) ℂ)
    (x y : Fin m → Fin d) (a b : Fin d) :
    siteOp i A (i.insertNth a x) (i.insertNth b y) = if x = y then A a b else 0 := by
  classical
  have h : (∀ j, j ≠ i → i.insertNth (α := fun _ => Fin d) a x j = i.insertNth (α := fun _ => Fin d) b y j) ↔ x = y := by
    constructor
    · intro he
      funext k
      simpa using he (i.succAbove k) (Fin.succAbove_ne _ _)
    · rintro rfl j hj
      obtain ⟨k,rfl⟩ := (Fin.exists_succAbove_eq_iff.mpr hj)
      simp
  simp [siteOp,h]

theorem siteBlock_mul_left {d m : ℕ} (i : Fin (m+1)) (X : Op d (m+1))
    (A : Matrix (Fin d) (Fin d) ℂ) (x y : Fin m → Fin d) :
    siteBlock i (siteOp i A * X) x y = A * siteBlock i X x y := by
  classical
  ext a b
  change (∑ z, siteOp i A (i.insertNth a x) z * X z (i.insertNth b y)) = _
  rw [← (i.insertNthEquiv (fun _ => Fin d)).sum_comp, Fintype.sum_prod_type]
  simp [Fin.insertNthEquiv, siteOp_insert, ite_mul, Finset.sum_ite_eq, siteBlock, Matrix.mul_apply]

theorem siteBlock_mul_right {d m : ℕ} (i : Fin (m+1)) (X : Op d (m+1))
    (A : Matrix (Fin d) (Fin d) ℂ) (x y : Fin m → Fin d) :
    siteBlock i (X * siteOp i A) x y = siteBlock i X x y * A := by
  classical
  ext a b
  change (∑ z, X (i.insertNth a x) z * siteOp i A z (i.insertNth b y)) = _
  rw [← (i.insertNthEquiv (fun _ => Fin d)).sum_comp, Fintype.sum_prod_type]
  simp [Fin.insertNthEquiv, siteOp_insert, mul_ite, Finset.sum_ite_eq', siteBlock, Matrix.mul_apply]


theorem siteOp_herm {d n : ℕ} (i : Fin n) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) : (siteOp i A).IsHermitian := by
  ext x y
  have hcond : (∀ j, j ≠ i → y j = x j) ↔ (∀ j, j ≠ i → x j = y j) :=
    Iff.intro (fun h j hj => (h j hj).symm) (fun h j hj => (h j hj).symm)
  simpa [siteOp, Matrix.conjTranspose_apply,hcond,apply_ite] using
    congrArg (fun z : ℂ => if (∀ j, j ≠ i → x j = y j) then z else 0) (hA.apply (x i) (y i))

end InterchangePort


open MFInterchange Finset Matrix

namespace InterchangePort
open Matrix Finset MFInterchange
private theorem tensorPow_scale {d n : ℕ} (z : ℂ) (U : Matrix (Fin d) (Fin d) ℂ) :
    tensorPow n (z • U) = z ^ n • tensorPow n U := by
  ext x y
  simp [tensorPow,Finset.prod_mul_distrib]

theorem comm_tensor_unitary {d n : ℕ} (hd : 0 < d) {X : Op d n}
    (h : ∀ V : Matrix.specialUnitaryGroup (Fin d) ℂ, Commute X (Q n V))
    (U : Matrix.unitaryGroup (Fin d) ℂ) : Commute X (tensorPow n U.val) := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (U.val.det) hd
  have hn : ‖z‖ ^ d = 1 := by
    rw [← norm_pow, hz]
    exact CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.property)
  have hn1 : ‖z‖ = 1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one hd.ne').mp (by simpa using hn)
  have hz0 : z ≠ 0 := fun he => by simp [he] at hn1
  have hu : z⁻¹ • U.val ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change (z⁻¹ • U.val) * (z⁻¹ • U.val)ᴴ = 1
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      (show U.val * U.valᴴ = 1 from U.property.2)]
    have he : star (z⁻¹) * z⁻¹ = 1 := by
      change (starRingEnd ℂ) (z⁻¹) * z⁻¹ = 1
      rw [Complex.conj_mul',norm_inv,hn1]
      norm_num
    rw [he,one_smul]
  have hdet : (z⁻¹ • U.val).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, ← hz, inv_mul_cancel₀ (pow_ne_zero _ hz0)]
  let V : Matrix.specialUnitaryGroup (Fin d) ℂ := ⟨_,⟨hu,hdet⟩⟩
  have hh := (h V).smul_right (z^n)
  change Commute X (z ^ n • tensorPow n (z⁻¹ • U.val)) at hh
  rwa [← tensorPow_scale, smul_smul,mul_inv_cancel₀ hz0,one_smul] at hh


theorem siteOp_one {d n : ℕ} (i : Fin n) : siteOp (d := d) i 1 = 1 := by
  ext x y
  simp only [siteOp, Matrix.of_apply, Matrix.one_apply]
  by_cases he : x = y
  · subst y
    simp
  · by_cases hn : ∀ j ≠ i, x j = y j
    · have hi : x i ≠ y i := by
        intro hi
        apply he
        funext j
        by_cases hj : j = i
        · simpa [hj] using hi
        · exact hn j hj
      simp [hi, he]
    · simp [hn, he]

theorem siteOp_smul {d n : ℕ} (i : Fin n) (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    siteOp i (c • A) = c • siteOp i A := by
  ext x y
  simp only [siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero]


end InterchangePort
open MFInterchange Matrix Finset Papers.arxiv_2607_21798
open scoped Matrix
namespace InterchangePort.Casimir

private theorem perm_site {d n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n)
    (S : Matrix (Fin d) (Fin d) ℂ) :
    P d π * siteOp i S = siteOp (π i) S * P d π := by
  classical
  ext x y
  have key (w : Fin n → Fin d) : x = w ∘ π.symm ↔ w = x ∘ π := by
    constructor
    · rintro rfl; ext; simp
    · rintro rfl; ext; simp
  simp only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply,
    key, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [siteOp, Matrix.of_apply, Function.comp_apply, π.symm_apply_apply]
  have h : (∀ k ≠ i, x (π k) = y k) ↔ ∀ k ≠ π i, x k = y (π.symm k) := by
    constructor
    · intro hx k hk
      have hi : π.symm k ≠ i := fun he => hk (by rw [← he, π.apply_symm_apply])
      simpa using hx (π.symm k) hi
    · intro hx k hk
      simpa using hx (π k) (π.injective.ne hk)
  by_cases hl : ∀ k ≠ i, x (π k) = y k
  · rw [if_pos hl, if_pos (h.mp hl)]
  · rw [if_neg hl, if_neg (mt h.mpr hl)]


/-- The differential of the tensor-power action on any local matrix. -/
noncomputable def collective {d : ℕ} (n : ℕ) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Op d n where
  toFun A := ∑ i : Fin n, siteOp i A
  map_add' A B := by
    rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _
    ext x y; simp only [siteOp,Matrix.of_apply,Matrix.add_apply];split_ifs <;> simp
  map_smul' c A := by simp only [RingHom.id_apply,Finset.smul_sum,InterchangePort.siteOp_smul]

theorem commute_Ham_collective {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Commute (Ham d n) (collective n A) := by
  have perm (π : Equiv.Perm (Fin n)) : Commute (P d π) (collective n A) := by
    change P d π * (∑ i : Fin n, siteOp i A) = (∑ i : Fin n, siteOp i A) * P d π
    rw [Finset.mul_sum,Finset.sum_mul];simp_rw [perm_site]
    exact Equiv.sum_comp π (fun i => siteOp i A * P d π)
  apply Commute.smul_left
  apply Commute.sum_left;intro i _;apply Commute.sum_left;intro j _
  split_ifs
  · exact perm _
  · exact Commute.zero_left _

private noncomputable def jumps {d : ℕ} (G : GellMann d) (n : ℕ) (a : Fin (d^2-1)) : Op d n :=
  ((Real.sqrt (2*d) : ℂ)⁻¹) • Ltot G n a

private theorem herm_jumps {d n : ℕ} (G : GellMann d) (a : Fin (d^2-1)) : (jumps G n a).IsHermitian := by
  apply Matrix.IsHermitian.smul
  · exact isSelfAdjoint_sum _ fun i _ => InterchangePort.siteOp_herm i (G.herm a)
  · simp [IsSelfAdjoint]

/-- Collective summation commutes with the Hamiltonian, so the full Davies generator
reduces to zero-frequency dissipators for every Gell–Mann jump. -/
theorem collective_dissipators {d n : ℕ} [Nonempty (Fin d)] (G : GellMann d) (β : ℝ) (X : Op d n) :
    LSU G β n X = ∑ a, let B := jumps G n a
      B * X * B - (1/2 : ℂ) • (B*B*X + X*(B*B)) := by
  let H := Ham d n
  let hH := Ham_isHermitian d n
  have hcomm (a) : Commute H (jumps G n a) := (commute_Ham_collective (n := n) (G.gm a)).smul_right _
  have hm (ω : ℝ) (a) : bohrComponent H hH ω (jumps G n a) = if ω = 0 then jumps G n a else 0 :=
    DaviesMissionPort.commuting_bohr_eq _ _ _ (hcomm a) _
  change DaviesMFHeis.daviesGen hH (DaviesMFHeis.metropolis β) (jumps G n) X = _
  rw [DaviesMissionPort.missionDavies_eq,daviesLinearMap_apply]
  change (∑ ω ∈ bohrFrequencies H hH, ((min 1 (Real.exp (-β*ω))) : ℝ) • ∑ a,
    let B := bohrComponent H hH ω (jumps G n a); Bᴴ * X * B - (1/2 : ℂ) • (Bᴴ*B*X+X*(Bᴴ*B))) = _
  rw [Finset.sum_eq_single 0]
  · simp only [hm,ite_true,mul_zero,Real.exp_zero,min_self,one_smul,(herm_jumps G _).eq]
  · intro ω _ hω; simp [hm,hω]
  · exact fun h => (h (DaviesMissionPort.zero_mem_bohr H hH)).elim

private theorem all_of_gm {d n : ℕ} (hd : 0 < d) (G : GellMann d) (X : Op d n)
    (hG : ∀ a, Commute (collective n (G.gm a)) X) (A : Matrix (Fin d) (Fin d) ℂ) :
    Commute (collective n A) X := by
  let B := (InterchangePort.generator_family hd G).basis
  rw [←B.sum_repr A,map_sum]
  apply Commute.sum_left;intro a _
  rw [map_smul];apply Commute.smul_left
  cases a with
  | none => simp only [B,Matrix.IsSUNGeneratorFamily.basis_none]
            change Commute (∑ i : Fin n, siteOp i (1 : Matrix (Fin d) (Fin d) ℂ)) X
            simp only [InterchangePort.siteOp_one]; exact Commute.sum_left _ _ _ (fun _ _ => Commute.one_left _)
  | some a => simpa [B] using hG a

/-- A fixed observable commutes with the differential of every local matrix, and conversely. -/
theorem collective_kernel {d n : ℕ} (hd : 0 < d) (G : GellMann d) {β : ℝ} (hβ : 0 ≤ β) (X : Op d n) :
    LSU G β n X = 0 ↔ ∀ A : Matrix (Fin d) (Fin d) ℂ, Commute (collective n A) X := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have nz : ((Real.sqrt (2*d) : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  constructor
  · intro hX A
    have h : hamiltonianDavies (Ham d n) (Ham_isHermitian d n) (jumps G n) β X = 0 := by
      change DaviesMFHeis.daviesGen (Ham_isHermitian d n) _ (jumps G n) X = 0 at hX
      rwa [DaviesMissionPort.missionDavies_eq,daviesLinearMap_apply] at hX
    have hJ (a) : Commute (jumps G n a) X := commute_jump_of_davies_eq_zero _ _ _ (Equiv.refl _)
      (fun k => (herm_jumps G k).eq.symm) hβ X h a
    have hG (a) : Commute (collective n (G.gm a)) X := by
      have hh := (hJ a).eq
      rw [jumps,Matrix.smul_mul,Matrix.mul_smul] at hh
      exact smul_right_injective _ nz hh
    exact all_of_gm hd G X hG A
  · intro h
    rw [collective_dissipators]
    apply Finset.sum_eq_zero;intro a _
    let B := jumps G n a
    have hc : Commute B X := (h (G.gm a)).smul_left _
    change B*X*B-(1/2:ℂ) • (B*B*X+X*(B*B))=0
    rw [show B*B*X = B*X*B by exact (Matrix.mul_assoc B B X).trans ((congrArg (B * ·) hc.eq).trans (Matrix.mul_assoc B X B).symm),
        show X*(B*B) = B*X*B by exact (Matrix.mul_assoc _ _ _).symm.trans (congrArg (· * B) hc.eq.symm)]
    module

open NormedSpace

open scoped Matrix.Norms.Operator in
private theorem commute_of_commute_exp {d : Type*} [Fintype d] [DecidableEq d]
    {A X : Matrix d d ℂ} (h : ∀ t : ℝ, Commute (exp (t • A)) X) : Commute A X := by
  have he : HasDerivAt (fun t : ℝ ↦ exp (t • A)) A 0 := by
    have hd := hasDerivAt_exp_smul_const A (0 : ℝ)
    simp only [zero_smul, exp_zero, one_mul] at hd
    exact hd
  have hfun : (fun t : ℝ ↦ exp (t • A) * X) = fun t : ℝ ↦ X * exp (t • A) :=
    funext fun t ↦ (h t).eq
  have hl := he.mul_const X
  rw [hfun] at hl
  exact hl.unique (he.const_mul X)

open scoped Matrix.Norms.Operator in
private theorem exp_collective {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    exp (collective n A) = tensorPow n (exp A) := by
  have he : collective n A = Matrix.multiKroneckerSum (fun _ : Fin n => A) := by
    rw [Matrix.multiKroneckerSum_def]
    change (∑ i : Fin n, siteOp i A) = _
    apply sum_congr rfl; intro i _;ext x y;simp only [Matrix.subsystemLift_apply,siteOp,Matrix.of_apply];split_ifs <;> aesop
  rw [he,Matrix.exp_multiKroneckerSum]
  rfl

open scoped Matrix.Norms.L2Operator in
/-- Every finite unitary matrix has a complex matrix logarithm, even when its
spectrum meets the branch cut of the principal scalar logarithm. -/
private theorem unitary_log {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ A : Matrix (Fin d) (Fin d) ℂ, exp A = U.val := by
  let u : unitary (Matrix (Fin d) (Fin d) ℂ) := U
  have hu : IsStarNormal u.val := inferInstance
  refine ⟨cfc Complex.log u.val,?_⟩
  rw [← CFC.complex_exp_eq_normedSpace_exp,← cfc_comp' Complex.exp Complex.log u.val (by fun_prop) (u.val.finite_spectrum.continuousOn _)]
  change _ = u.val
  conv_rhs => rw [←cfc_id' ℂ u.val]
  apply cfc_congr
  intro z hz
  have hzn := spectrum.norm_eq_one_of_unitary u.property hz
  exact Complex.exp_log (fun he => by simp [he] at hzn)

open scoped Matrix.Norms.L2Operator in
/-- The fixed points of the collective Davies generator are precisely the
commutant of the unitaries in the physical tensor representation. -/
theorem su_kernel {d n : ℕ} (hd : 0 < d) (G : GellMann d) {β : ℝ} (hβ : 0 ≤ β) :
    LinearMap.ker (LSU G β n) = commSU d n := by
  ext X
  rw [LinearMap.mem_ker,collective_kernel hd G hβ]
  change (∀ A, Commute (collective n A) X) ↔ ∀ Y ∈ Set.range (Q (d := d) n), Y*X = X*Y
  constructor
  · rintro h _ ⟨U,rfl⟩
    obtain ⟨A,hA⟩ := unitary_log (U := (⟨U.val,U.property.1⟩ : Matrix.unitaryGroup (Fin d) ℂ))
    change tensorPow n U.val * X = X * tensorPow n U.val
    rw [←hA,←exp_collective]
    exact (h A).exp_left
  · intro h
    have hU (V : Matrix.unitaryGroup (Fin d) ℂ) : Commute (tensorPow n V.val) X :=
      (InterchangePort.comm_tensor_unitary hd (fun U => (show Commute (Q n U) X from h _ ⟨U,rfl⟩).symm) V).symm
    apply all_of_gm hd G X
    intro a
    have hx : Commute (Complex.I • collective n (G.gm a)) X := by
      apply commute_of_commute_exp
      intro t
      let A := Complex.I • (t • G.gm a)
      have hA : exp A ∈ Matrix.unitaryGroup (Fin d) ℂ := by
        let +nondep : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℂ) := .restrictScalars ℚ ℂ _
        apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
        have ht : IsSelfAdjoint (t • G.gm a) := by
          change star (t • G.gm a) = t • G.gm a
          rw [star_smul, star_trivial t, (G.herm a).isSelfAdjoint.star_eq]
        exact ht.smul_mem_skewAdjoint Complex.conj_I
      have hv := hU ⟨exp A,hA⟩
      change Commute (tensorPow n (exp A)) X at hv
      rw [←exp_collective] at hv
      simpa only [A,←Complex.coe_smul,map_smul,smul_comm Complex.I] using hv
    have hy := hx.smul_left (-Complex.I)
    simpa [smul_smul] using hy

end InterchangePort.Casimir


open MFInterchange
theorem solution (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (β : ℝ) (hβ : 0 < β) :
    LinearMap.ker (LSU G β n) = commSU d n := InterchangePort.Casimir.su_kernel (by omega) G hβ.le
