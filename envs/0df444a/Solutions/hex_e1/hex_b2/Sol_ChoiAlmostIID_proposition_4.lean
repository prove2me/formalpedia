-- Prove2me | solution 1 for ChoiAlmostIID.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:21:59.588844+00:00
-- url     : https://prove2.me/submissions/87669af6-b1ae-4125-b792-849799e96a05

import Mathlib
import Definitions.hex_22.hex_8c.Def_ChoiAlmostIID_Constructions

open Matrix Filter Topology
open scoped ComplexOrder ENNReal InnerProductSpace

open ChoiAlmostIID

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace P4

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A unitary basis of `ℂ^ι` whose `i0`-th vector is a given unit vector. -/
lemma vec_basis (θ : ι → ℂ) (hθ : IsUnitVec θ) (i0 : ι) :
    ∃ B : ι → ι → ℂ, B i0 = θ ∧ (∀ i i', ∑ x, star (B i x) * B i' x = if i = i' then 1 else 0) ∧
      (∀ x y, ∑ i, B i x * star (B i y) = if x = y then 1 else 0) := by
  classical
  have hon : Orthonormal ℂ (({i0} : Set ι).domRestrict (fun _ => (WithLp.toLp 2 θ : EuclideanSpace ℂ ι))) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim i j
    rw [if_pos hij]
    show ⟪(WithLp.toLp 2 θ : EuclideanSpace ℂ ι), WithLp.toLp 2 θ⟫_ℂ = 1
    rw [EuclideanSpace.inner_toLp_toLp]
    have := hθ
    simp only [IsUnitVec, dotProduct, Pi.star_apply] at this
    rw [← this, dotProduct]
    exact Finset.sum_congr rfl fun x _ => by simp [mul_comm]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ)
    (E := EuclideanSpace ℂ ι) (ι := ι) (by rw [finrank_euclideanSpace]) hon
  refine ⟨fun i x => (b i).ofLp x, ?_, ?_, ?_⟩
  · funext x
    show (b i0).ofLp x = θ x
    rw [hb i0 (Set.mem_singleton i0)]
  · intro i i'
    have := orthonormal_iff_ite.mp b.orthonormal i i'
    rw [← this, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun x _ => by simp [mul_comm]
  · intro x y
    -- unitarity from the matrix with orthonormal columns being square
    let Bm : Matrix ι ι ℂ := Matrix.of fun x i => (b i).ofLp x
    have h1 : Bmᴴ * Bm = 1 := by
      ext i i'
      have := orthonormal_iff_ite.mp b.orthonormal i i'
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at this
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Bm, Matrix.of_apply, Matrix.one_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun x _ => by simp [mul_comm]
    have h2 : Bm * Bmᴴ = 1 := mul_eq_one_comm.mp h1
    have := congrFun (congrFun h2 x) y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Bm, Matrix.of_apply,
      Matrix.one_apply] at this
    exact this


lemma prod_ite_eq_fun' {n : ℕ} {α : Type} [DecidableEq α] (f g : Fin n → α) :
    ∏ i, (if f i = g i then (1 : ℂ) else 0) = if f = g then 1 else 0 := by
  by_cases h : f = g
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ g i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

section Prod

variable {m : ℕ} (B : Fin m → ι → ι → ℂ)

/-- Product basis vectors. -/
def e (σ : Fin m → ι) : (Fin m → ι) → ℂ := fun x => ∏ j, B j (σ j) (x j)

/-- Coefficient of `v` along `e σ`. -/
def coef (σ : Fin m → ι) (v : (Fin m → ι) → ℂ) : ℂ := ∑ x, star (e B σ x) * v x

lemma e_unitary (hBun : ∀ j x y, ∑ i, B j i x * star (B j i y) = if x = y then 1 else 0)
    (x y : Fin m → ι) : ∑ σ, e B σ x * star (e B σ y) = if x = y then 1 else 0 := by
  simp only [e, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j i => B j i (x j) * star (B j i (y j)))]
  simp only [hBun]
  exact prod_ite_eq_fun' x y

lemma e_orth (hBon : ∀ j i i', ∑ x, star (B j i x) * B j i' x = if i = i' then 1 else 0)
    (σ σ' : Fin m → ι) : ∑ x, star (e B σ x) * e B σ' x = if σ = σ' then 1 else 0 := by
  simp only [e, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j x => star (B j (σ j) x) * B j (σ' j) x)]
  simp only [hBon]
  exact prod_ite_eq_fun' σ σ'

lemma expand (hBun : ∀ j x y, ∑ i, B j i x * star (B j i y) = if x = y then 1 else 0)
    (v : (Fin m → ι) → ℂ) (x : Fin m → ι) : v x = ∑ σ, coef B σ v * e B σ x := by
  simp only [coef, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ y, ∑ σ, star (e B σ y) * v y * e B σ x = v y * (if x = y then 1 else 0) := by
    intro y
    rw [← e_unitary B hBun x y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma coef_add (σ : Fin m → ι) (v w : (Fin m → ι) → ℂ) :
    coef B σ (v + w) = coef B σ v + coef B σ w := by
  simp only [coef, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma coef_smul (σ : Fin m → ι) (c : ℂ) (v : (Fin m → ι) → ℂ) :
    coef B σ (c • v) = c * coef B σ v := by
  simp only [coef, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

end Prod


lemma sum_factor {m : ℕ} (j0 : Fin m) (c : ι) (f : ι → ℂ) (g : (Fin m → ι) → ℂ)
    (hg : ∀ x z, g (Function.update x j0 z) = g x) (hf : ∑ z, f z = 0) :
    ∑ x : Fin m → ι, f (x j0) * g x = 0 := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun x : Fin m → ι => x j0) (fun x => f (x j0) * g x)]
  have hC : ∀ z, ∑ x ∈ Finset.univ.filter (fun x : Fin m → ι => x j0 = z), f (x j0) * g x =
      f z * ∑ x ∈ Finset.univ.filter (fun x : Fin m → ι => x j0 = c), g x := by
    intro z
    have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin m → ι => x j0 = z), f (x j0) * g x =
        f z * ∑ x ∈ Finset.univ.filter (fun x : Fin m → ι => x j0 = z), g x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
    rw [h1]
    have hsame : ∑ x ∈ Finset.univ.filter (fun x : Fin m → ι => x j0 = z), g x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin m → ι => x j0 = c), g x := by
      refine Finset.sum_nbij' (fun x : Fin m → ι => Function.update x j0 c)
        (fun x : Fin m → ι => Function.update x j0 z) ?_ ?_ ?_ ?_ ?_
      · intro x _; simp
      · intro x _; simp
      · intro x hx
        have := (Finset.mem_filter.mp hx).2
        funext j
        by_cases hj : j = j0
        · subst hj; simp [this]
        · simp [hj]
      · intro x hx
        have := (Finset.mem_filter.mp hx).2
        funext j
        by_cases hj : j = j0
        · subst hj; simp [this]
        · simp [hj]
      · intro x _
        exact (hg x c).symm
    rw [hsame]
  simp only [hC]
  rw [← Finset.sum_mul, hf, zero_mul]

lemma coef_W {m r : ℕ} (θ : Fin m → ι → ℂ) (B : Fin m → ι → ι → ℂ) (i0 : ι)
    (hB0 : ∀ j, B j i0 = θ j)
    (hBon : ∀ j i i', ∑ x, star (B j i x) * B j i' x = if i = i' then 1 else 0)
    (v : (Fin m → ι) → ℂ) (hv : v ∈ defectSpaceW θ r) (σ : Fin m → ι)
    (hσ : r < (Finset.univ.filter (fun j => σ j ≠ i0)).card) : coef B σ v = 0 := by
  classical
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨F, hF, ω, rfl⟩ := hw
    obtain ⟨j0, hj0σ, hj0F⟩ : ∃ j0, σ j0 ≠ i0 ∧ j0 ∉ F := by
      by_contra hcon
      push Not at hcon
      have hsub : Finset.univ.filter (fun j => σ j ≠ i0) ⊆ F := by
        intro j hj
        exact hcon j (Finset.mem_filter.mp hj).2
      have := Finset.card_le_card hsub
      omega
    have hj0c : j0 ∈ Fᶜ := Finset.mem_compl.mpr hj0F
    let f : ι → ℂ := fun z => star (B j0 (σ j0) z) * θ j0 z
    let g : (Fin m → ι) → ℂ := fun x => (∏ j ∈ Finset.univ.erase j0, star (B j (σ j) (x j))) *
      (∏ j ∈ Fᶜ.erase j0, θ j (x j)) * ω (fun j : F => x j)
    have hsplit : ∀ x : Fin m → ι, star (e B σ x) * ((∏ j ∈ Fᶜ, θ j (x j)) * ω (fun j : F => x j)) =
        f (x j0) * g x := by
      intro x
      simp only [e, star_prod, f, g]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0),
        ← Finset.mul_prod_erase Fᶜ _ hj0c]
      ring
    have hg : ∀ x z, g (Function.update x j0 z) = g x := by
      intro x z
      simp only [g]
      congr 1
      · congr 1
        · refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        · refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      · congr 1
        funext j
        rw [Function.update_of_ne]
        intro h
        exact hj0F (h ▸ j.2)
    have hf : ∑ z, f z = 0 := by
      simp only [f]
      rw [← hB0 j0, hBon, if_neg hj0σ]
    show ∑ x, star (e B σ x) * ((∏ j ∈ Fᶜ, θ j (x j)) * ω (fun j : F => x j)) = 0
    simp only [hsplit]
    exact sum_factor j0 i0 f g hg hf
  | zero => simp [coef]
  | add x y _ _ hx hy => rw [coef_add, hx, hy, add_zero]
  | smul c x _ hx => rw [coef_smul, hx, mul_zero]


lemma cs_ineq {X : Type} [Fintype X] (q y : X → ℂ) :
    ‖∑ x, star (q x) * y x‖ ^ 2 ≤ (∑ x, ‖q x‖ ^ 2) * (∑ x, ‖y x‖ ^ 2) := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 q : EuclideanSpace ℂ X) (WithLp.toLp 2 y)
  rw [EuclideanSpace.inner_toLp_toLp] at h
  have hq := EuclideanSpace.norm_sq_eq (𝕜 := ℂ) (WithLp.toLp 2 q : EuclideanSpace ℂ X)
  have hy := EuclideanSpace.norm_sq_eq (𝕜 := ℂ) (WithLp.toLp 2 y : EuclideanSpace ℂ X)
  have h2 : ‖∑ x, star (q x) * y x‖ = ‖y ⬝ᵥ star q‖ := by
    rw [dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by simp [mul_comm]
  rw [h2]
  calc ‖y ⬝ᵥ star q‖ ^ 2 ≤ (‖(WithLp.toLp 2 q : EuclideanSpace ℂ X)‖ *
        ‖(WithLp.toLp 2 y : EuclideanSpace ℂ X)‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = (∑ x, ‖q x‖ ^ 2) * (∑ x, ‖y x‖ ^ 2) := by
        rw [mul_pow, hq, hy]

/-- `Tr(ρ Y Y†) ≤ Tr(Y Y†)` for a density matrix `ρ`. -/
lemma trace_le {X K : Type} [Fintype X] [DecidableEq X] [Fintype K]
    (Q : Matrix X X ℂ) (hQ : (Q * Qᴴ).trace = 1) (Y : Matrix X K ℂ) :
    ((Q * Qᴴ) * (Y * Yᴴ)).trace.re ≤ (Y * Yᴴ).trace.re := by
  have h1 : ((Q * Qᴴ) * (Y * Yᴴ)).trace = ∑ k, ∑ l, star (∑ x, star (Q x l) * Y x k) *
      (∑ x, star (Q x l) * Y x k) := by
    rw [show (Q * Qᴴ) * (Y * Yᴴ) = (Q * (Qᴴ * Y)) * Yᴴ by simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x' _ => ?_
    ring
  have hre : ∀ w : ℂ, (star w * w).re = ‖w‖ ^ 2 := by
    intro w
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hre' : ∀ w : ℂ, (w * star w).re = ‖w‖ ^ 2 := by
    intro w; rw [mul_comm]; exact hre w
  have hY : (Y * Yᴴ).trace.re = ∑ k, ∑ x, ‖Y x k‖ ^ 2 := by
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, hre']
    exact Finset.sum_comm
  have hQn : ∑ l, ∑ x, ‖Q x l‖ ^ 2 = 1 := by
    have h2 := congrArg Complex.re hQ
    rw [Matrix.trace] at h2
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, hre',
      Complex.one_re] at h2
    rw [Finset.sum_comm]
    exact h2
  rw [h1, hY]
  simp only [Complex.re_sum, hre]
  calc ∑ k, ∑ l, ‖∑ x, star (Q x l) * Y x k‖ ^ 2
      ≤ ∑ k, ∑ l, (∑ x, ‖Q x l‖ ^ 2) * (∑ x, ‖Y x k‖ ^ 2) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => cs_ineq _ _
    _ = ∑ k, ∑ x, ‖Y x k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_mul, hQn, one_mul]


section Proj

variable {m : ℕ} (B : Fin m → ι → ι → ℂ)

/-- The matrix whose columns are the product vectors indexed by `G`. -/
def WG (G : Finset (Fin m → ι)) : Matrix (Fin m → ι) G ℂ := Matrix.of fun x σ => e B σ.1 x

/-- The projector onto the span of the product vectors indexed by `G`. -/
def PG (G : Finset (Fin m → ι)) : Matrix (Fin m → ι) (Fin m → ι) ℂ := WG B G * (WG B G)ᴴ

lemma WG_orth (hBon : ∀ j i i', ∑ x, star (B j i x) * B j i' x = if i = i' then 1 else 0)
    (G : Finset (Fin m → ι)) : (WG B G)ᴴ * WG B G = 1 := by
  ext σ σ'
  simp only [WG, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [e_orth B hBon]
  by_cases h : σ = σ'
  · subst h; simp
  · rw [if_neg (fun h' => h (Subtype.ext h')), if_neg h]

lemma PG_herm (G : Finset (Fin m → ι)) : (PG B G)ᴴ = PG B G := by
  simp only [PG, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

lemma PG_idem (hBon : ∀ j i i', ∑ x, star (B j i x) * B j i' x = if i = i' then 1 else 0)
    (G : Finset (Fin m → ι)) : PG B G * PG B G = PG B G := by
  simp only [PG]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (WG B G)ᴴ, WG_orth B hBon, Matrix.one_mul]

/-- If the columns of `ρ` have no component outside `G`, then `PG ρ = ρ`. -/
lemma PG_mul (hBun : ∀ j x y, ∑ i, B j i x * star (B j i y) = if x = y then 1 else 0)
    (G : Finset (Fin m → ι)) (ρ : Matrix (Fin m → ι) (Fin m → ι) ℂ)
    (hρ : ∀ y, ∀ σ ∉ G, coef B σ (fun x => ρ x y) = 0) : PG B G * ρ = ρ := by
  ext x y
  rw [expand B hBun (fun x => ρ x y) x]
  simp only [PG, WG, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← Finset.sum_subset (Finset.subset_univ G) (fun σ _ hσ => by rw [hρ y σ hσ, zero_mul])]
  rw [← Finset.sum_coe_sort G]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [coef]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by ring

end Proj


section Bound

variable {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c]

lemma piTensor_mul' {n : ℕ} (M : Fin n → Matrix c b ℂ) (M' : Fin n → Matrix b a ℂ) :
    piTensor M * piTensor M' = piTensor (fun i => M i * M' i) := by
  ext y x
  simp only [Matrix.mul_apply, piTensor, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

lemma piTensor_conjTranspose' {n : ℕ} (M : Fin n → Matrix c a ℂ) :
    (piTensor M)ᴴ = piTensor (fun i => (M i)ᴴ) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, piTensor, Matrix.of_apply]
  rw [star_prod]

lemma psd_factor {m : Type} [Fintype m] [DecidableEq m] (J : Matrix m m ℂ) (hJ : J.PosSemidef) :
    ∃ R : Matrix m m ℂ, J = R * Rᴴ := by
  set U : Matrix m m ℂ := (hJ.1.eigenvectorUnitary : Matrix m m ℂ) with hU
  have h := hJ.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
  have hd : (RCLike.ofReal ∘ hJ.1.eigenvalues : m → ℂ) = fun i =>
      ((Real.sqrt (hJ.1.eigenvalues i) : ℝ) : ℂ) * star ((Real.sqrt (hJ.1.eigenvalues i) : ℝ) : ℂ) := by
    funext i
    simp only [Function.comp_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hJ.eigenvalues_nonneg i)]
    rfl
  refine ⟨U * Matrix.diagonal (fun i => ((Real.sqrt (hJ.1.eigenvalues i) : ℝ) : ℂ)), ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
  refine h.trans ?_
  rw [hd]
  rfl

/-- Diagonal entries of a product operator in a product basis. -/
lemma prod_entry {m : ℕ} (B : Fin m → ι → ι → ℂ) (M : Fin m → Matrix ι ι ℂ) (σ : Fin m → ι) :
    ∑ x, ∑ y, star (e B σ x) * piTensor M x y * e B σ y =
      ∏ j, (star (B j (σ j)) ⬝ᵥ (M j *ᵥ B j (σ j))) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [e, piTensor, Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by ring

/-- A factor `⟨u, M u⟩` with `0 ≤ M ≤ 1` and `u` a unit vector lies in `[0,1]`. -/
lemma factor_bounds (M : Matrix ι ι ℂ) (hM0 : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    (u : ι → ℂ) (hu : star u ⬝ᵥ u = 1) :
    (star u ⬝ᵥ (M *ᵥ u)) = (((star u ⬝ᵥ (M *ᵥ u)).re : ℝ) : ℂ) ∧
      0 ≤ (star u ⬝ᵥ (M *ᵥ u)).re ∧ (star u ⬝ᵥ (M *ᵥ u)).re ≤ 1 := by
  have h0 := hM0.dotProduct_mulVec_nonneg u
  have h1 := hM1.dotProduct_mulVec_nonneg u
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hu] at h1
  rw [Complex.nonneg_iff] at h0 h1
  refine ⟨Complex.ext (by simp) (by simp [h0.2.symm]), h0.1, ?_⟩
  have := h1.1
  simp only [Complex.sub_re, Complex.one_re] at this
  linarith

end Bound


lemma sigma_bound {m : ℕ} (θ : Fin m → ι → ℂ) (B : Fin m → ι → ι → ℂ) (i0 : ι)
    (hB0 : ∀ j, B j i0 = θ j)
    (hBon : ∀ j i i', ∑ x, star (B j i x) * B j i' x = if i = i' then 1 else 0)
    (T : Fin m → Matrix ι ι ℂ) (hT0 : ∀ j, (T j).PosSemidef)
    (hT1 : ∀ j, (1 - T j).PosSemidef) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hθT : ∀ j, 1 - η ≤ (star (θ j) ⬝ᵥ (T j *ᵥ θ j)).re) (r t : ℕ) (hrt : r ≤ t)
    (S : Finset (Fin m)) (hS : t < S.card) (σ : Fin m → ι)
    (hσ : (Finset.univ.filter (fun j => σ j ≠ i0)).card ≤ r) :
    (∏ j, (star (B j (σ j)) ⬝ᵥ ((if j ∈ S then 1 - T j else T j) *ᵥ B j (σ j)))).re ≤
      η ^ (t - r + 1) := by
  classical
  set M : Fin m → Matrix ι ι ℂ := fun j => if j ∈ S then 1 - T j else T j with hMdef
  have hM0 : ∀ j, (M j).PosSemidef := by
    intro j; by_cases h : j ∈ S
    · simp only [M, if_pos h]; exact hT1 j
    · simp only [M, if_neg h]; exact hT0 j
  have hM1 : ∀ j, (1 - M j).PosSemidef := by
    intro j; by_cases h : j ∈ S
    · simp only [M, if_pos h, sub_sub_cancel]; exact hT0 j
    · simp only [M, if_neg h]; exact hT1 j
  have hunit : ∀ j i, star (B j i) ⬝ᵥ B j i = 1 := by
    intro j i
    have := hBon j i i
    rw [if_pos rfl] at this
    rw [dotProduct]
    exact this
  set f : Fin m → ℝ := fun j => (star (B j (σ j)) ⬝ᵥ (M j *ᵥ B j (σ j))).re with hf
  have hfb : ∀ j, (star (B j (σ j)) ⬝ᵥ (M j *ᵥ B j (σ j))) = ((f j : ℝ) : ℂ) ∧
      0 ≤ f j ∧ f j ≤ 1 := fun j => factor_bounds (M j) (hM0 j) (hM1 j) _ (hunit j (σ j))
  have hprod : (∏ j, (star (B j (σ j)) ⬝ᵥ (M j *ᵥ B j (σ j)))).re = ∏ j, f j := by
    rw [Finset.prod_congr rfl (fun j _ => (hfb j).1), ← Complex.ofReal_prod, Complex.ofReal_re]
  show (∏ j, (star (B j (σ j)) ⬝ᵥ (M j *ᵥ B j (σ j)))).re ≤ η ^ (t - r + 1)
  rw [hprod]
  set A := S.filter (fun j => σ j = i0) with hA
  have hfA : ∀ j ∈ A, f j ≤ η := by
    intro j hj
    obtain ⟨hjS, hjσ⟩ := Finset.mem_filter.mp hj
    have h1 : f j = 1 - (star (θ j) ⬝ᵥ (T j *ᵥ θ j)).re := by
      simp only [f, M, if_pos hjS, hjσ, hB0]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      have := hunit j i0
      rw [hB0] at this
      rw [this, Complex.sub_re, Complex.one_re]
    rw [h1]
    linarith [hθT j]
  have hcard : t - r + 1 ≤ A.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun j => σ j = i0)
    have h2 : (S.filter (fun j => ¬ σ j = i0)).card ≤ r :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans hσ
    have h3 : A.card + (S.filter (fun j => ¬ σ j = i0)).card = S.card := h1
    omega
  calc ∏ j, f j = (∏ j ∈ A, f j) * ∏ j ∈ Finset.univ \ A, f j := by
        rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ A)]
    _ ≤ (∏ j ∈ A, f j) * 1 := by
        apply mul_le_mul_of_nonneg_left
        · exact Finset.prod_le_one (fun j _ => (hfb j).2.1) (fun j _ => (hfb j).2.2)
        · exact Finset.prod_nonneg fun j _ => (hfb j).2.1
    _ = ∏ j ∈ A, f j := mul_one _
    _ ≤ ∏ j ∈ A, η := Finset.prod_le_prod (fun j _ => (hfb j).2.1) hfA
    _ = η ^ A.card := Finset.prod_const η
    _ ≤ η ^ (t - r + 1) := pow_le_pow_of_le_one hη0 hη1 hcard


lemma trace_S_bound {m : ℕ} (θ : Fin m → ι → ℂ) (B : Fin m → ι → ι → ℂ) (i0 : ι)
    (hB0 : ∀ j, B j i0 = θ j)
    (hBon : ∀ j i i', ∑ x, star (B j i x) * B j i' x = if i = i' then 1 else 0)
    (hBun : ∀ j x y, ∑ i, B j i x * star (B j i y) = if x = y then 1 else 0)
    (T : Fin m → Matrix ι ι ℂ) (hT0 : ∀ j, (T j).PosSemidef)
    (hT1 : ∀ j, (1 - T j).PosSemidef) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hθT : ∀ j, 1 - η ≤ (star (θ j) ⬝ᵥ (T j *ᵥ θ j)).re) (r t : ℕ) (hrt : r ≤ t)
    (ρ : Matrix (Fin m → ι) (Fin m → ι) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (hsupp : LinearMap.range (Matrix.toLin' ρ) ≤ defectSpaceW θ r)
    (S : Finset (Fin m)) (hS : t < S.card) :
    (Matrix.trace (ρ * productPOVM T S)).re ≤
      ((Finset.univ.filter (fun σ : Fin m → ι =>
        (Finset.univ.filter (fun j => σ j ≠ i0)).card ≤ r)).card : ℝ) * η ^ (t - r + 1) := by
  classical
  set G := Finset.univ.filter (fun σ : Fin m → ι =>
    (Finset.univ.filter (fun j => σ j ≠ i0)).card ≤ r) with hG
  have hcol : ∀ y, ∀ σ ∉ G, coef B σ (fun x => ρ x y) = 0 := by
    intro y σ hσ
    have hmem : (fun x => ρ x y) ∈ defectSpaceW θ r := by
      apply hsupp
      refine ⟨Pi.single y 1, ?_⟩
      funext x
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hσ' : r < (Finset.univ.filter (fun j => σ j ≠ i0)).card := by
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hσ
      exact hσ
    exact coef_W θ B i0 hB0 hBon _ hmem σ hσ'
  have hPρ : PG B G * ρ = ρ := PG_mul B hBun G ρ hcol
  have hρH : ρᴴ = ρ := hρ.1.1
  have hρP : ρ * PG B G = ρ := by
    have := congrArg Matrix.conjTranspose hPρ
    rw [Matrix.conjTranspose_mul, PG_herm, hρH] at this
    exact this
  set M : Fin m → Matrix ι ι ℂ := fun j => if j ∈ S then 1 - T j else T j with hMdef
  have hM0 : ∀ j, (M j).PosSemidef := by
    intro j; by_cases h : j ∈ S
    · simp only [M, if_pos h]; exact hT1 j
    · simp only [M, if_neg h]; exact hT0 j
  choose N hN using fun j => psd_factor (M j) (hM0 j)
  have hfac : productPOVM T S = piTensor N * (piTensor N)ᴴ := by
    rw [piTensor_conjTranspose', piTensor_mul']
    show piTensor M = _
    congr 1
    funext j
    exact hN j
  set P := PG B G with hP
  set Pm := productPOVM T S with hPmdef
  have htr : (ρ * Pm).trace = (ρ * ((P * piTensor N) * (P * piTensor N)ᴴ)).trace := by
    rw [Matrix.conjTranspose_mul, PG_herm]
    have e1 : P * piTensor N * ((piTensor N)ᴴ * P) = P * Pm * P := by
      rw [hfac]; simp only [Matrix.mul_assoc]
    rw [e1]
    calc (ρ * Pm).trace = (P * (ρ * P * Pm)).trace := by rw [hρP, ← Matrix.mul_assoc, hPρ]
      _ = (ρ * P * Pm * P).trace := by rw [Matrix.trace_mul_comm]
      _ = (ρ * (P * Pm * P)).trace := by simp only [Matrix.mul_assoc]
  obtain ⟨Q, hQ⟩ := psd_factor ρ hρ.1
  have h1 := trace_le Q (by rw [← hQ]; exact hρ.2) (P * piTensor N)
  rw [← hQ, ← htr] at h1
  have h2 : ((P * piTensor N) * (P * piTensor N)ᴴ).trace =
      ∑ σ : G, ∑ x, ∑ y, star (e B σ.1 x) * Pm x y * e B σ.1 y := by
    rw [Matrix.conjTranspose_mul, PG_herm]
    have e1 : P * piTensor N * ((piTensor N)ᴴ * P) = P * (Pm * P) := by
      rw [hfac]; simp only [Matrix.mul_assoc]
    rw [e1, Matrix.trace_mul_comm, Matrix.mul_assoc, PG_idem B hBon]
    simp only [P, PG]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, WG, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  have h3 : ∀ σ : G, (∑ x, ∑ y, star (e B σ.1 x) * Pm x y * e B σ.1 y).re ≤ η ^ (t - r + 1) := by
    intro σ
    show (∑ x, ∑ y, star (e B σ.1 x) * productPOVM T S x y * e B σ.1 y).re ≤ _
    rw [productPOVM, prod_entry B M σ.1]
    have hσ := σ.2
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact sigma_bound θ B i0 hB0 hBon T hT0 hT1 η hη0 hη1 hθT r t hrt S hS σ.1 hσ
  calc (ρ * Pm).trace.re ≤ ((P * piTensor N) * (P * piTensor N)ᴴ).trace.re := h1
    _ = ∑ σ : G, (∑ x, ∑ y, star (e B σ.1 x) * Pm x y * e B σ.1 y).re := by
        rw [h2, Complex.re_sum]
    _ ≤ ∑ σ : G, η ^ (t - r + 1) := Finset.sum_le_sum fun σ _ => h3 σ
    _ = (G.card : ℝ) * η ^ (t - r + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]


lemma G_card (i0 : ι) (m r : ℕ) (hrm : r ≤ m) :
    (Finset.univ.filter (fun σ : Fin m → ι =>
      (Finset.univ.filter (fun j => σ j ≠ i0)).card ≤ r)).card ≤
      m.choose r * (Fintype.card ι) ^ r := by
  classical
  have hsub : Finset.univ.filter (fun σ : Fin m → ι =>
      (Finset.univ.filter (fun j => σ j ≠ i0)).card ≤ r) ⊆
      (Finset.powersetCard r (Finset.univ : Finset (Fin m))).biUnion
        (fun F => Finset.univ.filter (fun σ : Fin m → ι => ∀ j ∉ F, σ j = i0)) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨F, hF1, hF2, hF3⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ (Finset.univ.filter (fun j => σ j ≠ i0))) hσ
      (by rw [Finset.card_univ, Fintype.card_fin]; exact hrm)
    rw [Finset.mem_biUnion]
    refine ⟨F, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ F, hF3⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    by_contra h
    exact hj (hF1 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
  have hF : ∀ F ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)),
      (Finset.univ.filter (fun σ : Fin m → ι => ∀ j ∉ F, σ j = i0)).card ≤ (Fintype.card ι) ^ r := by
    intro F hF
    have hFc := (Finset.mem_powersetCard.mp hF).2
    calc (Finset.univ.filter (fun σ : Fin m → ι => ∀ j ∉ F, σ j = i0)).card
        ≤ (Finset.univ : Finset (F → ι)).card := by
          refine Finset.card_le_card_of_injOn (fun σ => fun j : F => σ j)
            (fun σ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
          intro σ hσ σ' hσ' h
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ hσ'
          funext j
          by_cases hj : j ∈ F
          · exact congrFun h ⟨j, hj⟩
          · rw [hσ j hj, hσ' j hj]
      _ = (Fintype.card ι) ^ r := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hFc]
  calc _ ≤ ((Finset.powersetCard r (Finset.univ : Finset (Fin m))).biUnion
        (fun F => Finset.univ.filter (fun σ : Fin m → ι => ∀ j ∉ F, σ j = i0))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ F ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)),
        (Finset.univ.filter (fun σ : Fin m → ι => ∀ j ∉ F, σ j = i0)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ F ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)), (Fintype.card ι) ^ r :=
        Finset.sum_le_sum hF
    _ = m.choose r * (Fintype.card ι) ^ r := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]

end P4

/-- Proposition 4, Eqs. (80)-(83), pp. 17-18 (tail bound for product tests on a defect subspace):
`m` sites of the same dimension `d` (`ℂ^ι`, `d = |ι|`), unit vectors `|θ_j⟩`, effects
`0 ≤ T_j ≤ 1_j` with `⟨θ_j|T_j|θ_j⟩ ≥ 1 − η`, `0 ≤ η ≤ 1`, integers `0 ≤ r ≤ t ≤ m`. Every state
`ρ` with `supp(ρ) ⊆ 𝒲` obeys `Tr[ρ Σ_{S ⊆ [m], |S| > t} R_S] ≤ 2^m C(m, r) d^r η^{t−r+1}`. -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (θ : Fin m → ι → ℂ)
    (hθ : ∀ j, IsUnitVec (θ j)) (T : Fin m → Matrix ι ι ℂ) (hT0 : ∀ j, (T j).PosSemidef)
    (hT1 : ∀ j, (1 - T j).PosSemidef) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hθT : ∀ j, 1 - η ≤ (star (θ j) ⬝ᵥ (T j *ᵥ θ j)).re) (r t : ℕ) (hrt : r ≤ t) (htm : t ≤ m)
    (ρ : Matrix (Fin m → ι) (Fin m → ι) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (hsupp : LinearMap.range (Matrix.toLin' ρ) ≤ defectSpaceW θ r) :
    (Matrix.trace (ρ * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => t < S.card),
        productPOVM T S)).re ≤
      2 ^ m * (m.choose r : ℝ) * (Fintype.card ι : ℝ) ^ r * η ^ (t - r + 1) := by
  classical
  have hRHS0 : 0 ≤ 2 ^ m * (m.choose r : ℝ) * (Fintype.card ι : ℝ) ^ r * η ^ (t - r + 1) := by
    positivity
  by_cases hne : Nonempty ι
  swap
  · have hm : m = 0 := by
      by_contra h
      have hj := hθ ⟨0, by omega⟩
      haveI : IsEmpty ι := not_nonempty_iff.mp hne
      simp [IsUnitVec, dotProduct] at hj
    subst hm
    have ht : t = 0 := by omega
    subst ht
    have hempty : Finset.univ.filter (fun S : Finset (Fin 0) => 0 < S.card) = ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt, Nat.le_zero, Finset.card_eq_zero]
      exact Finset.eq_empty_of_isEmpty S
    rw [hempty, Finset.sum_empty, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    exact hRHS0
  obtain ⟨i0⟩ := hne
  choose B hB0 hBon hBun using fun j => P4.vec_basis (θ j) (hθ j) i0
  set G := Finset.univ.filter (fun σ : Fin m → ι =>
    (Finset.univ.filter (fun j => σ j ≠ i0)).card ≤ r) with hG
  have hS : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => t < S.card),
      (Matrix.trace (ρ * productPOVM T S)).re ≤ (G.card : ℝ) * η ^ (t - r + 1) := by
    intro S hS
    exact P4.trace_S_bound θ B i0 hB0 hBon hBun T hT0 hT1 η hη0 hη1 hθT r t hrt ρ hρ hsupp S
      (Finset.mem_filter.mp hS).2
  have hGc : (G.card : ℝ) ≤ (m.choose r : ℝ) * (Fintype.card ι : ℝ) ^ r := by
    exact_mod_cast P4.G_card i0 m r (hrt.trans htm)
  have hSc : ((Finset.univ.filter (fun S : Finset (Fin m) => t < S.card)).card : ℝ) ≤ 2 ^ m := by
    have := Finset.card_filter_le (Finset.univ : Finset (Finset (Fin m))) (fun S => t < S.card)
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at this
    exact_mod_cast this
  have hη : 0 ≤ η ^ (t - r + 1) := pow_nonneg hη0 _
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => t < S.card),
        (Matrix.trace (ρ * productPOVM T S)).re
      ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => t < S.card),
        (G.card : ℝ) * η ^ (t - r + 1) := Finset.sum_le_sum hS
    _ = ((Finset.univ.filter (fun S : Finset (Fin m) => t < S.card)).card : ℝ) *
        ((G.card : ℝ) * η ^ (t - r + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ m * (((m.choose r : ℝ) * (Fintype.card ι : ℝ) ^ r) * η ^ (t - r + 1)) := by
        apply mul_le_mul hSc _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hGc hη
    _ = 2 ^ m * (m.choose r : ℝ) * (Fintype.card ι : ℝ) ^ r * η ^ (t - r + 1) := by ring

