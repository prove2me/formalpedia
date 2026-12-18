-- Prove2me | solution 1 for WernerNondistill.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:38:47.562391+00:00
-- url     : https://prove2.me/submissions/663ae69e-0a3c-4270-a4c9-4fb034dd6955

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics

open Matrix
open scoped ComplexOrder

namespace L21aux

open WernerNondistill

/-! ### Coordinates in an orthonormal basis -/

section coords

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Coordinates of `f` in an orthonormal basis: `⟨b i, f⟩`. -/
noncomputable def cf (b : OrthonormalBasis X ℂ (EuclideanSpace ℂ X)) (i : X) (f : X → ℂ) : ℂ :=
  ∑ j, star ((b i : X → ℂ) j) * f j

omit [DecidableEq X] in
lemma parseval_inner (b : OrthonormalBasis X ℂ (EuclideanSpace ℂ X)) (f g : X → ℂ) :
    ∑ i, star (cf b i f) * cf b i g = ∑ j, star (f j) * g j := by
  have h := b.sum_inner_mul_inner (WithLp.toLp 2 f) (WithLp.toLp 2 g)
  simp only [PiLp.inner_apply, RCLike.inner_apply] at h
  rw [show (∑ j, star (f j) * g j) = ∑ x, g x * (starRingEnd ℂ) (f x) by
        refine Finset.sum_congr rfl fun j _ => ?_; rw [mul_comm]; rfl, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cf, star_sum, star_mul', star_star]
  congr 1
  all_goals (refine Finset.sum_congr rfl fun j _ => ?_; rw [mul_comm]; rfl)

omit [DecidableEq X] in
lemma parseval_norm (b : OrthonormalBasis X ℂ (EuclideanSpace ℂ X)) (f : X → ℂ) :
    ∑ i, ‖cf b i f‖ ^ 2 = ∑ j, ‖f j‖ ^ 2 := by
  have h := parseval_inner b f f
  have e : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [e] at h
  exact_mod_cast h

lemma basis_orth (b : OrthonormalBasis X ℂ (EuclideanSpace ℂ X)) (i j : X) :
    cf b i (b j : X → ℂ) = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp b.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [← h, cf, dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm]; rfl

lemma basis_norm (b : OrthonormalBasis X ℂ (EuclideanSpace ℂ X)) (i : X) :
    ∑ x, ‖(b i : X → ℂ) x‖ ^ 2 = 1 := by
  rw [← parseval_norm b]
  simp only [basis_orth]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg hj]; simp)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

end coords

/-! ### The knapsack bound for sorted eigenvalues -/

lemma knapsack (n : ℕ) (lam : Fin n → ℝ) (hanti : Antitone lam) (hpos : ∀ j, 0 ≤ lam j)
    (c : Fin n → ℝ) (hc0 : ∀ j, 0 ≤ c j) (hc1 : ∀ j, c j ≤ 1) (hcs : ∑ j, c j ≤ 2) :
    ∑ j, lam j * c j ≤ ∑ j : Fin n, if (j : ℕ) < 2 then lam j else 0 := by
  set μ : ℝ := if h : 1 < n then lam ⟨1, h⟩ else 0 with hμ
  have hμ0 : 0 ≤ μ := by rw [hμ]; split_ifs <;> simp [hpos]
  have hterm : ∀ j, lam j * c j ≤ (if (j : ℕ) < 2 then lam j - μ else 0) + μ * c j := by
    intro j
    by_cases h1 : 1 < n
    · have hμe : μ = lam ⟨1, h1⟩ := by rw [hμ, dif_pos h1]
      by_cases hj : (j : ℕ) < 2
      · rw [if_pos hj]
        have hle : lam ⟨1, h1⟩ ≤ lam j ∨ (j : ℕ) = 1 := by
          rcases Nat.lt_succ_iff.mp hj |>.lt_or_eq with h | h
          · left; apply hanti; show (j : ℕ) ≤ 1; omega
          · right; exact h
        rcases hle with hle | hj1
        · have := hc1 j; have := hc0 j
          rw [hμe]; nlinarith
        · have : j = ⟨1, h1⟩ := Fin.ext hj1
          subst this; rw [hμe]; nlinarith [hc0 ⟨1, h1⟩]
      · rw [if_neg hj]
        have : lam j ≤ lam ⟨1, h1⟩ := hanti (show (1 : ℕ) ≤ j by omega)
        rw [hμe]; nlinarith [hc0 j]
    · have hμe : μ = 0 := by rw [hμ, dif_neg h1]
      have hj : (j : ℕ) < 2 := by have := j.2; omega
      rw [if_pos hj, hμe]
      nlinarith [hc1 j, hpos j]
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  by_cases h1 : 1 < n
  · have hcount : ∑ j : Fin n, (if (j : ℕ) < 2 then lam j - μ else 0) =
        (∑ j : Fin n, if (j : ℕ) < 2 then lam j else 0) - 2 * μ := by
      have e : ∀ j : Fin n, (if (j : ℕ) < 2 then lam j - μ else 0) =
          (if (j : ℕ) < 2 then lam j else 0) - (if (j : ℕ) < 2 then μ else 0) := by
        intro j; split_ifs <;> ring
      simp only [e, Finset.sum_sub_distrib]
      congr 1
      rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter (fun j : Fin n => (j : ℕ) < 2)) = {⟨0, by omega⟩, ⟨1, h1⟩} := by
        ext j; simp [Fin.ext_iff]; omega
      rw [hf, Finset.sum_pair (by simp [Fin.ext_iff])]; ring
    rw [hcount]; nlinarith
  · have hμe : μ = 0 := by rw [hμ, dif_neg h1]
    rw [hμe]
    have e : ∀ j : Fin n, (if (j : ℕ) < 2 then lam j - 0 else 0) =
        (if (j : ℕ) < 2 then lam j else 0) := by intro j; split_ifs <;> ring
    simp only [e]; linarith

/-! ### Spectral facts -/

section spec

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma completeness (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (x z : ι) :
    ∑ i, (b i : ι → ℂ) x * star ((b i : ι → ℂ) z) = if x = z then 1 else 0 := by
  -- Parseval for the standard basis vectors
  have h := parseval_inner b (fun j => if j = x then 1 else 0) (fun j => if j = z then 1 else 0)
  have e1 : ∀ i, cf b i (fun j => if j = x then 1 else 0) = star ((b i : ι → ℂ) x) := by
    intro i; simp [cf]
  have e2 : ∀ i, cf b i (fun j => if j = z then 1 else 0) = star ((b i : ι → ℂ) z) := by
    intro i; simp [cf]
  simp only [e1, e2, star_star] at h
  rw [h]
  by_cases hxz : x = z
  · subst hxz; simp
  · rw [if_neg hxz]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = x
    · subst hj; simp [hxz]
    · simp [hj]

/-- `‖M‖₂² = ∑_i ‖M v_i‖²` for an orthonormal basis `v`. -/
lemma frob_basis (M : Matrix ι ι ℂ) (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    ∑ i, ∑ x, ‖(M *ᵥ (b i : ι → ℂ)) x‖ ^ 2 = frobSq M := by
  rw [Finset.sum_comm]
  unfold frobSq
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ∀ i, ‖(M *ᵥ (b i : ι → ℂ)) x‖ = ‖cf b i (fun y => star (M x y))‖ := by
    intro i
    have : (M *ᵥ (b i : ι → ℂ)) x = star (cf b i (fun y => star (M x y))) := by
      simp only [Matrix.mulVec, dotProduct, cf, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun y _ => ?_; ring
    rw [this, norm_star]
  simp only [e, parseval_norm, norm_star]

lemma hs_sum (S : Finset ι) (a w : ι → ι → ℂ) (X : Matrix ι ι ℂ) :
    hsInner (Matrix.of fun x y => ∑ j ∈ S, a j x * star (w j y)) X =
      ∑ j ∈ S, star (a j) ⬝ᵥ (X *ᵥ w j) := by
  have lhs : hsInner (Matrix.of fun x y => ∑ j ∈ S, a j x * star (w j y)) X =
      ∑ x, ∑ y, ∑ j ∈ S, star (a j y) * w j x * X y x := by
    simp only [hsInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, star_sum, star_mul', star_star, Finset.sum_mul]
  have rhs : ∑ j ∈ S, star (a j) ⬝ᵥ (X *ᵥ w j) = ∑ j ∈ S, ∑ y, ∑ x, star (a j y) * w j x * X y x := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [lhs, rhs]
  calc ∑ x, ∑ y, ∑ j ∈ S, star (a j y) * w j x * X y x
      = ∑ y, ∑ x, ∑ j ∈ S, star (a j y) * w j x * X y x := Finset.sum_comm
    _ = ∑ y, ∑ j ∈ S, ∑ x, star (a j y) * w j x * X y x :=
        Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
    _ = ∑ j ∈ S, ∑ y, ∑ x, star (a j y) * w j x * X y x := Finset.sum_comm

lemma norm_dot_le (a c : ι → ℂ) :
    ‖star a ⬝ᵥ c‖ ≤ Real.sqrt (∑ x, ‖a x‖ ^ 2) * Real.sqrt (∑ x, ‖c x‖ ^ 2) := by
  calc ‖star a ⬝ᵥ c‖ ≤ ∑ x, ‖a x‖ * ‖c x‖ := by
        unfold dotProduct
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_mul, Pi.star_apply, norm_star]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

variable (X : Matrix ι ι ℂ)

lemma eig_nonneg : ∀ i, 0 ≤ (Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i :=
  (Matrix.posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg

lemma cf_A (k : ι) (f : ι → ℂ) :
    cf (Matrix.isHermitian_conjTranspose_mul_self X).eigenvectorBasis k ((Xᴴ * X) *ᵥ f) =
      ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues k : ℂ) *
        cf (Matrix.isHermitian_conjTranspose_mul_self X).eigenvectorBasis k f := by
  set hA := Matrix.isHermitian_conjTranspose_mul_self X
  have hw := hA.mulVec_eigenvectorBasis k
  have e1 : ∀ g : ι → ℂ, cf hA.eigenvectorBasis k g =
      star (⇑(hA.eigenvectorBasis k) : ι → ℂ) ⬝ᵥ g := fun g => rfl
  rw [e1, e1, Matrix.dotProduct_mulVec]
  have e2 : star (⇑(hA.eigenvectorBasis k) : ι → ℂ) ᵥ* (Xᴴ * X) =
      star ((Xᴴ * X) *ᵥ (⇑(hA.eigenvectorBasis k) : ι → ℂ)) := by
    rw [Matrix.star_mulVec, hA.eq]
  rw [e2, hw, star_smul, RCLike.star_def, smul_dotProduct]
  simp

lemma quad_expand (f : ι → ℂ) :
    (star f ⬝ᵥ ((Xᴴ * X) *ᵥ f)).re =
      ∑ k, (Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues k *
        ‖cf (Matrix.isHermitian_conjTranspose_mul_self X).eigenvectorBasis k f‖ ^ 2 := by
  set hA := Matrix.isHermitian_conjTranspose_mul_self X
  have h := parseval_inner hA.eigenvectorBasis f ((Xᴴ * X) *ᵥ f)
  simp only [cf_A] at h
  have : star f ⬝ᵥ ((Xᴴ * X) *ᵥ f) = ∑ j, star (f j) * ((Xᴴ * X) *ᵥ f) j := rfl
  rw [this, ← h, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show star (cf hA.eigenvectorBasis k f) * ((hA.eigenvalues k : ℂ) * cf hA.eigenvectorBasis k f) =
      (hA.eigenvalues k : ℂ) * (star (cf hA.eigenvectorBasis k f) * cf hA.eigenvectorBasis k f) by ring]
  rw [Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma eig_E (j : Fin (Fintype.card ι)) :
    (Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues
        ((Fintype.equivOfCardEq (Fintype.card_fin _)) j) =
      (Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues₀ j := by
  simp [Matrix.IsHermitian.eigenvalues]

/-- Ky Fan's maximum principle for at most two orthonormal vectors from a basis. -/
lemma kyfan_family (T : Finset ι) (hT : T.card ≤ 2) (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    ∑ i ∈ T, (star (v i : ι → ℂ) ⬝ᵥ ((Xᴴ * X) *ᵥ (v i : ι → ℂ))).re ≤ kyFan2Sq X := by
  set hA := Matrix.isHermitian_conjTranspose_mul_self X with hhA
  set w := hA.eigenvectorBasis
  set c : ι → ℝ := fun k => ∑ i ∈ T, ‖cf w k (v i : ι → ℂ)‖ ^ 2 with hc
  have hsym : ∀ k i, ‖cf w k (v i : ι → ℂ)‖ = ‖cf v i (w k : ι → ℂ)‖ := by
    intro k i
    have : cf w k (v i : ι → ℂ) = star (cf v i (w k : ι → ℂ)) := by
      simp only [cf, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [this, norm_star]
  have hc0 : ∀ k, 0 ≤ c k := fun k => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hc1 : ∀ k, c k ≤ 1 := by
    intro k
    calc c k = ∑ i ∈ T, ‖cf v i (w k : ι → ℂ)‖ ^ 2 := by simp only [hc, hsym]
      _ ≤ ∑ i, ‖cf v i (w k : ι → ℂ)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => sq_nonneg _)
      _ = 1 := by rw [parseval_norm, basis_norm]
  have hcs : ∑ k, c k ≤ 2 := by
    simp only [hc]
    rw [Finset.sum_comm]
    simp only [parseval_norm, basis_norm, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hT
  have hlhs : ∑ i ∈ T, (star (v i : ι → ℂ) ⬝ᵥ ((Xᴴ * X) *ᵥ (v i : ι → ℂ))).re =
      ∑ k, hA.eigenvalues k * c k := by
    simp only [quad_expand, hc, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hlhs]
  rw [← Equiv.sum_comp (Fintype.equivOfCardEq (α := Fin (Fintype.card ι)) (β := ι)
    (Fintype.card_fin _))]
  simp only [hhA, eig_E]
  unfold kyFan2Sq
  exact knapsack _ _ (Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues₀_antitone
    (fun j => by rw [← eig_E]; exact eig_nonneg X _) _ (fun j => hc0 _) (fun j => hc1 _)
    (by rw [Equiv.sum_comp _ c]; exact hcs)

lemma rank_sum_le (S : Finset ι) (a w : ι → ι → ℂ) :
    (Matrix.of fun x y => ∑ j ∈ S, a j x * star (w j y)).rank ≤ S.card := by
  have h : (Matrix.of fun x y => ∑ j ∈ S, a j x * star (w j y)) =
      (Matrix.of fun x (j : S) => a j x) * (Matrix.of fun (j : S) y => star (w j y)) := by
    ext x y
    simp only [Matrix.of_apply, Matrix.mul_apply]
    exact (Finset.sum_coe_sort S (fun j => a j x * star (w j y))).symm
  rw [h]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  exact (Matrix.rank_le_card_width _).trans (by simp)

lemma sum_mulVec_basis (S : Finset ι) (a w : ι → ι → ℂ) (f : ι → ℂ) :
    (Matrix.of fun x y => ∑ j ∈ S, a j x * star (w j y)) *ᵥ f =
      fun x => ∑ j ∈ S, a j x * (∑ y, star (w j y) * f y) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma frob_smul (c : ℂ) (M : Matrix ι ι ℂ) : frobSq (c • M) = ‖c‖ ^ 2 * frobSq M := by
  unfold frobSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]

lemma normsq_X (f : ι → ℂ) :
    ∑ x, ‖(X *ᵥ f) x‖ ^ 2 = (star f ⬝ᵥ ((Xᴴ * X) *ᵥ f)).re := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

end spec

end L21aux

open WernerNondistill L21aux in
/-- **Lemma 2.1** (rank-two duality). For every `X ∈ L(H)`, `dim H ≥ 1`, the Ky Fan two-norm
`‖X‖_(2),2 = √(s1(X)² + s2(X)²)` is the maximum of `|⟨Z, X⟩_HS|` over `Z` with `rank Z ≤ 2` and
`‖Z‖₂ = 1`. -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (X : Matrix ι ι ℂ) :
    IsGreatest {r : ℝ | ∃ Z : Matrix ι ι ℂ, Z.rank ≤ 2 ∧ frobSq Z = 1 ∧ r = ‖hsInner Z X‖}
      (kyFan2 X) := by
  set hA := Matrix.isHermitian_conjTranspose_mul_self X with hhA
  set w := hA.eigenvectorBasis with hw
  have hXw : ∀ i, ∑ x, ‖(X *ᵥ (w i : ι → ℂ)) x‖ ^ 2 = hA.eigenvalues i := by
    intro i
    rw [normsq_X, hw, hA.mulVec_eigenvectorBasis, dotProduct_smul]
    have h1 : star (⇑(hA.eigenvectorBasis i) : ι → ℂ) ⬝ᵥ (⇑(hA.eigenvectorBasis i) : ι → ℂ) = 1 := by
      have := basis_orth hA.eigenvectorBasis i i
      rw [if_pos rfl] at this
      rw [← this]; rfl
    rw [h1]; simp
  have hks0 : 0 ≤ kyFan2Sq X := by
    unfold kyFan2Sq
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · have := eig_nonneg X ((Fintype.equivOfCardEq (Fintype.card_fin _)) j)
      rwa [eig_E] at this
    · exact le_refl _
  refine ⟨?_, ?_⟩
  · -- attainment
    set F := Finset.univ.filter (fun j : Fin (Fintype.card ι) => (j : ℕ) < 2) with hF
    set E := Fintype.equivOfCardEq (α := Fin (Fintype.card ι)) (β := ι) (Fintype.card_fin _) with hE
    set S := F.map E.toEmbedding with hS
    have hScard : S.card ≤ 2 := by
      rw [hS, Finset.card_map]
      have : F.map Fin.valEmbedding ⊆ Finset.range 2 := by
        intro m hm
        simp only [Finset.mem_map, hF, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply] at hm
        obtain ⟨j, hj, rfl⟩ := hm
        exact Finset.mem_range.mpr hj
      have h2 := Finset.card_le_card this
      rwa [Finset.card_map, Finset.card_range] at h2
    have hsumS : ∑ i ∈ S, ∑ x, ‖(X *ᵥ (w i : ι → ℂ)) x‖ ^ 2 = kyFan2Sq X := by
      rw [hS, Finset.sum_map]
      simp only [Equiv.coe_toEmbedding, hXw, hE, eig_E]
      unfold kyFan2Sq
      rw [hF, Finset.sum_filter]
    set Z0 : Matrix ι ι ℂ := Matrix.of fun x y => ∑ i ∈ S, (X *ᵥ (w i : ι → ℂ)) x *
      star ((w i : ι → ℂ) y) with hZ0
    have hZ0w : ∀ k, Z0 *ᵥ (w k : ι → ℂ) = if k ∈ S then X *ᵥ (w k : ι → ℂ) else 0 := by
      intro k
      funext x
      have : (Z0 *ᵥ (w k : ι → ℂ)) x = ∑ i ∈ S, (X *ᵥ (w i : ι → ℂ)) x *
          cf w i (w k : ι → ℂ) := by
        rw [hZ0, sum_mulVec_basis]
        rfl
      rw [this]
      simp only [basis_orth, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      split_ifs <;> rfl
    have hfrob0 : frobSq Z0 = kyFan2Sq X := by
      rw [← frob_basis Z0 w, ← hsumS]
      simp only [hZ0w]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => k ∈ S)]
      have h1 : ∑ k ∈ Finset.univ.filter (fun k => ¬ k ∈ S),
          ∑ x, ‖(if k ∈ S then X *ᵥ (w k : ι → ℂ) else 0) x‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [if_neg (Finset.mem_filter.mp hk).2]; simp
      rw [h1, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [if_pos hk]
    have hinner0 : hsInner Z0 X = ((kyFan2Sq X : ℝ) : ℂ) := by
      rw [hZ0, hs_sum, ← hsumS]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rcases eq_or_lt_of_le hks0 with h0 | hpos
    · -- `X = 0`
      have hX0 : X = 0 := by
        have hl0 : ∀ i, hA.eigenvalues i = 0 := by
          intro i
          have hn : 0 < Fintype.card ι := Fintype.card_pos
          have hmax : hA.eigenvalues i ≤ hA.eigenvalues₀ ⟨0, hn⟩ := by
            have : hA.eigenvalues i = hA.eigenvalues₀ (E.symm i) := by
              rw [← eig_E X (E.symm i)]; simp [hE]
            rw [this]
            apply hA.eigenvalues₀_antitone
            show (0 : ℕ) ≤ (E.symm i : ℕ)
            omega
          have h0' : hA.eigenvalues₀ ⟨0, hn⟩ ≤ kyFan2Sq X := by
            unfold kyFan2Sq
            have := Finset.single_le_sum (f := fun j : Fin (Fintype.card ι) =>
              if (j : ℕ) < 2 then hA.eigenvalues₀ j else 0)
              (fun j _ => by
                show 0 ≤ (if (j : ℕ) < 2 then hA.eigenvalues₀ j else 0)
                split_ifs
                · have := eig_nonneg X (E j); rwa [hE, eig_E] at this
                · exact le_refl _) (Finset.mem_univ ⟨0, hn⟩)
            simpa using this
          have := eig_nonneg X i
          linarith
        have hf : frobSq X = 0 := by
          rw [← frob_basis X w]
          simp only [hXw, hl0, Finset.sum_const_zero]
        ext x y
        have hxy : ‖X x y‖ ^ 2 = 0 := by
          unfold frobSq at hf
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg
            fun b _ => sq_nonneg ‖X a b‖)).mp hf x (Finset.mem_univ _)
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg ‖X x b‖)).mp h1 y
            (Finset.mem_univ _)
        simpa using hxy
      obtain ⟨i0⟩ := (inferInstance : Nonempty ι)
      refine ⟨Matrix.of fun x y => ∑ j ∈ ({i0} : Finset ι), (fun _ (z : ι) => if z = i0 then (1 : ℂ) else 0) j x *
        star ((fun _ (z : ι) => if z = i0 then (1 : ℂ) else 0) j y), ?_, ?_, ?_⟩
      · exact (rank_sum_le _ _ _).trans (by simp)
      · unfold frobSq
        simp only [Matrix.of_apply, Finset.sum_singleton]
        rw [Finset.sum_eq_single i0 (fun b _ hb => by simp [hb])
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [Finset.sum_eq_single i0 (fun b _ hb => by simp [hb])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp
      · rw [show kyFan2 X = 0 by rw [kyFan2, ← h0, Real.sqrt_zero], hX0]
        simp [hsInner]
    · -- normalize
      set s := Real.sqrt (kyFan2Sq X) with hs
      have hs0 : 0 < s := Real.sqrt_pos.mpr hpos
      have hss : s ^ 2 = kyFan2Sq X := Real.sq_sqrt hks0
      refine ⟨((s⁻¹ : ℝ) : ℂ) • Z0, ?_, ?_, ?_⟩
      · have h1 : ((s⁻¹ : ℝ) : ℂ) • Z0 = (((s⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) * Z0 := by
          rw [Matrix.smul_mul, Matrix.one_mul]
        rw [h1]
        refine (Matrix.rank_mul_le_right _ _).trans ?_
        exact (rank_sum_le _ _ _).trans hScard
      · rw [frob_smul, hfrob0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs0),
          ← hss]
        field_simp
      · have : hsInner (((s⁻¹ : ℝ) : ℂ) • Z0) X = star (((s⁻¹ : ℝ) : ℂ)) * hsInner Z0 X := by
          simp [hsInner, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul]
        rw [this, hinner0, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Complex.norm_real, Real.norm_eq_abs, ← hss]
        rw [show s⁻¹ * s ^ 2 = s by field_simp]
        rw [abs_of_pos hs0]
        rfl
  · -- the upper bound
    rintro r ⟨Z, hZr, hZf, rfl⟩
    set hB := Matrix.isHermitian_conjTranspose_mul_self Z with hhB
    set v := hB.eigenvectorBasis with hv
    set T := Finset.univ.filter (fun i => hB.eigenvalues i ≠ 0) with hT
    have hTcard : T.card ≤ 2 := by
      have h1 : T.card = Fintype.card {i // hB.eigenvalues i ≠ 0} := by
        rw [Fintype.card_subtype]
      rw [h1, ← hB.rank_eq_card_non_zero_eigs, Matrix.rank_conjTranspose_mul_self]
      exact hZr
    have hZv0 : ∀ i, i ∉ T → Z *ᵥ (v i : ι → ℂ) = 0 := by
      intro i hi
      have hz : hB.eigenvalues i = 0 := by
        by_contra h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hn : ∑ x, ‖(Z *ᵥ (v i : ι → ℂ)) x‖ ^ 2 = 0 := by
        rw [normsq_X, hv, hB.mulVec_eigenvectorBasis, hz, zero_smul, dotProduct_zero,
          Complex.zero_re]
      funext x
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg ‖(Z *ᵥ (v i : ι → ℂ)) y‖)).mp
        hn x (Finset.mem_univ _)
      simpa using this
    have hZrep : Z = Matrix.of fun x y => ∑ i ∈ T, (Z *ᵥ (v i : ι → ℂ)) x * star ((v i : ι → ℂ) y) := by
      ext x y
      have h1 : Z x y = ∑ i, (Z *ᵥ (v i : ι → ℂ)) x * star ((v i : ι → ℂ) y) := by
        have : Z x y = ∑ y', Z x y' * (∑ i, (v i : ι → ℂ) y' * star ((v i : ι → ℂ) y)) := by
          simp only [completeness]
          rw [Finset.sum_eq_single y (fun b _ hb => by rw [if_neg hb, mul_zero])
            (fun h => absurd (Finset.mem_univ _) h)]
          rw [if_pos rfl, mul_one]
        rw [this]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y' _ => ?_
        ring
      rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => hB.eigenvalues i ≠ 0)]
      have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ hB.eigenvalues i ≠ 0),
          (Z *ᵥ (v i : ι → ℂ)) x * star ((v i : ι → ℂ) y) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have : i ∉ T := by
          intro hiT
          exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hiT).2
        rw [hZv0 i this]; simp
      rw [h2, add_zero]
      simp [hT]
    have hinner : hsInner Z X = ∑ i ∈ T, star (Z *ᵥ (v i : ι → ℂ)) ⬝ᵥ (X *ᵥ (v i : ι → ℂ)) := by
      have := hs_sum T (fun i => Z *ᵥ (v i : ι → ℂ)) (fun i => (v i : ι → ℂ)) X
      rw [← hZrep] at this
      exact this
    rw [hinner]
    set zn : ι → ℝ := fun i => Real.sqrt (∑ x, ‖(Z *ᵥ (v i : ι → ℂ)) x‖ ^ 2)
    set xn : ι → ℝ := fun i => Real.sqrt (∑ x, ‖(X *ᵥ (v i : ι → ℂ)) x‖ ^ 2)
    have step1 : ‖∑ i ∈ T, star (Z *ᵥ (v i : ι → ℂ)) ⬝ᵥ (X *ᵥ (v i : ι → ℂ))‖ ≤
        ∑ i ∈ T, zn i * xn i :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_dot_le _ _)
    have step2 := Real.sum_mul_le_sqrt_mul_sqrt T zn xn
    have hz2 : ∑ i ∈ T, zn i ^ 2 ≤ 1 := by
      have e : ∀ i, zn i ^ 2 = ∑ x, ‖(Z *ᵥ (v i : ι → ℂ)) x‖ ^ 2 := fun i =>
        Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)
      simp only [e]
      rw [← hZf, ← frob_basis Z v]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => Finset.sum_nonneg fun x _ => sq_nonneg _)
    have hx2 : ∑ i ∈ T, xn i ^ 2 ≤ kyFan2Sq X := by
      have e : ∀ i, xn i ^ 2 = ∑ x, ‖(X *ᵥ (v i : ι → ℂ)) x‖ ^ 2 := fun i =>
        Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)
      simp only [e, normsq_X]
      exact kyfan_family X T hTcard v
    have h3 : Real.sqrt (∑ i ∈ T, zn i ^ 2) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hz2
    have h4 : Real.sqrt (∑ i ∈ T, xn i ^ 2) ≤ kyFan2 X := Real.sqrt_le_sqrt hx2
    have h5 : 0 ≤ Real.sqrt (∑ i ∈ T, xn i ^ 2) := Real.sqrt_nonneg _
    calc _ ≤ ∑ i ∈ T, zn i * xn i := step1
      _ ≤ Real.sqrt (∑ i ∈ T, zn i ^ 2) * Real.sqrt (∑ i ∈ T, xn i ^ 2) := step2
      _ ≤ 1 * kyFan2 X := by
          apply mul_le_mul h3 h4 h5 (by norm_num)
      _ = kyFan2 X := one_mul _

