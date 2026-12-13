-- Prove2me | solution 1 for PrivCapNonAdd.large_example
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-13T18:15:47.331847+00:00
-- url     : https://prove2.me/submissions/4769fad5-46de-4208-824e-a0075bcf0fe9

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel
import Definitions.hex_8e.hex_fc.Def_PrivCapNonAdd_Examples

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

open PrivCapNonAdd

/-! ## General entropy and positivity helpers -/

private lemma negMulLog_mul_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.negMulLog (x * y) = x * Real.negMulLog y + Real.negMulLog x * y := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp
  rcases eq_or_lt_of_le hy with rfl | hy'
  · simp
  simp only [Real.negMulLog, Real.log_mul hx'.ne' hy'.ne']
  ring

private lemma posSemidef_sum {ι α : Type} [Fintype α] [DecidableEq α] (s : Finset ι)
    (f : ι → Matrix α α ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma posSemidef_mul_conjTranspose_self {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α β ℂ) : (A * Aᴴ).PosSemidef := by
  have h : A * Aᴴ = A * (1 : Matrix β β ℂ) * Aᴴ := by simp
  rw [h]
  exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same A

private lemma entropy_submatrix {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (X : Matrix β β ℂ) :
    entropy (X.submatrix e e) = entropy X := by
  let φ : Matrix β β ℂ ≃⋆ₐ[ℝ] Matrix α α ℂ :=
    { toFun := fun M => M.submatrix e e
      invFun := fun M => M.submatrix e.symm e.symm
      left_inv := fun M => by ext i j; simp
      right_inv := fun M => by ext i j; simp
      map_mul' := fun A B => by
        ext i j
        simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        exact (Equiv.sum_comp e fun k => A (e i) k * B k (e j)).symm
      map_add' := fun A B => by ext i j; simp
      map_smul' := fun r M => by ext i j; simp
      map_star' := fun M => by
        ext i j
        simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] }
  have hcont : Continuous φ := φ.toStarAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hcfc : cfc Real.negMulLog (φ X) = φ (cfc Real.negMulLog X) := by
    by_cases hX : IsSelfAdjoint X
    · exact (StarAlgHomClass.map_cfc φ Real.negMulLog X
        Real.continuous_negMulLog.continuousOn hcont hX (hX.map φ)).symm
    · have hφX : ¬ IsSelfAdjoint (φ X) := fun h => hX (by simpa using h.map φ.symm)
      rw [cfc_apply_of_not_predicate X hX, cfc_apply_of_not_predicate (φ X) hφX, map_zero]
  unfold entropy
  change (Matrix.trace (cfc Real.negMulLog (φ X))).re / Real.log 2 =
    (Matrix.trace (cfc Real.negMulLog X)).re / Real.log 2
  rw [hcfc]
  congr 2
  exact Equiv.sum_comp e (fun k => (cfc Real.negMulLog X) k k)

private lemma entropy_conj_unitary {α : Type} [Fintype α] [DecidableEq α]
    (U : Ud α) (X : Matrix α α ℂ) :
    entropy ((U : Matrix α α ℂ) * X * (U : Matrix α α ℂ)ᴴ) = entropy X := by
  have hUUh : (U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hUhU : (U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  let φ : Matrix α α ℂ ≃⋆ₐ[ℝ] Matrix α α ℂ :=
    { toFun := fun M => (U : Matrix α α ℂ) * M * (U : Matrix α α ℂ)ᴴ
      invFun := fun M => (U : Matrix α α ℂ)ᴴ * M * (U : Matrix α α ℂ)
      left_inv := fun M => by
        simp [Matrix.mul_assoc, hUhU]
        rw [← Matrix.mul_assoc, hUhU, Matrix.one_mul]
      right_inv := fun M => by
        simp [Matrix.mul_assoc, hUUh]
        rw [← Matrix.mul_assoc, hUUh, Matrix.one_mul]
      map_mul' := fun A B => by
        calc (U : Matrix α α ℂ) * (A * B) * (U : Matrix α α ℂ)ᴴ
            = (U : Matrix α α ℂ) * A * ((U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ)) * B *
                (U : Matrix α α ℂ)ᴴ := by rw [hUhU]; simp [Matrix.mul_assoc]
          _ = ((U : Matrix α α ℂ) * A * (U : Matrix α α ℂ)ᴴ) *
                ((U : Matrix α α ℂ) * B * (U : Matrix α α ℂ)ᴴ) := by simp [Matrix.mul_assoc]
      map_add' := fun A B => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r M => by simp
      map_star' := fun M => by
        simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc] }
  have hcont : Continuous φ := φ.toStarAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hcfc : cfc Real.negMulLog (φ X) = φ (cfc Real.negMulLog X) := by
    by_cases hX : IsSelfAdjoint X
    · exact (StarAlgHomClass.map_cfc φ Real.negMulLog X
        Real.continuous_negMulLog.continuousOn hcont hX (hX.map φ)).symm
    · have hφX : ¬ IsSelfAdjoint (φ X) := fun h => hX (by simpa using h.map φ.symm)
      rw [cfc_apply_of_not_predicate X hX, cfc_apply_of_not_predicate (φ X) hφX, map_zero]
  unfold entropy
  change (Matrix.trace (cfc Real.negMulLog (φ X))).re / Real.log 2 =
    (Matrix.trace (cfc Real.negMulLog X)).re / Real.log 2
  rw [hcfc]
  congr 2
  show Matrix.trace ((U : Matrix α α ℂ) * cfc Real.negMulLog X * (U : Matrix α α ℂ)ᴴ) =
    Matrix.trace (cfc Real.negMulLog X)
  rw [Matrix.trace_mul_cycle, hUhU, Matrix.one_mul]

private lemma entropy_hermitian_eq_shannon {α : Type} [Fintype α] [DecidableEq α]
    {X : Matrix α α ℂ} (hX : X.IsHermitian) :
    entropy X = shannon hX.eigenvalues := by
  unfold entropy shannon
  have hUhU : (hX.eigenvectorUnitary : Matrix α α ℂ)ᴴ * (hX.eigenvectorUnitary : Matrix α α ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hX.eigenvectorUnitary.2
  rw [hX.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Matrix.star_eq_conjTranspose, hUhU, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag]

private lemma entropy_diagonal_real {α : Type} [Fintype α] [DecidableEq α] (d : α → ℝ) :
    entropy (Matrix.diagonal fun i => (d i : ℂ)) = shannon d := by
  let D : Matrix α α ℂ := Matrix.diagonal fun i => (d i : ℂ)
  have hD : D.IsHermitian := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D]
    · simp [D, Matrix.conjTranspose_apply, h, Ne.symm h]
  rw [entropy_hermitian_eq_shannon hD]
  unfold shannon
  congr 1
  have hcp1 : D.charpoly = ∏ i : α, (Polynomial.X - Polynomial.C (d i : ℂ)) :=
    Matrix.charpoly_diagonal _
  have hcp2 : D.charpoly = ∏ i : α, (Polynomial.X - Polynomial.C (hD.eigenvalues i : ℂ)) := by
    have h1 := hD.charpoly_cfc_eq id
    have hcfc : cfc (id : ℝ → ℝ) D = D := cfc_id ℝ D (ha := hD)
    rw [hcfc] at h1
    simpa using h1
  have hroots : (∏ i : α, (Polynomial.X - Polynomial.C (hD.eigenvalues i : ℂ))).roots =
      (∏ i : α, (Polynomial.X - Polynomial.C (d i : ℂ))).roots := by
    rw [← hcp2, hcp1]
  have hne1 : (∏ i : α, (Polynomial.X - Polynomial.C (hD.eigenvalues i : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  have hne2 : (∏ i : α, (Polynomial.X - Polynomial.C (d i : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_prod _ _ hne1, Polynomial.roots_prod _ _ hne2] at hroots
  have hbind : ∀ g : α → ℂ,
      (Finset.univ.val.bind fun i => (Polynomial.X - Polynomial.C (g i)).roots) =
      Finset.univ.val.map g := fun g => by
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rw [hbind, hbind] at hroots
  have hms : Multiset.map hD.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
    have hre := congr_arg (Multiset.map Complex.re) hroots
    simpa only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] using hre
  have hsum := congr_arg (fun m => (Multiset.map Real.negMulLog m).sum) hms
  simpa only [Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def] using hsum

private lemma entropy_blockDiag {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (B : ι → Matrix α α ℂ) (hB : ∀ i, (B i).IsHermitian) :
    entropy (fun (p q : ι × α) => if p.1 = q.1 then B p.1 p.2 q.2 else 0) =
      ∑ i, entropy (B i) := by
  let U : Matrix (ι × α) (ι × α) ℂ :=
    fun p q => if p.1 = q.1 then ((hB p.1).eigenvectorUnitary : Matrix α α ℂ) p.2 q.2 else 0
  have hU_mem : U ∈ Matrix.unitaryGroup (ι × α) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨i, a⟩ ⟨j, b⟩
    change ∑ p : ι × α, U (i, a) p * star (U (j, b) p) = (1 : Matrix (ι × α) (ι × α) ℂ) (i, a) (j, b)
    rw [Fintype.sum_prod_type]
    simp only [U, Matrix.one_apply, Prod.mk.injEq]
    by_cases hij : i = j
    · subst hij
      simp only [true_and]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        have := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp (hB i).eigenvectorUnitary.2) a) b
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
      · intro k _ hk; refine Finset.sum_eq_zero fun c _ => by simp [Ne.symm hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [hij, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases hik : i = k
      · subst hik; simp [Ne.symm hij]
      · simp [hik]
  let U' : Ud (ι × α) := ⟨U, hU_mem⟩
  let D : Matrix (ι × α) (ι × α) ℂ :=
    Matrix.diagonal fun p : ι × α => ((hB p.1).eigenvalues p.2 : ℂ)
  let M : Matrix (ι × α) (ι × α) ℂ := fun p q => if p.1 = q.1 then B p.1 p.2 q.2 else 0
  have hdiag : M = (U' : Matrix _ _ ℂ) * D * (U' : Matrix _ _ ℂ)ᴴ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    change (if i = j then B i a b else 0) =
      ∑ p : ι × α, (∑ q : ι × α, U (i, a) q * D q p) * star (U (j, b) p)
    rw [Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hspec := congr_fun (congr_fun (hB i).spectral_theorem a) b
      simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] at hspec
      rw [hspec, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun c _ => ?_
        simp only [U, ↓reduceIte]
        congr 1
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun d _ => by simp [D, Matrix.diagonal_apply]
        · intro k _ hk; refine Finset.sum_eq_zero fun d _ => by simp [Ne.symm hk]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro k _ hk; refine Finset.sum_eq_zero fun c _ => by simp [U, Ne.symm hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [hij, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases hjk : j = k
      · subst hjk
        have hsum0 : ∑ q : ι × α, U (i, a) q * D q (j, c) = 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun d _ => ?_
          by_cases hik' : i = k'
          · subst hik'; simp [U, D, hij]
          · simp [U, hik']
        rw [hsum0, zero_mul]
      · simp [U, hjk]
  change entropy M = ∑ i, entropy (B i)
  rw [hdiag, entropy_conj_unitary U' D, entropy_diagonal_real]
  unfold shannon
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entropy_hermitian_eq_shannon (hB i)]
  rfl

private lemma entropy_smul_pos {α : Type} [Fintype α] [DecidableEq α]
    {X : Matrix α α ℂ} (hX : X.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    entropy ((c : ℂ) • X) = c * entropy X + (Real.negMulLog c / Real.log 2) * (Matrix.trace X).re := by
  have hH := hX.isHermitian
  have hU : (c : ℂ) • X = (hH.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i => ((c * hH.eigenvalues i : ℝ) : ℂ)) *
      (hH.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
    have hspec : X = (hH.eigenvectorUnitary : Matrix α α ℂ) *
        Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
        (hH.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hH.spectral_theorem
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [hU, entropy_conj_unitary, entropy_diagonal_real, entropy_hermitian_eq_shannon hH]
  unfold shannon
  have htr : (Matrix.trace X).re = ∑ i, hH.eigenvalues i := by
    rw [hH.trace_eq_sum_eigenvalues]; simp
  rw [htr]
  have hsum : ∑ i, Real.negMulLog (c * hH.eigenvalues i) =
      c * ∑ i, Real.negMulLog (hH.eigenvalues i) + Real.negMulLog c * ∑ i, hH.eigenvalues i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => negMulLog_mul_nonneg hc (hX.eigenvalues_nonneg i)
  rw [hsum]
  ring

private lemma entropy_bounds_of_density {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : IsDensity ρ) :
    0 ≤ entropy ρ ∧ entropy ρ ≤ Real.logb 2 (Fintype.card α) := by
  have hH := hρ.1.isHermitian
  rw [entropy_hermitian_eq_shannon hH]
  unfold shannon
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : ∑ i : α, hH.eigenvalues i = 1 := by
    have := congr_arg Complex.re hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at this
    simpa using this.symm
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := hρ.1.eigenvalues_nonneg
  have hle1 : ∀ i, hH.eigenvalues i ≤ 1 := fun i => by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  constructor
  · apply div_nonneg _ hlog2.le
    refine Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (hnn i) (hle1 i)
  · have hcard_pos : 0 < Fintype.card α := by
      by_contra h
      have : Fintype.card α = 0 := Nat.eq_zero_of_not_pos h
      have : IsEmpty α := Fintype.card_eq_zero_iff.mp this
      simp at hsum
    have hN : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr hcard_pos
    have hjensen := Real.concaveOn_negMulLog.le_map_sum
      (t := Finset.univ)
      (w := fun _ : α => (Fintype.card α : ℝ)⁻¹)
      (p := hH.eigenvalues)
      (fun _ _ => inv_nonneg.mpr hN.le)
      (by simp [hN.ne'])
      (fun i _ => hnn i)
    simp only [smul_eq_mul, ← Finset.mul_sum, hsum, mul_one] at hjensen
    have hmul : ∑ i : α, Real.negMulLog (hH.eigenvalues i) ≤ Real.log (Fintype.card α) := by
      have h1 := mul_le_mul_of_nonneg_left hjensen hN.le
      rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at h1
      have hrhs : (Fintype.card α : ℝ) * Real.negMulLog ((Fintype.card α : ℝ)⁻¹) =
          Real.log (Fintype.card α) := by
        simp only [Real.negMulLog, Real.log_inv]
        field_simp [hN.ne']
      linarith
    rw [Real.logb]
    exact div_le_div_of_nonneg_right hmul hlog2.le

private lemma entropy_rankOne {α : Type} [Fintype α] [DecidableEq α] (v : α → ℂ) :
    entropy (vecMulVec v (star v)) =
      Real.negMulLog (Matrix.trace (vecMulVec v (star v))).re / Real.log 2 := by
  let X := vecMulVec v (star v)
  have hX : X.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  have hH := hX.isHermitian
  have htr : (Matrix.trace X).re = ∑ i, ‖v i‖ ^ 2 := by
    simp only [X, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.star_def, Complex.mul_conj, ← Complex.sq_norm]
    norm_cast
  by_cases hv0 : ∑ i, ‖v i‖ ^ 2 = 0
  · have hvz : ∀ i, v i = 0 := fun i => by
      have hle : ‖v i‖ ^ 2 ≤ 0 := by
        rw [← hv0]
        exact Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)
      have h0 : ‖v i‖ = 0 := by nlinarith
      exact norm_eq_zero.mp h0
    have hX0 : X = 0 := by ext i j; simp [X, vecMulVec, hvz]
    rw [show vecMulVec v (star v) = X from rfl, hX0]
    unfold entropy
    simp
  · -- Nonzero rank-1 matrix: A = col v, A * Aᴴ = X, Aᴴ * A = 1×1 matrix [[∑ ‖v i‖²]]
    -- Even simpler: compute eigenvalues via charpoly or Gram matrix!
    -- Wait: X has eigenvalue t = ∑ ‖v i‖² (eigenvector v) and (|α|-1) zero eigenvalues!
    -- Prove directly via charpoly = (X - t) * X^{|α|-1} or directly via `v / ‖v‖`!
    let t : ℝ := ∑ i, ‖v i‖ ^ 2
    have ht_pos : 0 < t := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hv0)
    -- Use `hH.eigenvalues`: show exactly one eigenvalue equals `t` and all others are `0`!
    -- Actually, show `X * X = (t : ℂ) • X`!
    have hX2 : X * X = (t : ℂ) • X := by
      ext i j
      simp only [X, Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
        smul_eq_mul]
      have htC : (t : ℂ) = ∑ k, star (v k) * v k := by
        simp only [t, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, ← Complex.sq_norm]
      rw [htC, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    -- Therefore every eigenvalue λ satisfies λ² = t * λ, so λ = 0 or λ = t!
    have heig_dich : ∀ i, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = t := fun i => by
      have hev := hH.mulVec_eigenvectorBasis i
      have h1 : (X * X) *ᵥ (hH.eigenvectorBasis i).ofLp =
          ((hH.eigenvalues i : ℂ) * (hH.eigenvalues i : ℂ)) • (hH.eigenvectorBasis i).ofLp := by
        rw [← Matrix.mulVec_mulVec]
        have hev' : X *ᵥ (hH.eigenvectorBasis i).ofLp = (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i).ofLp := by
          simpa [RCLike.ofReal_eq_complex_ofReal] using hev
        rw [hev', Matrix.mulVec_smul, hev', smul_smul]
      have h2 : (X * X) *ᵥ (hH.eigenvectorBasis i).ofLp =
          ((t : ℂ) * (hH.eigenvalues i : ℂ)) • (hH.eigenvectorBasis i).ofLp := by
        rw [hX2, Matrix.smul_mulVec]
        have hev' : X *ᵥ (hH.eigenvectorBasis i).ofLp = (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i).ofLp := by
          simpa [RCLike.ofReal_eq_complex_ofReal] using hev
        rw [hev', smul_smul]
      have hne : (hH.eigenvectorBasis i).ofLp ≠ 0 := by
        intro hc
        have hnorm := hH.eigenvectorBasis.orthonormal.1 i
        have h0 : hH.eigenvectorBasis i = 0 := by ext x; exact congr_fun hc x
        rw [h0, norm_zero] at hnorm
        norm_num at hnorm
      have hsub : (((hH.eigenvalues i : ℂ) * (hH.eigenvalues i : ℂ) -
          (t : ℂ) * (hH.eigenvalues i : ℂ)) • (hH.eigenvectorBasis i).ofLp) = 0 := by
        rw [sub_smul, ← h1, ← h2, sub_self]
      have heqC : (hH.eigenvalues i : ℂ) * (hH.eigenvalues i : ℂ) -
          (t : ℂ) * (hH.eigenvalues i : ℂ) = 0 := (smul_eq_zero.mp hsub).resolve_right hne
      have heqR : hH.eigenvalues i * (hH.eigenvalues i - t) = 0 := by
        have : ((hH.eigenvalues i * (hH.eigenvalues i - t) : ℝ) : ℂ) = 0 := by
          push_cast; linear_combination heqC
        exact Complex.ofReal_injective this
      rcases mul_eq_zero.mp heqR with h0 | ht'
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp ht')
    have hsum_eig : ∑ i, hH.eigenvalues i = t := by
      have := congr_arg Complex.re hH.trace_eq_sum_eigenvalues
      rw [htr] at this
      simpa using this.symm
    let S := Finset.univ.filter fun i => hH.eigenvalues i = t
    have hcard : S.card = 1 := by
      have hsumS : ∑ i, hH.eigenvalues i = (S.card : ℝ) * t := by
        calc ∑ i, hH.eigenvalues i
            = ∑ i ∈ S, hH.eigenvalues i + ∑ i ∈ Finset.univ \ S, hH.eigenvalues i := by
              rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
          _ = ∑ _i ∈ S, t + ∑ _i ∈ Finset.univ \ S, (0 : ℝ) := by
              congr 1
              · refine Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
              · refine Finset.sum_congr rfl fun i hi => ?_
                have hnot : hH.eigenvalues i ≠ t := by
                  intro hc
                  exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩)
                exact (heig_dich i).resolve_right hnot
          _ = (S.card : ℝ) * t := by simp
      have h1 : (S.card : ℝ) * t = 1 * t := by linarith
      have h2 : (S.card : ℝ) = 1 := mul_right_cancel₀ ht_pos.ne' h1
      exact_mod_cast h2
    rw [show vecMulVec v (star v) = X from rfl, entropy_hermitian_eq_shannon hH, htr]
    unfold shannon
    congr 1
    calc ∑ i, Real.negMulLog (hH.eigenvalues i)
        = ∑ i ∈ S, Real.negMulLog (hH.eigenvalues i) +
            ∑ i ∈ Finset.univ \ S, Real.negMulLog (hH.eigenvalues i) := by
          rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
      _ = ∑ _i ∈ S, Real.negMulLog t + ∑ _i ∈ Finset.univ \ S, (0 : ℝ) := by
          congr 1
          · refine Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hnot : hH.eigenvalues i ≠ t := by
              intro hc
              exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩)
            rw [(heig_dich i).resolve_right hnot, Real.negMulLog_zero]
      _ = Real.negMulLog t := by simp [hcard]

private lemma cfc_sqrt_isHermitian {α : Type} [Fintype α] [DecidableEq α]
    (X : Matrix α α ℂ) : (cfc Real.sqrt X).IsHermitian :=
  cfc_predicate Real.sqrt X

private lemma cfc_sqrt_mul_self {α : Type} [Fintype α] [DecidableEq α]
    {X : Matrix α α ℂ} (hX : X.PosSemidef) :
    cfc Real.sqrt X * cfc Real.sqrt X = X := by
  have hH := hX.isHermitian
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, ← map_mul, Matrix.diagonal_mul_diagonal]
  conv_rhs => rw [hH.spectral_theorem]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq, Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
    norm_cast
    exact Real.mul_self_sqrt (hX.eigenvalues_nonneg i)
  · simp [Matrix.diagonal_apply_ne, h]

private lemma posSemidef_eq_zero_of_trace_eq_zero {α : Type} [Fintype α] [DecidableEq α]
    {X : Matrix α α ℂ} (hX : X.PosSemidef) (htr : (Matrix.trace X).re = 0) : X = 0 := by
  have hH := hX.isHermitian
  have hsum : ∑ i, hH.eigenvalues i = 0 := by
    have := congr_arg Complex.re hH.trace_eq_sum_eigenvalues
    rw [htr] at this
    simpa using this.symm
  have hall : ∀ i, hH.eigenvalues i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hX.eigenvalues_nonneg j).mp hsum i (Finset.mem_univ i)
  rw [hH.spectral_theorem]
  have hD : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) = (0 : Matrix α α ℂ) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hall]
    · simp [h]
  rw [hD, map_zero]

/-! ## Structure of `mpChannel B` -/

private lemma mpChannel_out_apply {d n : ℕ} (hn : 1 ≤ n) (B : Fin n → Ud (Fin d))
    (ρ : Matrix (Fin d) (Fin d) ℂ) (i i' : Fin d) (ν ν' : Fin n) :
    channelOf (krausIso (mpKraus B)) ρ (i, ν) (i', ν') =
      if i = i' ∧ ν = ν' then
        ((n : ℂ))⁻¹ * ((B ν : Matrix (Fin d) (Fin d) ℂ)ᴴ * ρ * (B ν : Matrix (Fin d) (Fin d) ℂ)) i i
      else 0 := by
  have hsqrtn : (((Real.sqrt n : ℝ) : ℂ)⁻¹) * star (((Real.sqrt n : ℝ) : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
    have : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
      norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg n)
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]
    rw [← mul_inv, this]
  simp only [channelOf, ptrace2, krausIso, mpKraus, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ν]
  · rw [Finset.sum_eq_single i]
    · by_cases h : i = i' ∧ ν = ν'
      · rcases h with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, star_mul, star_star]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        trans ∑ x : Fin d, (n : ℂ)⁻¹ * ((star ((B ν : Matrix _ _ ℂ) x i) * ρ x y) * (B ν : Matrix _ _ ℂ) y i)
        · refine Finset.sum_congr rfl fun x _ => ?_
          calc ((Real.sqrt n : ℂ)⁻¹ * star ((B ν : Matrix _ _ ℂ) x i)) * ρ x y *
                ((B ν : Matrix _ _ ℂ) y i * star ((Real.sqrt n : ℂ)⁻¹))
              = (((Real.sqrt n : ℂ)⁻¹) * star ((Real.sqrt n : ℂ)⁻¹)) *
                  ((star ((B ν : Matrix _ _ ℂ) x i) * ρ x y) * (B ν : Matrix _ _ ℂ) y i) := by ring
            _ = _ := by rw [hsqrtn]
        · rw [← Finset.mul_sum, ← Finset.sum_mul]
      · simp only [h, ↓reduceIte]
        have hnot : ¬ (i' = i ∧ ν' = ν) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
        simp [hnot]
    · intro k _ hk; refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro μ _ hμ; refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun y _ => by
      simp [Ne.symm hμ]
  · intro hν; exact absurd (Finset.mem_univ ν) hν

private lemma isIsometry_mpKraus {d n : ℕ} (hn : 1 ≤ n) (B : Fin n → Ud (Fin d)) :
    IsIsometry (krausIso (mpKraus B)) := by
  have hsqrtn : star (((Real.sqrt n : ℝ) : ℂ)⁻¹) * (((Real.sqrt n : ℝ) : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
    have : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
      norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg n)
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]
    rw [← mul_inv, this]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, krausIso, mpKraus, Matrix.one_apply,
    Fintype.sum_prod_type]
  have hinner : ∀ i ν,
      ∑ μ : Fin n, ∑ k : Fin d,
        star (if i = k ∧ ν = μ then ((Real.sqrt n : ℂ)⁻¹) * star ((B μ : Matrix _ _ ℂ) x k) else 0) *
        (if i = k ∧ ν = μ then ((Real.sqrt n : ℂ)⁻¹) * star ((B μ : Matrix _ _ ℂ) y k) else 0) =
      (n : ℂ)⁻¹ * ((B ν : Matrix _ _ ℂ) x i * star ((B ν : Matrix _ _ ℂ) y i)) := fun i ν => by
    rw [Finset.sum_eq_single ν]
    · rw [Finset.sum_eq_single i]
      · simp only [and_self, ↓reduceIte, star_mul, star_star]
        calc (B ν : Matrix _ _ ℂ) x i * star ((Real.sqrt n : ℂ)⁻¹) *
              ((Real.sqrt n : ℂ)⁻¹ * star ((B ν : Matrix _ _ ℂ) y i))
            = (star ((Real.sqrt n : ℂ)⁻¹) * (Real.sqrt n : ℂ)⁻¹) *
                ((B ν : Matrix _ _ ℂ) x i * star ((B ν : Matrix _ _ ℂ) y i)) := by ring
          _ = _ := by rw [hsqrtn]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro μ _ hμ; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hμ]
    · intro hν; exact absurd (Finset.mem_univ ν) hν
  simp_rw [hinner, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hν : ∀ ν : Fin n, ∑ i : Fin d, (B ν : Matrix _ _ ℂ) x i * star ((B ν : Matrix _ _ ℂ) y i) =
      if x = y then 1 else 0 := fun ν => by
    have := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp (B ν).2) x) y
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  simp_rw [hν]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hxy : x = y <;> simp [hxy, hn0]

private lemma mpChannel_out_entropy {d n : ℕ} (hn : 1 ≤ n) (B : Fin n → Ud (Fin d))
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensity ρ) :
    entropy (channelOf (krausIso (mpKraus B)) ρ) =
      (1 / (n : ℝ)) * ∑ ν, basisEntropy (B ν) ρ + Real.logb 2 n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let q : Fin n → Fin d → ℝ := fun ν i =>
    (((B ν : Matrix (Fin d) (Fin d) ℂ)ᴴ * ρ * (B ν : Matrix (Fin d) (Fin d) ℂ)) i i).re
  have hq_nonneg : ∀ ν i, 0 ≤ q ν i := fun ν i => by
    have hpsd := hρ.1.mul_mul_conjTranspose_same (B ν : Matrix (Fin d) (Fin d) ℂ)ᴴ
    have hdiag := hpsd.diag_nonneg (i := i)
    have hle : 0 ≤ q ν i ∧ 0 = (((B ν : Matrix (Fin d) (Fin d) ℂ)ᴴ * ρ *
        (B ν : Matrix (Fin d) (Fin d) ℂ)) i i).im := by
      simpa [q, Matrix.conjTranspose_conjTranspose, Complex.le_def] using hdiag
    exact hle.1
  have hq_sum : ∀ ν, ∑ i : Fin d, q ν i = 1 := fun ν => by
    have hBBh : (B ν : Matrix (Fin d) (Fin d) ℂ) * (B ν : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (B ν).2
    have htr : Matrix.trace ((B ν : Matrix (Fin d) (Fin d) ℂ)ᴴ * ρ *
        (B ν : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
      rw [Matrix.trace_mul_cycle, hBBh, Matrix.one_mul, hρ.2]
    have := congr_arg Complex.re htr
    simpa [q, Matrix.trace, Matrix.diag, Complex.re_sum] using this
  have hdiag : channelOf (krausIso (mpKraus B)) ρ =
      Matrix.diagonal fun p : Fin d × Fin n => (((n : ℝ)⁻¹ * q p.2 p.1 : ℝ) : ℂ) := by
    ext ⟨i, ν⟩ ⟨i', ν'⟩
    rw [mpChannel_out_apply hn B ρ i i' ν ν']
    simp only [Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases h : i = i' ∧ ν = ν'
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
      congr 1
      have hH := (hρ.1.mul_mul_conjTranspose_same (B ν : Matrix (Fin d) (Fin d) ℂ)ᴴ).isHermitian
      have him : (((B ν : Matrix (Fin d) (Fin d) ℂ)ᴴ * ρ *
          (B ν : Matrix (Fin d) (Fin d) ℂ)) i i).im = 0 := by
        have h1 := congr_arg Complex.im (congr_fun (congr_fun hH i) i)
        simp only [Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose, Complex.star_def,
          Complex.conj_im] at h1
        linarith
      apply Complex.ext
      · simp [q]
      · simp only [Complex.ofReal_im]; exact him
    · simp [h]
  rw [hdiag, entropy_diagonal_real]
  unfold basisEntropy shannon Real.logb
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hstep : ∀ ν : Fin n, ∑ i : Fin d, Real.negMulLog ((n : ℝ)⁻¹ * q ν i) =
      (n : ℝ)⁻¹ * ∑ i : Fin d, Real.negMulLog (q ν i) + Real.negMulLog (n : ℝ)⁻¹ := fun ν => by
    calc ∑ i : Fin d, Real.negMulLog ((n : ℝ)⁻¹ * q ν i)
        = ∑ i : Fin d, ((n : ℝ)⁻¹ * Real.negMulLog (q ν i) + Real.negMulLog (n : ℝ)⁻¹ * q ν i) :=
          Finset.sum_congr rfl fun i _ => negMulLog_mul_nonneg (inv_nonneg.mpr hn_pos.le) (hq_nonneg ν i)
      _ = (n : ℝ)⁻¹ * ∑ i : Fin d, Real.negMulLog (q ν i) +
            Real.negMulLog (n : ℝ)⁻¹ * ∑ i : Fin d, q ν i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [hq_sum ν, mul_one]
  simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hlog : (n : ℝ) * Real.negMulLog (n : ℝ)⁻¹ = Real.log n := by
    simp only [Real.negMulLog, Real.log_inv]
    field_simp [hn_pos.ne']
  rw [hlog]
  change ((n : ℝ)⁻¹ * ∑ ν : Fin n, ∑ i : Fin d, Real.negMulLog (q ν i) + Real.log n) / Real.log 2 =
    1 / (n : ℝ) * (∑ ν : Fin n, (∑ i : Fin d, Real.negMulLog (q ν i)) / Real.log 2) +
      Real.log n / Real.log 2
  rw [← Finset.sum_div]
  ring

/-! ## Additivity of Holevo capacity for `mpChannel B` (Shor's classical-output proof) -/

private lemma isDensity_channelOf {a b e : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a ℂ) (hV : IsIsometry V) {ρ : Matrix a a ℂ} (hρ : IsDensity ρ) :
    IsDensity (channelOf V ρ) := by
  constructor
  · let M : e → Matrix b a ℂ := fun ε b1 x => V (b1, ε) x
    have hsum : channelOf V ρ = ∑ ε : e, M ε * ρ * (M ε)ᴴ := by
      ext b1 b2
      simp only [channelOf, ptrace2, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rfl
    rw [hsum]
    exact posSemidef_sum _ _ fun ε _ => hρ.1.mul_mul_conjTranspose_same _
  · have h1 : Matrix.trace (channelOf V ρ) = Matrix.trace (V * ρ * Vᴴ) := by
      simp [channelOf, ptrace2, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
    rw [h1, Matrix.trace_mul_cycle, hV, Matrix.one_mul, hρ.2]

private lemma isDensity_ensemble_avg {a : Type} [Fintype a] [DecidableEq a] {n : ℕ}
    {p : Fin n → ℝ} {ρ : Fin n → Matrix a a ℂ} (he : IsEnsemble p ρ) :
    IsDensity (∑ i, (p i : ℂ) • ρ i) := by
  constructor
  · exact posSemidef_sum _ _ fun i _ =>
      (he.2.2 i).1.smul (a := (p i : ℂ)) (by exact_mod_cast he.1 i)
  · rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, (he.2.2 _).2, smul_eq_mul, mul_one]
    exact_mod_cast he.2.1

private lemma isIsometry_isoPi {k : ℕ} {a b e : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    {V : Fin k → Matrix (b × e) a ℂ} (hV : ∀ i, IsIsometry (V i)) :
    IsIsometry (isoPi V) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isoPi, Matrix.one_apply,
    Fintype.sum_prod_type]
  have hprod : ∑ p : Fin k → b, ∑ q : Fin k → e,
      star (∏ i, V i (p i, q i) (x i)) * (∏ i, V i (p i, q i) (y i)) =
      ∏ i : Fin k, ∑ p : b, ∑ q : e, star (V i (p, q) (x i)) * V i (p, q) (y i) := by
    have h1 : ∀ (p : Fin k → b) (q : Fin k → e),
        star (∏ i, V i (p i, q i) (x i)) * (∏ i, V i (p i, q i) (y i)) =
        ∏ i, (star (V i (p i, q i) (x i)) * V i (p i, q i) (y i)) := fun p q => by
      rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [h1]
    rw [← Fintype.sum_prod_type']
    let e_pi : ((Fin k → b) × (Fin k → e)) ≃ (Fin k → b × e) :=
      { toFun := fun pq i => (pq.1 i, pq.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e_pi.symm]
    simp only [e_pi, Equiv.coe_fn_symm_mk]
    rw [(Fintype.prod_sum fun i (p : b × e) => star (V i p (x i)) * V i p (y i)).symm]
    refine Finset.prod_congr rfl fun i _ => Fintype.sum_prod_type _
  rw [hprod]
  have hi : ∀ i : Fin k, ∑ p : b, ∑ q : e, star (V i (p, q) (x i)) * V i (p, q) (y i) =
      if x i = y i then 1 else 0 := fun i => by
    have := congr_fun (congr_fun (hV i) (x i)) (y i)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type] using this
  simp_rw [hi]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i, x i ≠ y i := by
      by_contra h; push_neg at h; exact hxy (funext h)
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])

private lemma chi_ofIso_bddAbove {a b e : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a ℂ) (hV : IsIsometry V) :
    BddAbove {v : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → Matrix a a ℂ),
      IsEnsemble p ρ ∧ v = (LChannel.ofIso V).holevo p ρ} := by
  refine ⟨Real.logb 2 (Fintype.card b), ?_⟩
  rintro v ⟨m, p, ρ, he, rfl⟩
  conv_lhs => unfold LChannel.holevo LChannel.ofIso LChannel.out; simp only [integral_dirac]
  unfold holevoOp
  have h1 := (entropy_bounds_of_density (isDensity_channelOf V hV (isDensity_ensemble_avg he))).2
  have h2 : 0 ≤ ∑ i, p i * entropy (channelOf V (ρ i)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (he.1 i)
      (entropy_bounds_of_density (isDensity_channelOf V hV (he.2.2 i))).1
  linarith

private lemma chi_mpChannel_tensor_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (B : Fin n → Ud (Fin d)) {a2 b2 e2 : Type}
    [Fintype a2] [DecidableEq a2] [Fintype b2] [DecidableEq b2] [Fintype e2] [DecidableEq e2]
    [Nonempty a2] (V2 : Matrix (b2 × e2) a2 ℂ) (hV2 : IsIsometry V2) :
    (LChannel.ofIso (isoTensor (krausIso (mpKraus B)) V2)).chi ≤
      (mpChannel B).chi + (LChannel.ofIso V2).chi := by
  let V1 := krausIso (mpKraus B)
  have hV1 : IsIsometry V1 := isIsometry_mpKraus hn B
  have hsqrtn : (((Real.sqrt n : ℝ) : ℂ)⁻¹) * star (((Real.sqrt n : ℝ) : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
    have : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
      norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg n)
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]
    rw [← mul_inv, this]
  -- For any state ρ on Fin d × a2 and outcome y = (i, ν) ∈ Fin d × Fin n,
  -- define the post-measurement unnormalized state σ y = L y * ρ * (L y)ᴴ on a2
  let L : (Fin d × Fin n) → Matrix a2 (Fin d × a2) ℂ := fun y x p =>
    if x = p.2 then ((Real.sqrt n : ℝ) : ℂ)⁻¹ * star ((B y.2 : Matrix (Fin d) (Fin d) ℂ) p.1 y.1)
    else 0
  have hOut_bd : ∀ (ρ : Matrix (Fin d × a2) (Fin d × a2) ℂ) (y1 y2 : Fin d × Fin n) (x1 x2 : b2),
      channelOf (isoTensor V1 V2) ρ (y1, x1) (y2, x2) =
      if y1 = y2 then channelOf V2 (L y1 * ρ * (L y1)ᴴ) x1 x2 else 0 := by
    intro ρ ⟨i1, ν1⟩ ⟨i2, ν2⟩ x1 x2
    simp only [channelOf, ptrace2, isoTensor, V1, krausIso, mpKraus, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, Prod.mk.injEq]
    rw [Finset.sum_eq_single ν1]
    · rw [Finset.sum_eq_single i1]
      · by_cases h : i1 = i2 ∧ ν1 = ν2
        · rcases h with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte, L]
          refine Finset.sum_congr rfl fun ε _ => ?_
          -- Directly expand both sides cleanly!
          have hRHS : (∑ a2' : a2, (∑ a2'' : a2, V2 (x1, ε) a2'' *
              (∑ a1' : Fin d, ∑ a2''' : a2,
                (∑ a1 : Fin d, ∑ a2'''' : a2,
                  (if a2'' = a2'''' then ((Real.sqrt n : ℝ) : ℂ)⁻¹ * star ((B ν1 : Matrix _ _ ℂ) a1 i1) else 0) *
                    ρ (a1, a2'''') (a1', a2''')) *
                star (if a2' = a2''' then ((Real.sqrt n : ℝ) : ℂ)⁻¹ * star ((B ν1 : Matrix _ _ ℂ) a1' i1) else 0))) *
              star (V2 (x2, ε) a2')) =
            ∑ a1' : Fin d, ∑ a2' : a2,
              (∑ a1 : Fin d, ∑ a2'' : a2,
                (((Real.sqrt n : ℝ) : ℂ)⁻¹ * star ((B ν1 : Matrix _ _ ℂ) a1 i1) * V2 (x1, ε) a2'') *
                  ρ (a1, a2'') (a1', a2')) *
              star (((Real.sqrt n : ℝ) : ℂ)⁻¹ * star ((B ν1 : Matrix _ _ ℂ) a1' i1) * V2 (x2, ε) a2') := by
            have hblock : ∀ a2'' a2' : a2,
                (∑ a1' : Fin d, ∑ a2''' : a2,
                  (∑ a1 : Fin d, ∑ a2'''' : a2,
                    (if a2'' = a2'''' then ((Real.sqrt n : ℝ) : ℂ)⁻¹ * star ((B ν1 : Matrix _ _ ℂ) a1 i1) else 0) *
                      ρ (a1, a2'''') (a1', a2''')) *
                  star (if a2' = a2''' then ((Real.sqrt n : ℝ) : ℂ)⁻¹ * star ((B ν1 : Matrix _ _ ℂ) a1' i1) else 0)) =
                ∑ a1' : Fin d, ∑ a1 : Fin d,
                  (((Real.sqrt n : ℝ) : ℂ)⁻¹ * star ((B ν1 : Matrix _ _ ℂ) a1 i1)) * ρ (a1, a2'') (a1', a2') *
                    star (((Real.sqrt n : ℝ) : ℂ)⁻¹ * star ((B ν1 : Matrix _ _ ℂ) a1' i1)) := fun a2'' a2' => by
              refine Finset.sum_congr rfl fun a1' _ => ?_
              rw [Finset.sum_eq_single a2']
              · simp only [↓reduceIte]
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a1 _ => ?_
                rw [Finset.sum_eq_single a2'']
                · simp
                · intro a2'''' _ hne; simp [Ne.symm hne]
                · intro hmem; exact absurd (Finset.mem_univ a2'') hmem
              · intro a2''' _ hne; simp [Ne.symm hne]
              · intro hmem; exact absurd (Finset.mem_univ a2') hmem
            simp_rw [hblock]
            simp only [Finset.mul_sum, Finset.sum_mul, star_mul]
            trans ∑ a2' : a2, ∑ a1' : Fin d, ∑ a2'' : a2, ∑ a1 : Fin d,
                (((Real.sqrt n : ℝ) : ℂ)⁻¹ * star ((B ν1 : Matrix _ _ ℂ) a1 i1) * V2 (x1, ε) a2'') *
                  ρ (a1, a2'') (a1', a2') *
                  (star (V2 (x2, ε) a2') * (star (star ((B ν1 : Matrix _ _ ℂ) a1' i1)) * star ((Real.sqrt n : ℝ) : ℂ)⁻¹))
            · refine Finset.sum_congr rfl fun a2' _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a1' _ => Finset.sum_congr rfl fun a2'' _ =>
                Finset.sum_congr rfl fun a1 _ => by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a1' _ => Finset.sum_congr rfl fun a2' _ => ?_
              rw [Finset.sum_comm]
          exact hRHS.symm
        · simp only [h, ↓reduceIte]
          have hnot : ¬ (i2 = i1 ∧ ν2 = ν1) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
          simp [hnot]
      · intro k _ hk; refine Finset.sum_eq_zero fun ε _ => Finset.sum_eq_zero fun a1' _ =>
          Finset.sum_eq_zero fun a2' _ => by simp [Ne.symm hk]
      · intro hi; exact absurd (Finset.mem_univ i1) hi
    · intro μ _ hμ; refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun ε _ =>
        Finset.sum_eq_zero fun a1' _ => Finset.sum_eq_zero fun a2' _ => by simp [Ne.symm hμ]
    · intro hν; exact absurd (Finset.mem_univ ν1) hν
  -- Trace of L y * ρ * (L y)ᴴ equals (channelOf V1 (ptrace2 ρ)) y y
  have hTr_L : ∀ (ρ : Matrix (Fin d × a2) (Fin d × a2) ℂ) (y : Fin d × Fin n),
      Matrix.trace (L y * ρ * (L y)ᴴ) = channelOf V1 (ptrace2 ρ) y y := by
    intro ρ ⟨i, ν⟩
    rw [mpChannel_out_apply hn B (ptrace2 ρ) i i ν ν]
    simp only [and_self, ↓reduceIte, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, ptrace2, Fintype.sum_prod_type]
    change ∑ x : a2, ∑ a1' : Fin d, ∑ a2' : a2,
        (∑ a1 : Fin d, ∑ a2'' : a2,
          (if x = a2'' then ((Real.sqrt n : ℝ) : ℂ)⁻¹ * star ((B ν : Matrix _ _ ℂ) a1 i) else 0) *
            ρ (a1, a2'') (a1', a2')) *
        star (if x = a2' then ((Real.sqrt n : ℝ) : ℂ)⁻¹ * star ((B ν : Matrix _ _ ℂ) a1' i) else 0) = _
    have hinner : ∀ x : a2,
        ∑ a1' : Fin d, ∑ a2' : a2,
          (∑ a1 : Fin d, ∑ a2'' : a2,
            (if x = a2'' then ((Real.sqrt n : ℝ) : ℂ)⁻¹ * star ((B ν : Matrix _ _ ℂ) a1 i) else 0) *
              ρ (a1, a2'') (a1', a2')) *
          star (if x = a2' then ((Real.sqrt n : ℝ) : ℂ)⁻¹ * star ((B ν : Matrix _ _ ℂ) a1' i) else 0) =
        (n : ℂ)⁻¹ * ∑ a1' : Fin d, (∑ a1 : Fin d, star ((B ν : Matrix _ _ ℂ) a1 i) * ρ (a1, x) (a1', x)) *
          (B ν : Matrix _ _ ℂ) a1' i := fun x => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a1' _ => ?_
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte]
          calc ((Real.sqrt n : ℂ)⁻¹ * star ((B ν : Matrix _ _ ℂ) a1 i)) * ρ (a1, x) (a1', x) *
                ((B ν : Matrix _ _ ℂ) a1' i * star ((Real.sqrt n : ℂ)⁻¹))
              = (((Real.sqrt n : ℂ)⁻¹) * star ((Real.sqrt n : ℂ)⁻¹)) *
                  (star ((B ν : Matrix _ _ ℂ) a1 i) * ρ (a1, x) (a1', x) * (B ν : Matrix _ _ ℂ) a1' i) := by ring
            _ = _ := by rw [hsqrtn]
        · intro a2'' _ hne; simp [Ne.symm hne]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      · intro a2' _ hne; simp [Ne.symm hne]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [Finset.sum_congr rfl fun x _ => hinner x, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a1' _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [← Finset.mul_sum]
  -- Now prove the Holevo bound for every ensemble on Fin d × a2
  have hBdd1 : BddAbove {v : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → Matrix (Fin d) (Fin d) ℂ),
      IsEnsemble p ρ ∧ v = (mpChannel B).holevo p ρ} := chi_ofIso_bddAbove V1 hV1
  have hBdd2 : BddAbove {v : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → Matrix a2 a2 ℂ),
      IsEnsemble p ρ ∧ v = (LChannel.ofIso V2).holevo p ρ} := chi_ofIso_bddAbove V2 hV2
  -- Existence of a reference density on a2
  obtain ⟨a2_0⟩ := ‹Nonempty a2›
  let v0 : a2 → ℂ := fun x => if x = a2_0 then 1 else 0
  have hρ0 : IsDensity (vecMulVec v0 (star v0)) :=
    ⟨Matrix.posSemidef_vecMulVec_self_star v0, by simp [Matrix.trace, Matrix.diag, vecMulVec, v0]⟩
  conv_lhs => unfold LChannel.chi
  have hne : ({v : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ)
      (ρ : Fin m → Matrix (Fin d × a2) (Fin d × a2) ℂ),
      IsEnsemble p ρ ∧ v = (LChannel.ofIso (isoTensor V1 V2)).holevo p ρ}).Nonempty := by
    let w0 : Fin d × a2 → ℂ := fun p => if p = (⟨0, hd⟩, a2_0) then 1 else 0
    have hw0 : IsDensity (vecMulVec w0 (star w0)) :=
      ⟨Matrix.posSemidef_vecMulVec_self_star w0, by simp [Matrix.trace, Matrix.diag, vecMulVec, w0]⟩
    exact ⟨_, 1, fun _ => 1, fun _ => vecMulVec w0 (star w0),
      ⟨fun _ => zero_le_one, by simp, fun _ => hw0⟩, rfl⟩
  refine csSup_le hne ?_
  rintro v ⟨m, p, ρ, he, rfl⟩
  conv_lhs => unfold LChannel.holevo LChannel.ofIso LChannel.out; simp only [integral_dirac]
  let ρbar := ∑ j, (p j : ℂ) • ρ j
  have hρbar : IsDensity ρbar := isDensity_ensemble_avg he
  -- Helper: entropy of (channelOf (isoTensor V1 V2) τ) splits into classical + conditional
  have hSplit : ∀ (τ : Matrix (Fin d × a2) (Fin d × a2) ℂ), IsDensity τ →
      entropy (channelOf (isoTensor V1 V2) τ) =
        entropy (channelOf V1 (ptrace2 τ)) +
        ∑ y : Fin d × Fin n, (Matrix.trace (L y * τ * (L y)ᴴ)).re *
          entropy (channelOf V2 (normalize (L y * τ * (L y)ᴴ))) := by
    intro τ hτ
    have hbd : channelOf (isoTensor V1 V2) τ =
        fun p q => if p.1 = q.1 then channelOf V2 (L p.1 * τ * (L p.1)ᴴ) p.2 q.2 else 0 := by
      ext ⟨y1, x1⟩ ⟨y2, x2⟩
      exact hOut_bd τ y1 y2 x1 x2
    have hσ_psd : ∀ y, (L y * τ * (L y)ᴴ).PosSemidef := fun y =>
      hτ.1.mul_mul_conjTranspose_same (L y)
    have hV2_psd : ∀ y, (channelOf V2 (L y * τ * (L y)ᴴ)).PosSemidef := fun y => by
      let M : e2 → Matrix b2 a2 ℂ := fun ε b1 x => V2 (b1, ε) x
      have hsum : channelOf V2 (L y * τ * (L y)ᴴ) = ∑ ε : e2, M ε * (L y * τ * (L y)ᴴ) * (M ε)ᴴ := by
        ext b1 b2
        simp only [channelOf, ptrace2, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rfl
      rw [hsum]
      exact posSemidef_sum _ _ fun ε _ => (hσ_psd y).mul_mul_conjTranspose_same _
    rw [hbd, entropy_blockDiag _ (fun y => (hV2_psd y).isHermitian)]
    -- First compute entropy (channelOf V1 (ptrace2 τ))
    have hdiag1 : channelOf V1 (ptrace2 τ) =
        Matrix.diagonal fun y : Fin d × Fin n => ((Matrix.trace (L y * τ * (L y)ᴴ)).re : ℂ) := by
      ext y1 y2
      simp only [Matrix.diagonal_apply]
      by_cases hy : y1 = y2
      · subst hy
        simp only [↓reduceIte]
        rw [← hTr_L τ y1]
        have hH := (hσ_psd y1).isHermitian
        have hre : (Matrix.trace (L y1 * τ * (L y1)ᴴ)).im = 0 := by
          rw [hH.trace_eq_sum_eigenvalues]; simp
        exact Complex.ext rfl (by simp [hre])
      · simp only [hy, ↓reduceIte]
        rcases y1 with ⟨i1, ν1⟩; rcases y2 with ⟨i2, ν2⟩
        rw [mpChannel_out_apply hn B]
        have : ¬ (i1 = i2 ∧ ν1 = ν2) := fun ⟨h1, h2⟩ => hy (Prod.ext h1 h2)
        simp [this]
    rw [hdiag1, entropy_diagonal_real]
    unfold shannon
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    let t := (Matrix.trace (L y * τ * (L y)ᴴ)).re
    have ht_nn : 0 ≤ t := by
      have hH := (hσ_psd y).isHermitian
      have := congr_arg Complex.re hH.trace_eq_sum_eigenvalues
      change 0 ≤ (Matrix.trace (L y * τ * (L y)ᴴ)).re
      rw [this]
      simpa using Finset.sum_nonneg fun i _ => (hσ_psd y).eigenvalues_nonneg i
    have ht_eq : Matrix.trace (L y * τ * (L y)ᴴ) = (t : ℂ) := by
      have hH := (hσ_psd y).isHermitian
      have him : (Matrix.trace (L y * τ * (L y)ᴴ)).im = 0 := by
        rw [hH.trace_eq_sum_eigenvalues]; simp
      exact Complex.ext rfl (by simp [him])
    by_cases ht0 : t = 0
    · have hzero : L y * τ * (L y)ᴴ = 0 := posSemidef_eq_zero_of_trace_eq_zero (hσ_psd y) ht0
      have hc0 : channelOf V2 0 = 0 := by ext i j; simp [channelOf, ptrace2]
      change entropy (channelOf V2 (L y * τ * (L y)ᴴ)) =
        Real.negMulLog t / Real.log 2 + t * entropy (channelOf V2 (PrivCapNonAdd.normalize (L y * τ * (L y)ᴴ)))
      rw [hzero, hc0, ht0]
      unfold entropy
      simp
    · have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
      have hnorm_dens : IsDensity (PrivCapNonAdd.normalize (L y * τ * (L y)ᴴ)) := by
        unfold PrivCapNonAdd.normalize
        rw [ht_eq]
        refine ⟨?_, ?_⟩
        · rw [← Complex.ofReal_inv]
          exact (hσ_psd y).smul (a := ((t⁻¹ : ℝ) : ℂ)) (by exact_mod_cast inv_nonneg.mpr ht_nn)
        · rw [Matrix.trace_smul, ht_eq, smul_eq_mul]
          have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
          exact inv_mul_cancel₀ this
      have hV2_norm : IsDensity (channelOf V2 (PrivCapNonAdd.normalize (L y * τ * (L y)ᴴ))) :=
        isDensity_channelOf V2 hV2 hnorm_dens
      have hscale : channelOf V2 (L y * τ * (L y)ᴴ) =
          (t : ℂ) • channelOf V2 (PrivCapNonAdd.normalize (L y * τ * (L y)ᴴ)) := by
        have h1 : L y * τ * (L y)ᴴ = (t : ℂ) • PrivCapNonAdd.normalize (L y * τ * (L y)ᴴ) := by
          unfold PrivCapNonAdd.normalize
          rw [ht_eq, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht0), one_smul]
        conv_lhs => rw [h1]
        ext i j; simp [channelOf, ptrace2, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum]
      change entropy (channelOf V2 (L y * τ * (L y)ᴴ)) =
        Real.negMulLog t / Real.log 2 + t * entropy (channelOf V2 (PrivCapNonAdd.normalize (L y * τ * (L y)ᴴ)))
      rw [hscale, entropy_smul_pos hV2_norm.1 ht_nn, hV2_norm.2]
      simp only [Complex.one_re, mul_one]
      exact add_comm _ _
  -- Apply hSplit to ρbar and each ρ j
  unfold holevoOp
  rw [hSplit ρbar hρbar]
  have hj_split : ∀ j, entropy (channelOf (isoTensor V1 V2) (ρ j)) =
      entropy (channelOf V1 (ptrace2 (ρ j))) +
      ∑ y : Fin d × Fin n, (Matrix.trace (L y * ρ j * (L y)ᴴ)).re *
        entropy (channelOf V2 (PrivCapNonAdd.normalize (L y * ρ j * (L y)ᴴ))) := fun j => hSplit (ρ j) (he.2.2 j)
  have hsum_j : ∑ j, p j * entropy (channelOf (isoTensor V1 V2) (ρ j)) =
      (∑ j, p j * entropy (channelOf V1 (ptrace2 (ρ j)))) +
      ∑ j, p j * ∑ y : Fin d × Fin n, (Matrix.trace (L y * ρ j * (L y)ᴴ)).re *
        entropy (channelOf V2 (PrivCapNonAdd.normalize (L y * ρ j * (L y)ᴴ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [hj_split j, mul_add]
  rw [hsum_j]
  -- First part: Holevo of mpChannel B on marginal ensemble {p, ptrace2 ∘ ρ}
  have hp_marg : IsEnsemble p (fun j => ptrace2 (ρ j)) := by
    refine ⟨he.1, he.2.1, fun j => ?_⟩
    constructor
    · let P : a2 → Matrix (Fin d) (Fin d × a2) ℂ :=
        fun x a1 q => if q.1 = a1 ∧ q.2 = x then 1 else 0
      have hsum : ptrace2 (ρ j) = ∑ x : a2, P x * ρ j * (P x)ᴴ := by
        ext a1 a1'
        simp only [ptrace2, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        symm
        rw [Finset.sum_eq_single a1']
        · rw [Finset.sum_eq_single x]
          · simp only [P, and_self, ↓reduceIte, mul_one, star_one]
            rw [Finset.sum_eq_single a1]
            · rw [Finset.sum_eq_single x]
              · simp
              · intro x' _ hx'; simp [hx']
              · intro hx; exact absurd (Finset.mem_univ x) hx
            · intro b1 _ hb1; refine Finset.sum_eq_zero fun x' _ => by simp [hb1]
            · intro ha; exact absurd (Finset.mem_univ a1) ha
          · intro x' _ hx'; simp [P, hx']
          · intro hx; exact absurd (Finset.mem_univ x) hx
        · intro b1' _ hb1'; refine Finset.sum_eq_zero fun x' _ => by simp [P, hb1']
        · intro ha; exact absurd (Finset.mem_univ a1') ha
      change (ptrace2 (ρ j)).PosSemidef
      rw [hsum]
      exact posSemidef_sum _ _ fun x _ => (he.2.2 j).1.mul_mul_conjTranspose_same _
    · have := (he.2.2 j).2
      simpa [ptrace2, Matrix.trace, Matrix.diag, Fintype.sum_prod_type] using this
  have hptrace_avg : ptrace2 ρbar = ∑ j, (p j : ℂ) • ptrace2 (ρ j) := by
    ext a1 a1'
    simp only [ρbar, ptrace2, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hPart1 : entropy (channelOf V1 (ptrace2 ρbar)) -
      ∑ j, p j * entropy (channelOf V1 (ptrace2 (ρ j))) ≤ (mpChannel B).chi := by
    rw [hptrace_avg]
    exact le_csSup hBdd1 ⟨m, p, fun j => ptrace2 (ρ j), hp_marg, by
      unfold LChannel.holevo mpChannel LChannel.ofIso LChannel.out
      simp [holevoOp, V1]⟩
  -- Second part: conditional Holevo of V2 for each y
  have hlin_L : ∀ y, L y * ρbar * (L y)ᴴ = ∑ j, (p j : ℂ) • (L y * ρ j * (L y)ᴴ) := fun y => by
    simp only [ρbar, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  let t : Fin m → Fin d × Fin n → ℝ := fun j y => (Matrix.trace (L y * ρ j * (L y)ᴴ)).re
  let q : Fin d × Fin n → ℝ := fun y => (Matrix.trace (L y * ρbar * (L y)ᴴ)).re
  have hq_eq : ∀ y, q y = ∑ j, p j * t j y := fun y => by
    simp only [q, t, hlin_L, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have ht_nn : ∀ j y, 0 ≤ t j y := fun j y => by
    have hpsd := (he.2.2 j).1.mul_mul_conjTranspose_same (L y)
    have := congr_arg Complex.re hpsd.isHermitian.trace_eq_sum_eigenvalues
    rw [show t j y = (Matrix.trace (L y * ρ j * (L y)ᴴ)).re from rfl, this]
    simpa using Finset.sum_nonneg fun i _ => hpsd.eigenvalues_nonneg i
  have hq_nn : ∀ y, 0 ≤ q y := fun y => by
    rw [hq_eq]; exact Finset.sum_nonneg fun j _ => mul_nonneg (he.1 j) (ht_nn j y)
  have hq_sum1 : ∑ y, q y = 1 := by
    have h1 : ∀ y, q y = (channelOf V1 (ptrace2 ρbar) y y).re := fun y => by
      simp only [q, hTr_L ρbar y]
    simp_rw [h1]
    have htr : Matrix.trace (channelOf V1 (ptrace2 ρbar)) = 1 := by
      have hd_bar : IsDensity (ptrace2 ρbar) := by
        rw [hptrace_avg]; exact isDensity_ensemble_avg hp_marg
      exact (isDensity_channelOf V1 hV1 hd_bar).2
    have := congr_arg Complex.re htr
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using this
  have hPart2 : ∑ y, q y * entropy (channelOf V2 (normalize (L y * ρbar * (L y)ᴴ))) -
      ∑ j, p j * ∑ y, t j y * entropy (channelOf V2 (normalize (L y * ρ j * (L y)ᴴ))) ≤
      (LChannel.ofIso V2).chi := by
    have hswap : ∑ j, p j * ∑ y, t j y * entropy (channelOf V2 (normalize (L y * ρ j * (L y)ᴴ))) =
        ∑ y, ∑ j, (p j * t j y) * entropy (channelOf V2 (normalize (L y * ρ j * (L y)ᴴ))) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hswap, ← Finset.sum_sub_distrib]
    have hy_le : ∀ y, q y * entropy (channelOf V2 (normalize (L y * ρbar * (L y)ᴴ))) -
        ∑ j, (p j * t j y) * entropy (channelOf V2 (normalize (L y * ρ j * (L y)ᴴ))) ≤
        q y * (LChannel.ofIso V2).chi := fun y => by
      by_cases hq0 : q y = 0
      · have hall0 : ∀ j, p j * t j y = 0 := fun j =>
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (he.1 k) (ht_nn k y)).mp
            (by rw [← hq_eq y, hq0]) j (Finset.mem_univ j)
        simp [hq0, hall0]
      · have hq_pos : 0 < q y := lt_of_le_of_ne (hq_nn y) (Ne.symm hq0)
        let p' : Fin m → ℝ := fun j => p j * t j y / q y
        let σ' : Fin m → Matrix a2 a2 ℂ := fun j =>
          if t j y = 0 then vecMulVec v0 (star v0) else normalize (L y * ρ j * (L y)ᴴ)
        have he' : IsEnsemble p' σ' := by
          refine ⟨fun j => div_nonneg (mul_nonneg (he.1 j) (ht_nn j y)) hq_pos.le, ?_, fun j => ?_⟩
          · rw [← Finset.sum_div, ← hq_eq y, div_self hq_pos.ne']
          · dsimp only [σ']
            split_ifs with ht0
            · exact hρ0
            · have hpsd := (he.2.2 j).1.mul_mul_conjTranspose_same (L y)
              have ht_eq : Matrix.trace (L y * ρ j * (L y)ᴴ) = (t j y : ℂ) := by
                have him : (Matrix.trace (L y * ρ j * (L y)ᴴ)).im = 0 := by
                  rw [hpsd.isHermitian.trace_eq_sum_eigenvalues]; simp
                exact Complex.ext rfl (by simp [t, him])
              unfold PrivCapNonAdd.normalize
              rw [ht_eq]
              refine ⟨?_, ?_⟩
              · rw [← Complex.ofReal_inv]
                exact hpsd.smul (a := (((t j y)⁻¹ : ℝ) : ℂ)) (by exact_mod_cast inv_nonneg.mpr (ht_nn j y))
              · rw [Matrix.trace_smul, ht_eq, smul_eq_mul]
                exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht0)
        have havg' : ∑ j, (p' j : ℂ) • σ' j = PrivCapNonAdd.normalize (L y * ρbar * (L y)ᴴ) := by
          unfold PrivCapNonAdd.normalize
          have hqC : Matrix.trace (L y * ρbar * (L y)ᴴ) = (q y : ℂ) := by
            have hpsd := hρbar.1.mul_mul_conjTranspose_same (L y)
            have him : (Matrix.trace (L y * ρbar * (L y)ᴴ)).im = 0 := by
              rw [hpsd.isHermitian.trace_eq_sum_eigenvalues]; simp
            exact Complex.ext rfl (by simp [q, him])
          rw [hqC, hlin_L y, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [p', σ']
          split_ifs with ht0
          · have hpsd := (he.2.2 j).1.mul_mul_conjTranspose_same (L y)
            have hzero := posSemidef_eq_zero_of_trace_eq_zero hpsd ht0
            simp [ht0, hzero]
          · have hpsd := (he.2.2 j).1.mul_mul_conjTranspose_same (L y)
            have ht_eq : Matrix.trace (L y * ρ j * (L y)ᴴ) = (t j y : ℂ) := by
              have him : (Matrix.trace (L y * ρ j * (L y)ᴴ)).im = 0 := by
                rw [hpsd.isHermitian.trace_eq_sum_eigenvalues]; simp
              exact Complex.ext rfl (by simp [t, him])
            unfold PrivCapNonAdd.normalize
            rw [ht_eq, smul_smul, smul_smul]
            congr 1
            have htC : (t j y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
            push_cast
            field_simp [htC]
        have hsum_ent : ∑ j, p' j * entropy (channelOf V2 (σ' j)) =
            (q y)⁻¹ * ∑ j, (p j * t j y) * entropy (channelOf V2 (normalize (L y * ρ j * (L y)ᴴ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [p', σ']
          split_ifs with ht0
          · simp [ht0]
          · ring
        have hholevo : holevoOp (channelOf V2) p' σ' ≤ (LChannel.ofIso V2).chi :=
          le_csSup hBdd2 ⟨m, p', σ', he', by
            unfold LChannel.holevo LChannel.ofIso LChannel.out; simp⟩
        unfold holevoOp at hholevo
        rw [havg', hsum_ent] at hholevo
        have hmul := mul_le_mul_of_nonneg_left hholevo hq_pos.le
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul] at hmul
        exact hmul
    calc ∑ y, (q y * entropy (channelOf V2 (normalize (L y * ρbar * (L y)ᴴ))) -
            ∑ j, (p j * t j y) * entropy (channelOf V2 (normalize (L y * ρ j * (L y)ᴴ))))
        ≤ ∑ y, q y * (LChannel.ofIso V2).chi := Finset.sum_le_sum fun y _ => hy_le y
      _ = (LChannel.ofIso V2).chi := by rw [← Finset.sum_mul, hq_sum1, one_mul]
  linarith

private lemma chi_mpChannel_pow_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (B : Fin n → Ud (Fin d)) :
    ∀ k : ℕ, 1 ≤ k → ((mpChannel B).pow k).chi ≤ (k : ℝ) * (mpChannel B).chi := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      -- k = 1: ((mpChannel B).pow 1).chi = (mpChannel B).chi
      rw [show ((0 + 1 : ℕ) : ℝ) * (mpChannel B).chi = (mpChannel B).chi by simp]
      let ea : (Fin 1 → Fin d) ≃ Fin d := Equiv.funUnique (Fin 1) (Fin d)
      let eb : (Fin 1 → Fin d × Fin n) ≃ Fin d × Fin n := Equiv.funUnique (Fin 1) (Fin d × Fin n)
      let eE : (Fin 1 → Fin n × Fin d) ≃ Fin n × Fin d := Equiv.funUnique (Fin 1) (Fin n × Fin d)
      have hout : ∀ (ω : Fin 1 → Unit) (ρ : Matrix (Fin 1 → Fin d) (Fin 1 → Fin d) ℂ),
          ((mpChannel B).pow 1).out ω ρ =
            ((mpChannel B).out () (ρ.submatrix ea.symm ea.symm)).submatrix eb eb := fun ω ρ => by
        ext i j
        change ∑ k : Fin 1 → Fin n × Fin d,
            ((isoPi fun _ : Fin 1 => krausIso (mpKraus B)) * ρ *
              (isoPi fun _ : Fin 1 => krausIso (mpKraus B))ᴴ) (i, k) (j, k) =
          ∑ k : Fin n × Fin d,
            (krausIso (mpKraus B) * ρ.submatrix ea.symm ea.symm * (krausIso (mpKraus B))ᴴ) (i 0, k) (j 0, k)
        rw [← Equiv.sum_comp eE.symm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isoPi, Matrix.submatrix_apply,
          Fin.prod_univ_one]
        rw [← Equiv.sum_comp ea.symm]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [← Equiv.sum_comp ea.symm]
        refine Finset.sum_congr rfl fun x _ => by simp [ea, eE]
      have hBdd := chi_ofIso_bddAbove (krausIso (mpKraus B)) (isIsometry_mpKraus hn B)
      unfold LChannel.chi
      have hne : ({v : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ)
          (ρ : Fin m → Matrix (Fin 1 → Fin d) (Fin 1 → Fin d) ℂ),
          IsEnsemble p ρ ∧ v = ((mpChannel B).pow 1).holevo p ρ}).Nonempty := by
        let w0 : (Fin 1 → Fin d) → ℂ := fun f => if f = (fun _ => ⟨0, hd⟩) then 1 else 0
        have hw0 : IsDensity (vecMulVec w0 (star w0)) :=
          ⟨Matrix.posSemidef_vecMulVec_self_star w0, by simp [Matrix.trace, Matrix.diag, vecMulVec, w0]⟩
        exact ⟨_, 1, fun _ => 1, fun _ => vecMulVec w0 (star w0),
          ⟨fun _ => zero_le_one, by simp, fun _ => hw0⟩, rfl⟩
      refine csSup_le hne ?_
      rintro v ⟨m, p, ρ, he, rfl⟩
      let ρ' : Fin m → Matrix (Fin d) (Fin d) ℂ := fun j => (ρ j).submatrix ea.symm ea.symm
      have he' : IsEnsemble p ρ' := ⟨he.1, he.2.1, fun j =>
        ⟨(he.2.2 j).1.submatrix ea.symm, by
          change ∑ i : Fin d, ρ j (ea.symm i) (ea.symm i) = 1
          rw [Equiv.sum_comp ea.symm fun x => ρ j x x]
          exact (he.2.2 j).2⟩⟩
      have heq : ((mpChannel B).pow 1).holevo p ρ = (mpChannel B).holevo p ρ' := by
        unfold LChannel.holevo
        have hconst : ∀ ω : ((mpChannel B).pow 1).Ω,
            holevoOp (((mpChannel B).pow 1).out ω) p ρ = holevoOp ((mpChannel B).out ()) p ρ' := fun ω => by
          unfold holevoOp
          have hsum_sub : (∑ j, (p j : ℂ) • ρ j).submatrix ea.symm ea.symm = ∑ j, (p j : ℂ) • ρ' j := by
            ext x y; simp [ρ', Matrix.sum_apply, Matrix.smul_apply]
          rw [hout ω, hsum_sub, entropy_submatrix]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by rw [hout ω, entropy_submatrix]
        rw [integral_congr_ae (Filter.Eventually.of_forall hconst)]
        have hprob : (((mpChannel B).pow 1).μ.real Set.univ) = 1 := by
          rw [Measure.real, measure_univ]; simp
        rw [integral_const, smul_eq_mul, hprob, one_mul]
        unfold mpChannel LChannel.ofIso
        simp [integral_dirac]
      rw [heq]
      exact le_csSup hBdd ⟨m, p, ρ', he', rfl⟩
    | succ k' =>
      -- Inductive step: k' + 2 = 1 + (k' + 1)
      have hk1 : 1 ≤ k' + 1 := by omega
      have hIH := ih hk1
      haveI : Nonempty (Fin (k' + 1) → Fin d) := ⟨fun _ => ⟨0, hd⟩⟩
      let V2 := isoPi fun _ : Fin (k' + 1) => krausIso (mpKraus B)
      have hV2 : IsIsometry V2 := isIsometry_isoPi fun _ => isIsometry_mpKraus hn B
      have hstep := chi_mpChannel_tensor_le hd hn B V2 hV2
      -- Relate ((mpChannel B).pow (k' + 2)).chi to (LChannel.ofIso (isoTensor V1 V2)).chi
      -- via Fin.consEquiv!
      let ea : (Fin (k' + 2) → Fin d) ≃ Fin d × (Fin (k' + 1) → Fin d) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => by funext i; cases i using Fin.cases <;> simp
          right_inv := fun ⟨a, g⟩ => by apply Prod.ext <;> simp }
      let eb : (Fin (k' + 2) → Fin d × Fin n) ≃ (Fin d × Fin n) × (Fin (k' + 1) → Fin d × Fin n) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => by funext i; cases i using Fin.cases <;> simp
          right_inv := fun ⟨a, g⟩ => by apply Prod.ext <;> simp }
      let eE : (Fin (k' + 2) → Fin n × Fin d) ≃ (Fin n × Fin d) × (Fin (k' + 1) → Fin n × Fin d) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => by funext i; cases i using Fin.cases <;> simp
          right_inv := fun ⟨a, g⟩ => by apply Prod.ext <;> simp }
      have hout : ∀ (ω : Fin (k' + 2) → Unit) (ρ : Matrix (Fin (k' + 2) → Fin d) (Fin (k' + 2) → Fin d) ℂ),
          ((mpChannel B).pow (k' + 2)).out ω ρ =
            (channelOf (isoTensor (krausIso (mpKraus B)) V2) (ρ.submatrix ea.symm ea.symm)).submatrix eb eb := by
        intro ω ρ
        ext i j
        change ∑ q : Fin (k' + 2) → Fin n × Fin d,
            ((isoPi fun _ : Fin (k' + 2) => krausIso (mpKraus B)) * ρ *
              (isoPi fun _ : Fin (k' + 2) => krausIso (mpKraus B))ᴴ) (i, q) (j, q) =
          ∑ q : (Fin n × Fin d) × (Fin (k' + 1) → Fin n × Fin d),
            (isoTensor (krausIso (mpKraus B)) V2 * ρ.submatrix ea.symm ea.symm *
              (isoTensor (krausIso (mpKraus B)) V2)ᴴ) (eb i, q) (eb j, q)
        rw [← Equiv.sum_comp eE.symm]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isoPi, isoTensor, V2,
          Matrix.submatrix_apply]
        rw [← Equiv.sum_comp ea.symm]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hfac : ∀ (u : Fin (k' + 2) → Fin d × Fin n) (x : Fin d × (Fin (k' + 1) → Fin d)),
            ∏ m : Fin (k' + 2), krausIso (mpKraus B) (u m, eE.symm q m) (ea.symm x m) =
            krausIso (mpKraus B) ((eb u).1, q.1) x.1 *
              ∏ m : Fin (k' + 1), krausIso (mpKraus B) ((eb u).2 m, q.2 m) (x.2 m) := fun u x => by
          rw [Fin.prod_univ_succ]
          simp [ea, eb, eE]
        congr 1
        · rw [← Equiv.sum_comp ea.symm]
          refine Finset.sum_congr rfl fun x _ => by rw [hfac i x]
        · congr 1; exact hfac j y
      have hBddT := chi_ofIso_bddAbove (isoTensor (krausIso (mpKraus B)) V2)
        (by
          have hiso : ∀ {a1 b1 e1 a2 b2 e2 : Type} [Fintype a1] [DecidableEq a1]
              [Fintype b1] [DecidableEq b1] [Fintype e1] [DecidableEq e1]
              [Fintype a2] [DecidableEq a2] [Fintype b2] [DecidableEq b2]
              [Fintype e2] [DecidableEq e2]
              (U1 : Matrix (b1 × e1) a1 ℂ) (U2 : Matrix (b2 × e2) a2 ℂ),
              IsIsometry U1 → IsIsometry U2 → IsIsometry (isoTensor U1 U2) := by
            intro a1 b1 e1 a2 b2 e2 _ _ _ _ _ _ _ _ _ _ _ _ U1 U2 hU1 hU2
            ext ⟨x1, x2⟩ ⟨y1, y2⟩
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isoTensor, Matrix.one_apply,
              Prod.mk.injEq]
            rw [Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type]
            calc ∑ b1' : b1, ∑ b2' : b2, ∑ e1' : e1, ∑ e2' : e2,
                  star (U1 (b1', e1') x1 * U2 (b2', e2') x2) * (U1 (b1', e1') y1 * U2 (b2', e2') y2)
                = (∑ b1' : b1, ∑ e1' : e1, star (U1 (b1', e1') x1) * U1 (b1', e1') y1) *
                  (∑ b2' : b2, ∑ e2' : e2, star (U2 (b2', e2') x2) * U2 (b2', e2') y2) := by
                  trans ∑ b1' : b1, ∑ e1' : e1, ∑ b2' : b2, ∑ e2' : e2,
                    (star (U1 (b1', e1') x1) * U1 (b1', e1') y1) *
                      (star (U2 (b2', e2') x2) * U2 (b2', e2') y2)
                  · refine Finset.sum_congr rfl fun b1' _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun e1' _ => Finset.sum_congr rfl fun b2' _ =>
                      Finset.sum_congr rfl fun e2' _ => by simp only [star_mul]; ring
                  · simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
              _ = (if x1 = y1 then 1 else 0) * (if x2 = y2 then 1 else 0) := by
                  have hv1 := congr_fun (congr_fun hU1 x1) y1
                  have hv2 := congr_fun (congr_fun hU2 x2) y2
                  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
                    Fintype.sum_prod_type] at hv1 hv2
                  rw [hv1, hv2]
              _ = if x1 = y1 ∧ x2 = y2 then 1 else 0 := by
                  by_cases h1 : x1 = y1 <;> by_cases h2 : x2 = y2 <;> simp [h1, h2]
          exact hiso _ _ (isIsometry_mpKraus hn B) hV2)
      have hle_tensor : ((mpChannel B).pow (k' + 2)).chi ≤
          (LChannel.ofIso (isoTensor (krausIso (mpKraus B)) V2)).chi := by
        unfold LChannel.chi
        have hne : ({v : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ)
            (ρ : Fin m → Matrix (Fin (k' + 2) → Fin d) (Fin (k' + 2) → Fin d) ℂ),
            IsEnsemble p ρ ∧ v = ((mpChannel B).pow (k' + 2)).holevo p ρ}).Nonempty := by
          let w0 : (Fin (k' + 2) → Fin d) → ℂ := fun f => if f = (fun _ => ⟨0, hd⟩) then 1 else 0
          have hw0 : IsDensity (vecMulVec w0 (star w0)) :=
            ⟨Matrix.posSemidef_vecMulVec_self_star w0, by simp [Matrix.trace, Matrix.diag, vecMulVec, w0]⟩
          exact ⟨_, 1, fun _ => 1, fun _ => vecMulVec w0 (star w0),
            ⟨fun _ => zero_le_one, by simp, fun _ => hw0⟩, rfl⟩
        refine csSup_le hne ?_
        rintro v ⟨m, p, ρ, he, rfl⟩
        let ρ' : Fin m → Matrix (Fin d × (Fin (k' + 1) → Fin d)) (Fin d × (Fin (k' + 1) → Fin d)) ℂ :=
          fun j => (ρ j).submatrix ea.symm ea.symm
        have he' : IsEnsemble p ρ' := ⟨he.1, he.2.1, fun j =>
          ⟨(he.2.2 j).1.submatrix ea.symm, by
            change ∑ i, ρ j (ea.symm i) (ea.symm i) = 1
            rw [Equiv.sum_comp ea.symm fun x => ρ j x x]
            exact (he.2.2 j).2⟩⟩
        have heq : ((mpChannel B).pow (k' + 2)).holevo p ρ =
            (LChannel.ofIso (isoTensor (krausIso (mpKraus B)) V2)).holevo p ρ' := by
          unfold LChannel.holevo
          have hconst : ∀ ω : ((mpChannel B).pow (k' + 2)).Ω,
              holevoOp (((mpChannel B).pow (k' + 2)).out ω) p ρ =
              holevoOp (channelOf (isoTensor (krausIso (mpKraus B)) V2)) p ρ' := fun ω => by
            unfold holevoOp
            have hsum_sub : (∑ j, (p j : ℂ) • ρ j).submatrix ea.symm ea.symm = ∑ j, (p j : ℂ) • ρ' j := by
              ext x y; simp [ρ', Matrix.sum_apply, Matrix.smul_apply]
            rw [hout ω, hsum_sub, entropy_submatrix]
            congr 1
            refine Finset.sum_congr rfl fun j _ => by rw [hout ω, entropy_submatrix]
          rw [integral_congr_ae (Filter.Eventually.of_forall hconst)]
          have hprob : (((mpChannel B).pow (k' + 2)).μ.real Set.univ) = 1 := by
            rw [Measure.real, measure_univ]; simp
          rw [integral_const, smul_eq_mul, hprob, one_mul]
          unfold LChannel.ofIso LChannel.out
          simp [integral_dirac]
        rw [heq]
        exact le_csSup hBddT ⟨m, p, ρ', he', rfl⟩
      have hV2_eq : (LChannel.ofIso V2).chi = ((mpChannel B).pow (k' + 1)).chi := by
        unfold LChannel.chi
        congr 1
        ext v
        simp only [Set.mem_ofPred_eq]
        refine exists_congr fun m => exists_congr fun p => exists_congr fun ρ =>
          and_congr_right fun _ => ?_
        have heq : (LChannel.ofIso V2).holevo p ρ = ((mpChannel B).pow (k' + 1)).holevo p ρ := by
          unfold LChannel.holevo LChannel.ofIso
          simp only [LChannel.out, integral_dirac]
          have hprob : (((mpChannel B).pow (k' + 1)).μ.real Set.univ) = 1 := by
            rw [Measure.real, measure_univ]; simp
          have hconst : ∀ ω : ((mpChannel B).pow (k' + 1)).Ω,
              holevoOp (channelOf (((mpChannel B).pow (k' + 1)).iso ω)) p ρ = holevoOp (channelOf V2) p ρ :=
            fun _ => rfl
          rw [integral_congr_ae (Filter.Eventually.of_forall hconst), integral_const, smul_eq_mul,
            hprob, one_mul]
        rw [heq]
      have hcast : ((k' + 2 : ℕ) : ℝ) * (mpChannel B).chi =
          (mpChannel B).chi + ((k' + 1 : ℕ) : ℝ) * (mpChannel B).chi := by
        push_cast; ring
      linarith

/-! ## `QE` for `mpChannel B` -/

private lemma mpChannel_idTensor_purification_entropy {d n : ℕ} (hn : 1 ≤ n)
    (B : Fin n → Ud (Fin d)) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensity ρ) :
    entropy (idTensor (Fin d) (channelOf (krausIso (mpKraus B))) (purification ρ)) =
      entropy (channelOf (krausIso (mpKraus B)) ρ) := by
  let Φ := channelOf (krausIso (mpKraus B))
  let S := cfc Real.sqrt ρ
  have hSH : Sᴴ = S := cfc_sqrt_isHermitian ρ
  have hSS : S * S = ρ := cfc_sqrt_mul_self hρ.1
  have hsqrtn : (((Real.sqrt n : ℝ) : ℂ)⁻¹) * star (((Real.sqrt n : ℝ) : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
    have : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
      norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg n)
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]
    rw [← mul_inv, this]
  -- Define the rank-1 vector w (i, ν) r = (√n)⁻¹ * ∑ q, star ((B ν) q i) * S q r
  let w : (Fin d × Fin n) → Fin d → ℂ := fun p r =>
    ((Real.sqrt n : ℝ) : ℂ)⁻¹ * ∑ q : Fin d, star ((B p.2 : Matrix (Fin d) (Fin d) ℂ) q p.1) * S q r
  let M : Matrix ((Fin d × Fin n) × Fin d) ((Fin d × Fin n) × Fin d) ℂ :=
    fun p q => if p.1 = q.1 then vecMulVec (w p.1) (star (w p.1)) p.2 q.2 else 0
  have hswap : idTensor (Fin d) Φ (purification ρ) =
      M.submatrix (Equiv.prodComm (Fin d) (Fin d × Fin n)) (Equiv.prodComm (Fin d) (Fin d × Fin n)) := by
    ext ⟨r1, ⟨i1, ν1⟩⟩ ⟨r2, ⟨i2, ν2⟩⟩
    let X : Matrix (Fin d) (Fin d) ℂ := fun q1 q2 => S q1 r1 * star (S q2 r2)
    have hL : idTensor (Fin d) Φ (purification ρ) (r1, (i1, ν1)) (r2, (i2, ν2)) =
        channelOf (krausIso (mpKraus B)) X (i1, ν1) (i2, ν2) := rfl
    have hR : M.submatrix (Equiv.prodComm (Fin d) (Fin d × Fin n))
        (Equiv.prodComm (Fin d) (Fin d × Fin n)) (r1, (i1, ν1)) (r2, (i2, ν2)) =
        if i1 = i2 ∧ ν1 = ν2 then vecMulVec (w (i1, ν1)) (star (w (i1, ν1))) r1 r2 else 0 := by
      rw [Matrix.submatrix_apply]
      simp [M, Prod.mk.injEq]
    rw [hL, hR, mpChannel_out_apply hn B X i1 i2 ν1 ν2]
    by_cases h : i1 = i2 ∧ ν1 = ν2
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp only [X, w, vecMulVec_apply, Pi.star_apply, star_mul, star_sum, star_star,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q2 _ => Finset.sum_congr rfl fun q1 _ => ?_
      calc (n : ℂ)⁻¹ * (star ((B ν1 : Matrix _ _ ℂ) q1 i1) * (S q1 r1 * star (S q2 r2)) * (B ν1 : Matrix _ _ ℂ) q2 i1)
          = (((Real.sqrt n : ℂ)⁻¹) * star ((Real.sqrt n : ℂ)⁻¹)) *
              (star ((B ν1 : Matrix _ _ ℂ) q1 i1) * S q1 r1 * ((B ν1 : Matrix _ _ ℂ) q2 i1 * star (S q2 r2))) := by
            rw [hsqrtn]; ring
        _ = _ := by ring
    · simp [h]
  rw [hswap, entropy_submatrix]
  rw [entropy_blockDiag _ (fun p => (Matrix.posSemidef_vecMulVec_self_star (w p)).isHermitian)]
  have htr_w : ∀ p : Fin d × Fin n,
      (Matrix.trace (vecMulVec (w p) (star (w p)))).re = (Φ ρ p p).re := fun ⟨i, ν⟩ => by
    have htrC : Matrix.trace (vecMulVec (w (i, ν)) (star (w (i, ν)))) = Φ ρ (i, ν) (i, ν) := by
      simp only [Φ]
      rw [mpChannel_out_apply hn B ρ i i ν ν]
      simp only [and_self, ↓reduceIte, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply, w,
        star_mul, star_sum, star_star, Matrix.mul_apply, Matrix.conjTranspose_apply]
      calc ∑ r : Fin d,
              ((Real.sqrt n : ℂ)⁻¹ * ∑ q : Fin d, star ((B ν : Matrix _ _ ℂ) q i) * S q r) *
              ((∑ q' : Fin d, star (S q' r) * (B ν : Matrix _ _ ℂ) q' i) * star ((Real.sqrt n : ℂ)⁻¹))
          = (n : ℂ)⁻¹ * ∑ q' : Fin d, ∑ q : Fin d,
              star ((B ν : Matrix _ _ ℂ) q i) * (∑ r : Fin d, S q r * star (S q' r)) *
                (B ν : Matrix _ _ ℂ) q' i := by
            rw [← hsqrtn, Finset.mul_sum]
            simp only [Finset.mul_sum, Finset.sum_mul]
            trans ∑ q' : Fin d, ∑ r : Fin d, ∑ q : Fin d,
                star ((B ν : Matrix _ _ ℂ) q i) * (S q r * star (S q' r)) * (B ν : Matrix _ _ ℂ) q' i *
                  ((Real.sqrt n : ℝ) : ℂ)⁻¹ * star ((Real.sqrt n : ℝ) : ℂ)⁻¹
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun r _ =>
                Finset.sum_congr rfl fun q _ => by ring
            · refine Finset.sum_congr rfl fun q' _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring
        _ = (n : ℂ)⁻¹ * ∑ q' : Fin d, (∑ q : Fin d, star ((B ν : Matrix _ _ ℂ) q i) * ρ q q') *
              (B ν : Matrix _ _ ℂ) q' i := by
            congr 1
            refine Finset.sum_congr rfl fun q' _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => ?_
            congr 2
            have := congr_fun (congr_fun hSS q) q'
            rw [Matrix.mul_apply] at this
            refine (Finset.sum_congr rfl fun r _ => ?_).trans this
            have hSr := congr_fun (congr_fun hSH r) q'
            rw [Matrix.conjTranspose_apply] at hSr
            rw [hSr]
    rw [htrC]
  simp_rw [entropy_rankOne, htr_w]
  rw [← Finset.sum_div]
  have hdiag : Φ ρ = Matrix.diagonal fun p : Fin d × Fin n => ((Φ ρ p p).re : ℂ) := by
    ext ⟨i1, ν1⟩ ⟨i2, ν2⟩
    simp only [Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases h : i1 = i2 ∧ ν1 = ν2
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have hH := (isDensity_channelOf _ (isIsometry_mpKraus hn B) hρ).1.isHermitian
      have him : (Φ ρ (i1, ν1) (i1, ν1)).im = 0 := by
        have h1 := congr_arg Complex.im (congr_fun (congr_fun hH (i1, ν1)) (i1, ν1))
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h1
        linarith
      exact Complex.ext rfl (by simp [him])
    · simp only [h, ↓reduceIte, Φ]
      rw [mpChannel_out_apply hn B]
      simp [h]
  change _ = entropy (Φ ρ)
  rw [hdiag, entropy_diagonal_real]
  unfold shannon
  simp [Matrix.diagonal_apply]

/-! ## Main theorem `large_example` -/

theorem solution (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (B : Fin n → Ud (Fin d))
    (hB : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensity ρ →
      Real.logb 2 d - 4 ≤ (1 / (n : ℝ)) * ∑ ν, basisEntropy (B ν) ρ) :
    (mpChannel B).chi ≤ 4 ∧ (mpChannel B).capC = (mpChannel B).chi ∧
      QE (channelOf (krausIso (mpKraus B))) = Real.logb 2 d / 2 := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let V := krausIso (mpKraus B)
  have hV : IsIsometry V := isIsometry_mpKraus hn B
  -- 1. (mpChannel B).chi ≤ 4
  have hchi_le4 : (mpChannel B).chi ≤ 4 := by
    unfold LChannel.chi
    have hne : ({v : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → Matrix (Fin d) (Fin d) ℂ),
        IsEnsemble p ρ ∧ v = (mpChannel B).holevo p ρ}).Nonempty := by
      let w0 : Fin d → ℂ := fun i => if i = ⟨0, hd⟩ then 1 else 0
      have hw0 : IsDensity (vecMulVec w0 (star w0)) :=
        ⟨Matrix.posSemidef_vecMulVec_self_star w0, by simp [Matrix.trace, Matrix.diag, vecMulVec, w0]⟩
      exact ⟨_, 1, fun _ => 1, fun _ => vecMulVec w0 (star w0),
        ⟨fun _ => zero_le_one, by simp, fun _ => hw0⟩, rfl⟩
    refine csSup_le hne ?_
    rintro v ⟨m, p, ρ, he, rfl⟩
    unfold LChannel.holevo mpChannel LChannel.ofIso LChannel.out
    simp only [integral_dirac]
    unfold holevoOp
    have havg_dens := isDensity_ensemble_avg he
    have h1 := (entropy_bounds_of_density (isDensity_channelOf V hV havg_dens)).2
    have hcard : Real.logb 2 (Fintype.card (Fin d × Fin n)) = Real.logb 2 d + Real.logb 2 n := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
        Real.logb_mul hd_pos.ne' hn_pos.ne']
    have h2 : Real.logb 2 d - 4 + Real.logb 2 n ≤ ∑ i, p i * entropy (channelOf V (ρ i)) := by
      calc Real.logb 2 d - 4 + Real.logb 2 n
          = ∑ i, p i * (Real.logb 2 d - 4 + Real.logb 2 n) := by
            rw [← Finset.sum_mul, he.2.1, one_mul]
        _ ≤ ∑ i, p i * entropy (channelOf V (ρ i)) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (he.1 i)
            rw [show V = krausIso (mpKraus B) from rfl, mpChannel_out_entropy hn B (he.2.2 i)]
            linarith [hB (ρ i) (he.2.2 i)]
    linarith
  -- 2. (mpChannel B).capC = (mpChannel B).chi
  have hcapC : (mpChannel B).capC = (mpChannel B).chi := by
    have hBddC : BddAbove {v : ℝ | ∃ k : ℕ, 1 ≤ k ∧ v = ((mpChannel B).pow k).chi / k} := by
      refine ⟨(mpChannel B).chi, ?_⟩
      rintro v ⟨k, hk, rfl⟩
      have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hk']
      linarith [chi_mpChannel_pow_le hd hn B k hk]
    have hle : (mpChannel B).capC ≤ (mpChannel B).chi := by
      unfold LChannel.capC
      refine csSup_le ⟨((mpChannel B).pow 1).chi / (1 : ℕ), 1, le_rfl, rfl⟩ ?_
      rintro v ⟨k, hk, rfl⟩
      have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hk']
      linarith [chi_mpChannel_pow_le hd hn B k hk]
    have hge : (mpChannel B).chi ≤ (mpChannel B).capC := by
      have h1 : (mpChannel B).chi ≤ ((mpChannel B).pow 1).chi / (1 : ℕ) := by
        simp only [Nat.cast_one, div_one]
        let ea : (Fin 1 → Fin d) ≃ Fin d := Equiv.funUnique (Fin 1) (Fin d)
        let eb : (Fin 1 → Fin d × Fin n) ≃ Fin d × Fin n := Equiv.funUnique (Fin 1) (Fin d × Fin n)
        let eE : (Fin 1 → Fin n × Fin d) ≃ Fin n × Fin d := Equiv.funUnique (Fin 1) (Fin n × Fin d)
        have hout : ∀ (ω : Fin 1 → Unit) (ρ : Matrix (Fin d) (Fin d) ℂ),
            ((mpChannel B).pow 1).out ω (ρ.submatrix ea ea) = ((mpChannel B).out () ρ).submatrix eb eb := fun ω ρ => by
          ext i j
          change ∑ k : Fin 1 → Fin n × Fin d,
              ((isoPi fun _ : Fin 1 => krausIso (mpKraus B)) * ρ.submatrix ea ea *
                (isoPi fun _ : Fin 1 => krausIso (mpKraus B))ᴴ) (i, k) (j, k) =
            ∑ k : Fin n × Fin d,
              (krausIso (mpKraus B) * ρ * (krausIso (mpKraus B))ᴴ) (i 0, k) (j 0, k)
          rw [← Equiv.sum_comp eE.symm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isoPi, Matrix.submatrix_apply,
            Fin.prod_univ_one]
          rw [← Equiv.sum_comp ea.symm]
          refine Finset.sum_congr rfl fun y _ => ?_
          congr 1
          rw [← Equiv.sum_comp ea.symm]
          refine Finset.sum_congr rfl fun x _ => by simp [ea, eE]
        have hBdd1 : BddAbove {v : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ)
            (ρ : Fin m → Matrix (Fin 1 → Fin d) (Fin 1 → Fin d) ℂ),
            IsEnsemble p ρ ∧ v = ((mpChannel B).pow 1).holevo p ρ} := by
          refine ⟨Real.logb 2 (Fintype.card (Fin 1 → Fin d × Fin n)), ?_⟩
          rintro v ⟨m, p, ρ, he, rfl⟩
          have hIso1 : IsIsometry (isoPi fun _ : Fin 1 => krausIso (mpKraus B)) :=
            isIsometry_isoPi fun _ => hV
          have hconst : ∀ ω : ((mpChannel B).pow 1).Ω,
              holevoOp (((mpChannel B).pow 1).out ω) p ρ ≤
              Real.logb 2 (Fintype.card (Fin 1 → Fin d × Fin n)) := fun ω => by
            change entropy (channelOf (isoPi fun _ : Fin 1 => krausIso (mpKraus B)) (∑ j, (p j : ℂ) • ρ j)) -
                ∑ j, p j * entropy (channelOf (isoPi fun _ : Fin 1 => krausIso (mpKraus B)) (ρ j)) ≤ _
            have ha := (entropy_bounds_of_density (isDensity_channelOf _ hIso1 (isDensity_ensemble_avg he))).2
            have hb : 0 ≤ ∑ j, p j * entropy (channelOf (isoPi fun _ : Fin 1 => krausIso (mpKraus B)) (ρ j)) :=
              Finset.sum_nonneg fun j _ => mul_nonneg (he.1 j)
                (entropy_bounds_of_density (isDensity_channelOf _ hIso1 (he.2.2 j))).1
            linarith
          have hprob : (((mpChannel B).pow 1).μ.real Set.univ) = 1 := by
            rw [Measure.real, measure_univ]; simp
          unfold LChannel.holevo
          have hconst_fn : (fun ω : ((mpChannel B).pow 1).Ω => holevoOp (((mpChannel B).pow 1).out ω) p ρ) =
              fun _ => holevoOp (((mpChannel B).pow 1).out (fun _ => ())) p ρ := by
            funext ω; rfl
          rw [hconst_fn, integral_const, smul_eq_mul, hprob, one_mul]
          exact hconst (fun _ => ())
        unfold LChannel.chi
        have hne : ({v : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → Matrix (Fin d) (Fin d) ℂ),
            IsEnsemble p ρ ∧ v = (mpChannel B).holevo p ρ}).Nonempty := by
          let w0 : Fin d → ℂ := fun i => if i = ⟨0, hd⟩ then 1 else 0
          have hw0 : IsDensity (vecMulVec w0 (star w0)) :=
            ⟨Matrix.posSemidef_vecMulVec_self_star w0, by simp [Matrix.trace, Matrix.diag, vecMulVec, w0]⟩
          exact ⟨_, 1, fun _ => 1, fun _ => vecMulVec w0 (star w0),
            ⟨fun _ => zero_le_one, by simp, fun _ => hw0⟩, rfl⟩
        refine csSup_le hne ?_
        rintro v ⟨m, p, ρ, he, rfl⟩
        let ρ' : Fin m → Matrix (Fin 1 → Fin d) (Fin 1 → Fin d) ℂ := fun j => (ρ j).submatrix ea ea
        have he' : IsEnsemble p ρ' := ⟨he.1, he.2.1, fun j =>
          ⟨(he.2.2 j).1.submatrix ea, by
            change ∑ i : Fin 1 → Fin d, ρ j (ea i) (ea i) = 1
            rw [Equiv.sum_comp ea fun x => ρ j x x]
            exact (he.2.2 j).2⟩⟩
        have heq : (mpChannel B).holevo p ρ = ((mpChannel B).pow 1).holevo p ρ' := by
          unfold LChannel.holevo
          have hconst : ∀ ω : ((mpChannel B).pow 1).Ω,
              holevoOp (((mpChannel B).pow 1).out ω) p ρ' = holevoOp ((mpChannel B).out ()) p ρ := fun ω => by
            unfold holevoOp
            have hsum_sub : ∑ j, (p j : ℂ) • ρ' j = (∑ j, (p j : ℂ) • ρ j).submatrix ea ea := by
              ext x y; simp [ρ', Matrix.sum_apply, Matrix.smul_apply]
            rw [hsum_sub, hout ω, entropy_submatrix]
            congr 1
            refine Finset.sum_congr rfl fun j _ => by rw [hout ω, entropy_submatrix]
          rw [integral_congr_ae (Filter.Eventually.of_forall hconst)]
          have hprob : (((mpChannel B).pow 1).μ.real Set.univ) = 1 := by
            rw [Measure.real, measure_univ]; simp
          rw [integral_const, smul_eq_mul, hprob, one_mul]
          unfold mpChannel LChannel.ofIso
          simp [integral_dirac]
        rw [heq]
        exact le_csSup hBdd1 ⟨m, p, ρ', he', rfl⟩
      exact h1.trans (le_csSup hBddC ⟨1, le_rfl, rfl⟩)
    exact le_antisymm hle hge
  -- 3. QE = log₂ d / 2
  have hQE : QE (channelOf (krausIso (mpKraus B))) = Real.logb 2 d / 2 := by
    have hMI : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensity ρ →
        mutualInfoChannel (channelOf (krausIso (mpKraus B))) ρ = entropy ρ := fun ρ hρ => by
      unfold mutualInfoChannel
      rw [mpChannel_idTensor_purification_entropy hn B hρ]
      ring
    let ρu : Matrix (Fin d) (Fin d) ℂ := ((d : ℂ))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)
    have hρu : IsDensity ρu := by
      refine ⟨(Matrix.PosSemidef.one (n := Fin d) (R := ℂ)).smul
          (a := ((d : ℝ)⁻¹ : ℂ)) (by exact_mod_cast inv_nonneg.mpr hd_pos.le), ?_⟩
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [ρu, Matrix.trace_smul, Matrix.trace_one, hd0]
    have hEntU : entropy ρu = Real.logb 2 d := by
      have hdiag : ρu = Matrix.diagonal fun _ : Fin d => (((d : ℝ)⁻¹ : ℝ) : ℂ) := by
        ext i j; by_cases h : i = j <;> simp [ρu, h, Matrix.one_apply, Matrix.diagonal_apply]
      rw [hdiag, entropy_diagonal_real]
      unfold shannon Real.logb
      simp [Real.negMulLog, Real.log_inv]
      field_simp [hd_pos.ne']
    have hBddQ : BddAbove {v : ℝ | ∃ ρ : Matrix (Fin d) (Fin d) ℂ,
        IsDensity ρ ∧ v = mutualInfoChannel (channelOf (krausIso (mpKraus B))) ρ / 2} := by
      refine ⟨Real.logb 2 d / 2, ?_⟩
      rintro v ⟨ρ, hρ, rfl⟩
      rw [hMI ρ hρ]
      have hle := (entropy_bounds_of_density hρ).2
      rw [Fintype.card_fin] at hle
      linarith
    unfold QE
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, ρu, hρu, rfl⟩ ?_
      rintro v ⟨ρ, hρ, rfl⟩
      rw [hMI ρ hρ]
      have hle := (entropy_bounds_of_density hρ).2
      rw [Fintype.card_fin] at hle
      linarith
    · rw [← hEntU, ← hMI ρu hρu]
      exact le_csSup hBddQ ⟨ρu, hρu, rfl⟩
  exact ⟨hchi_le4, hcapC, hQE⟩
