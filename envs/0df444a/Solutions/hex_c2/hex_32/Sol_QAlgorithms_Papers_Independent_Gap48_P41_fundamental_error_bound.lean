-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P41.fundamental_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:51:01.115212+00:00
-- url     : https://prove2.me/submissions/8a5a9dd1-7a80-497e-a9f4-8346e34331be

import Definitions.hex_34.hex_67.Def_QAlgorithms_Papers_Independent_Gap48_P41

noncomputable section

open scoped Matrix ComplexOrder ComplexConjugate MatrixOrder
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P60 (Mat copies)
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower)
open QAlgorithms.Papers.Independent.Dependency50.P28 (tr SupportLE typeI accept)
open QAlgorithms.Papers.Independent.Claimed50.P15 (legendre)
open QAlgorithms.Papers.Independent.Gap48.P41 (petzPsi petzPhi)

namespace FundamentalErrorBound

variable {I : Type} [Fintype I] [DecidableEq I]

private def diag (a : I → ℝ) : Mat I := diagonal fun i => (a i : ℂ)

private def conjU (U : unitaryGroup I ℂ) (X : Mat I) : Mat I :=
  Unitary.conjStarAlgAut ℝ (Mat I) U X

private lemma conjU_eq (U : unitaryGroup I ℂ) (X : Mat I) :
    conjU U X = (U : Mat I) * X * (U : Mat I)ᴴ := rfl

private lemma conjU_psd (U : unitaryGroup I ℂ) {X : Mat I} (hX : X.PosSemidef) :
    (conjU U X).PosSemidef := by
  rw [conjU_eq]
  exact hX.mul_mul_conjTranspose_same _

private lemma tr_conjU (U : unitaryGroup I ℂ) (X : Mat I) : tr (conjU U X) = tr X := by
  rw [tr, tr, conjU_eq, Matrix.trace_mul_comm, ← mul_assoc]
  change ((star (U : Mat I) * (U : Mat I)) * X).trace.re = _
  rw [Unitary.coe_star_mul_self, one_mul]

omit [DecidableEq I] in
private lemma tr_eq_sum (X : Mat I) : tr X = ∑ i, (X i i).re := by
  change (∑ i, X i i).re = _
  exact map_sum Complex.reCLM _ _

private lemma tr_diag (a : I → ℝ) : tr (diag a) = ∑ i, a i := by
  simp [tr_eq_sum, diag]

omit [Fintype I] in
private lemma psd_diag (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) : (diag a).PosSemidef := by
  rw [diag, Matrix.posSemidef_diagonal_iff]
  intro i
  exact RCLike.ofReal_nonneg.mpr (ha i)

private lemma spectral {X : Mat I} (hX : X.PosSemidef) :
    X = conjU hX.1.eigenvectorUnitary (diag hX.1.eigenvalues) := by
  exact hX.1.spectral_theorem

private lemma cfc_conjU (U : unitaryGroup I ℂ) {X : Mat I} (hX : X.PosSemidef)
    (f : ℝ → ℝ) : cfc f (conjU U X) = conjU U (cfc f X) := by
  let F := (Unitary.conjStarAlgAut ℝ (Mat I) U).toStarAlgHom
  exact (F.map_cfc f X ((Set.toFinite _).continuousOn _) (by
    change Continuous F.toAlgHom.toLinearMap
    exact LinearMap.continuous_of_finiteDimensional _) hX.1.isSelfAdjoint
    (conjU_psd U hX).1.isSelfAdjoint).symm

private def diagHom : (I → ℝ) →⋆ₐ[ℝ] Mat I where
  toFun := diag
  map_one' := by simp [diag, ← Matrix.diagonal_one]
  map_mul' a b := by simp [diag, Matrix.diagonal_mul_diagonal, Pi.mul_apply]
  map_zero' := by simp [diag]
  map_add' a b := by simp [diag, ← Matrix.diagonal_add, Pi.add_apply]
  commutes' r := by
    ext i j
    by_cases h : i = j <;> simp [diag, Matrix.diagonal, Matrix.algebraMap_matrix_apply, h]
  map_star' a := by simp [diag, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Pi.star_apply]

private lemma cfc_diag (a : I → ℝ) (f : ℝ → ℝ) :
    cfc f (diag a) = diag (fun i => f (a i)) := by
  let A := diag a
  have hA : IsSelfAdjoint A := by
    simp [A, IsSelfAdjoint, diag, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  have ha (i : I) : a i ∈ spectrum ℝ A := by
    apply spectrum.of_algebraMap_mem ℂ
    change (a i : ℂ) ∈ spectrum ℂ (diagonal fun j => (a j : ℂ))
    rw [spectrum_diagonal]
    exact ⟨i, rfl⟩
  let ev : C(spectrum ℝ A, ℝ) →⋆ₐ[ℝ] (I → ℝ) :=
    { toFun := fun f i => f ⟨a i, ha i⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_star' := fun _ => rfl }
  let F : C(spectrum ℝ A, ℝ) →⋆ₐ[ℝ] Mat I := diagHom.comp ev
  have hF : Continuous F := by
    change Continuous (fun f : C(spectrum ℝ A, ℝ) => diag (fun i => f ⟨a i, ha i⟩))
    have hdiag : Continuous (diagHom : (I → ℝ) →⋆ₐ[ℝ] Mat I) := by
      change Continuous (diagHom (I := I)).toAlgHom.toLinearMap
      exact LinearMap.continuous_of_finiteDimensional _
    exact hdiag.comp (continuous_pi fun i => continuous_eval_const (⟨a i, ha i⟩ : spectrum ℝ A))
  rw [cfc_apply f A hA ((Set.toFinite _).continuousOn _),
    cfcHom_eq_of_continuous_of_map_id hA F hF rfl]
  rfl

omit [DecidableEq I] in
private lemma copies_mul (n : ℕ) (A B : Mat I) : copies n (A * B) = copies n A * copies n B := by
  ext x y
  simp only [copies, Matrix.of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun k j => A (x k) j * B j (y k))

omit [Fintype I] in
private lemma copies_diag (n : ℕ) (a : I → ℝ) :
    copies n (diag a) = diag (fun x => ∏ k, a (x k)) := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [copies, diag, Complex.ofReal_prod]
  · have hxy : ∃ k, x k ≠ y k := by
      by_contra! hnone
      exact h (funext hnone)
    obtain ⟨k, hk⟩ := hxy
    simp only [diag, Matrix.diagonal_apply_ne _ h, copies, Matrix.of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.diagonal_apply_ne _ hk)

omit [Fintype I] [DecidableEq I] in
private lemma copies_conjTranspose (n : ℕ) (A : Mat I) :
    copies n Aᴴ = (copies n A)ᴴ := by
  ext i j
  simp only [copies, Matrix.of_apply, Matrix.conjTranspose_apply, Complex.star_def, map_prod]

omit [Fintype I] in
private lemma copies_one (n : ℕ) : copies n (1 : Mat I) = 1 := by
  have h (I : Type) [DecidableEq I] : diag (fun _ : I => 1) = (1 : Mat I) := by
    simp [diag, ← Matrix.diagonal_one]
  rw [← h I, copies_diag]
  simpa using h (Fin n → I)

private def copiesU (n : ℕ) (U : unitaryGroup I ℂ) : unitaryGroup (Fin n → I) ℂ :=
  ⟨copies n (U : Mat I), Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose, ← copies_conjTranspose, ← copies_mul,
      show (U : Mat I) * (U : Mat I)ᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U.2, copies_one])⟩

private lemma copies_conjU (n : ℕ) (U : unitaryGroup I ℂ) (A : Mat I) :
    copies n (conjU U A) = conjU (copiesU n U) (copies n A) := by
  simp only [conjU_eq, copies_mul, copies_conjTranspose, copiesU]

private def powerCoeff (x t : ℝ) : ℝ := if x = 0 then 0 else x ^ t

private lemma powerCoeff_nonneg {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    0 ≤ powerCoeff x t := by
  unfold powerCoeff
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg hx t

private lemma continuous_powerCoeff (x : ℝ) (hx : 0 ≤ x) :
    Continuous (powerCoeff x) := by
  change Continuous (fun t => powerCoeff x t)
  by_cases h : x = 0
  · simpa [powerCoeff, h] using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
  simpa only [powerCoeff, if_neg h, Real.rpow_def_of_pos hp, Function.comp_def] using
    (Real.continuous_exp.comp (continuous_const.mul continuous_id) :
      Continuous fun t : ℝ => Real.exp (Real.log x * t))

private lemma powerCoeff_prod {J : Type} (s : Finset J) (a : J → ℝ)
    (ha : ∀ j ∈ s, 0 ≤ a j) (t : ℝ) :
    powerCoeff (∏ j ∈ s, a j) t = ∏ j ∈ s, powerCoeff (a j) t := by
  classical
  by_cases h : ∃ j ∈ s, a j = 0
  · obtain ⟨j, hj, hzero⟩ := h
    rw [Finset.prod_eq_zero hj hzero, Finset.prod_eq_zero hj (by simp [powerCoeff, hzero])]
    simp [powerCoeff]
  · have hne : ∀ j ∈ s, a j ≠ 0 := fun j hj hz => h ⟨j, hj, hz⟩
    rw [powerCoeff, if_neg (Finset.prod_ne_zero_iff.mpr hne), ← Real.finsetProd_rpow _ _ ha]
    exact Finset.prod_congr rfl fun j hj => by simp [powerCoeff, hne j hj]

private lemma supportPower_conj_diag (U : unitaryGroup I ℂ) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (t : ℝ) :
    supportPower (conjU U (diag a)) t = conjU U (diag fun i => powerCoeff (a i) t) := by
  rw [supportPower, cfc_conjU U (psd_diag a ha), cfc_diag]
  rfl

private lemma copies_supportPower (n : ℕ) {A : Mat I} (hA : A.PosSemidef) (t : ℝ) :
    supportPower (copies n A) t = copies n (supportPower A t) := by
  rw [spectral hA, copies_conjU, copies_diag,
    supportPower_conj_diag _ _ (fun i => Finset.prod_nonneg fun k _ => hA.eigenvalues_nonneg (i k)),
    supportPower_conj_diag _ _ hA.eigenvalues_nonneg, copies_conjU, copies_diag]
  exact congrArg (fun a => conjU (copiesU n hA.1.eigenvectorUnitary) (diag a))
    (funext fun i => powerCoeff_prod _ _ (fun k _ => hA.eigenvalues_nonneg (i k)) t)

omit [DecidableEq I] in
private lemma trace_copies (n : ℕ) (A : Mat I) : (copies n A).trace = A.trace ^ n := by
  simpa only [Matrix.trace, Matrix.diag, copies, Matrix.of_apply] using
    (Fintype.sum_pow (fun i => A i i) n).symm

private lemma unitary_left (U : unitaryGroup I ℂ) : (U : Mat I)ᴴ * (U : Mat I) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma unitary_right (U : unitaryGroup I ℂ) : (U : Mat I) * (U : Mat I)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.2

private lemma tr_conj_mul (U : unitaryGroup I ℂ) (D E : Mat I) :
    tr (conjU U D * E) = tr (D * ((U : Mat I)ᴴ * E * (U : Mat I))) := by
  rw [conjU_eq, mul_assoc, mul_assoc, tr, tr, Matrix.trace_mul_comm (U : Mat I)]
  simp only [mul_assoc]

private lemma tr_diag_mul_cross (a b : I → ℝ) (X Y : Mat I) :
    tr (diag a * (Xᴴ * diag b * Y)) =
      ∑ p : I × I, a p.2 * b p.1 * (conj (X p.1 p.2) * Y p.1 p.2).re := by
  rw [tr_eq_sum, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag, Matrix.diagonal_mul, Matrix.mul_apply, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Xᴴ * diag b) i j = conj (X j i) * (b j : ℂ) by
    simp [diag, Matrix.mul_diagonal, Matrix.conjTranspose_apply]]
  rw [show (a i : ℂ) * (conj (X j i) * (b j : ℂ) * Y j i) =
      (↑(a i * b j) : ℂ) * (conj (X j i) * Y j i) by push_cast; ring]
  simp

private lemma tr_diag_gram (a : I → ℝ) (X : Mat I) :
    tr (diag a * (Xᴴ * X)) = ∑ p : I × I, a p.2 * Complex.normSq (X p.1 p.2) := by
  have h := tr_diag_mul_cross a (fun _ => 1) X X
  have hdiag : diag (fun _ : I => 1) = 1 := by simp [diag, ← Matrix.diagonal_one]
  simpa only [hdiag, mul_one, mul_comm (conj _), Complex.mul_conj, Complex.ofReal_re] using h

private lemma tr_conj_diag_product (U V : unitaryGroup I ℂ) (a b : I → ℝ) :
    tr (conjU U (diag a) * conjU V (diag b)) =
      ∑ p : I × I, a p.2 * b p.1 * Complex.normSq (((V : Mat I)ᴴ * (U : Mat I)) p.1 p.2) := by
  rw [tr_conj_mul, conjU_eq]
  rw [show (U : Mat I)ᴴ * ((V : Mat I) * diag b * (V : Mat I)ᴴ) * (U : Mat I) =
      ((V : Mat I)ᴴ * (U : Mat I))ᴴ * diag b * ((V : Mat I)ᴴ * (U : Mat I)) by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [mul_assoc]]
  simpa only [mul_comm (conj _), Complex.mul_conj, Complex.ofReal_re] using
    tr_diag_mul_cross a b ((V : Mat I)ᴴ * (U : Mat I)) ((V : Mat I)ᴴ * (U : Mat I))

private def moment (a b : I → ℝ) (W : Mat I) (s : ℝ) : ℝ :=
  ∑ p : I × I, powerCoeff (a p.2) (1 + s) * powerCoeff (b p.1) (-s) *
    Complex.normSq (W p.1 p.2)

private lemma tr_supportPowers (U V : unitaryGroup I ℂ) (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (s : ℝ) :
    tr (supportPower (conjU U (diag a)) (1+s) * supportPower (conjU V (diag b)) (-s)) =
      moment a b ((V : Mat I)ᴴ * (U : Mat I)) s := by
  rw [supportPower_conj_diag U a ha, supportPower_conj_diag V b hb, tr_conj_diag_product]
  rfl

omit [DecidableEq I] in
private lemma continuous_moment (a b : I → ℝ) (W : Mat I)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) : Continuous (moment a b W) := by
  unfold moment
  exact continuous_finsetSum _ fun p _ =>
    (((continuous_powerCoeff (a p.2) (ha p.2)).comp (continuous_const.add continuous_id)).mul
      ((continuous_powerCoeff (b p.1) (hb p.1)).comp continuous_id.neg)).mul continuous_const

private lemma spectral_support {R S : Mat I} (hR : R.PosSemidef) (hS : S.PosSemidef)
    (h : SupportLE R S) (i j : I) (hj : hS.1.eigenvalues j = 0) :
    hR.1.eigenvalues i = 0 ∨
      ((hS.1.eigenvectorUnitary : Mat I)ᴴ * (hR.1.eigenvectorUnitary : Mat I)) j i = 0 := by
  let U : unitaryGroup I ℂ := hR.1.eigenvectorUnitary
  let V : unitaryGroup I ℂ := hS.1.eigenvectorUnitary
  let a := hR.1.eigenvalues
  have hSv : S *ᵥ Matrix.col (V : Mat I) j = 0 := by
    rw [show Matrix.col (V : Mat I) j = ⇑(hS.1.eigenvectorBasis j) from rfl,
      hS.1.mulVec_eigenvectorBasis, hj, zero_smul]
  have hRv : R *ᵥ Matrix.col (V : Mat I) j = 0 := h hSv
  have hz : ((U : Mat I)ᴴ * (R * (V : Mat I))) i j = 0 := by
    have he : (R * (V : Mat I)) *ᵥ Pi.single j 1 = 0 := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, hRv]
    have he' : ((U : Mat I)ᴴ * (R * (V : Mat I))) *ᵥ Pi.single j 1 = 0 := by
      rw [← Matrix.mulVec_mulVec, he, Matrix.mulVec_zero]
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] using congrFun he' i
  rw [spectral hR, conjU_eq] at hz
  change ((U : Mat I)ᴴ * ((U : Mat I) * diag a * (U : Mat I)ᴴ * (V : Mat I))) i j = 0 at hz
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary_left,
    one_mul, Matrix.mul_assoc, diag, Matrix.diagonal_mul, mul_eq_zero] at hz
  change a i = 0 ∨ ((V : Mat I)ᴴ * (U : Mat I)) j i = 0
  rcases hz with hz | hz
  · exact Or.inl (Complex.ofReal_eq_zero.mp hz)
  · right
    have hc : ((V : Mat I)ᴴ * (U : Mat I)) = ((U : Mat I)ᴴ * (V : Mat I))ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hc, Matrix.conjTranspose_apply, hz, star_zero]

private lemma tr_conj_diag_nonneg (U : unitaryGroup I ℂ) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) {E : Mat I} (hE : E.PosSemidef) :
    0 ≤ tr (conjU U (diag a) * E) := by
  have hpos := hE.conjTranspose_mul_mul_same (U : Mat I)
  rw [tr_conj_mul, tr_eq_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [diag, Matrix.diagonal_mul, Complex.re_ofReal_mul]
  exact mul_nonneg (ha i) (Complex.re_le_re hpos.diag_nonneg)

omit [DecidableEq I] in
private lemma tr_mul_sub (B E F : Mat I) : tr (B * (E - F)) = tr (B * E) - tr (B * F) := by
  rw [mul_sub, tr, tr, tr, Matrix.trace_sub, Complex.sub_re]

private lemma effect_sq_le (A : Mat I) (hA : IsEffect A) : (A - A * A).PosSemidef := by
  have hc : Commute A (1 - A) := (Commute.one_right A).sub_right (Commute.refl A)
  simpa only [mul_sub, mul_one] using (Commute.mul_nonneg hA.1.nonneg hA.2.nonneg hc).posSemidef

private lemma tr_effect_expansion (U V : unitaryGroup I ℂ) (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (A : Mat I) (hA : IsEffect A) :
    let W := (V : Mat I)ᴴ * (U : Mat I)
    let Z := (V : Mat I)ᴴ * A * (U : Mat I)
    tr (conjU U (diag a) * A) =
      (∑ p : I × I, a p.2 * (conj (W p.1 p.2) * Z p.1 p.2).re) ∧
    (∑ p : I × I, a p.2 * Complex.normSq (Z p.1 p.2)) ≤ tr (conjU U (diag a) * A) ∧
    (∑ p : I × I, b p.1 * Complex.normSq (Z p.1 p.2)) ≤ tr (conjU V (diag b) * A) := by
  intro W Z
  have hWZ : Wᴴ * Z = (U : Mat I)ᴴ * A * (U : Mat I) := by
    dsimp [W, Z]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [mul_assoc, ← mul_assoc (V : Mat I) ((V : Mat I)ᴴ), unitary_right, one_mul]
  have hZZ : Zᴴ * Z = (U : Mat I)ᴴ * (A * A) * (U : Mat I) := by
    dsimp [Z]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA.1.isHermitian.eq, mul_assoc, ← mul_assoc (V : Mat I) ((V : Mat I)ᴴ), unitary_right, one_mul]
  have hZZ' : Z * Zᴴ = (V : Mat I)ᴴ * (A * A) * (V : Mat I) := by
    dsimp [Z]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA.1.isHermitian.eq, mul_assoc, ← mul_assoc (U : Mat I) ((U : Mat I)ᴴ), unitary_right, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · have h := tr_diag_mul_cross a (fun _ => 1) W Z
    have hdiag : diag (fun _ : I => 1) = 1 := by simp [diag, ← Matrix.diagonal_one]
    simpa only [tr_conj_mul, hdiag, mul_one, hWZ] using h
  · rw [← tr_diag_gram, hZZ, ← tr_conj_mul]
    rw [← sub_nonneg, ← tr_mul_sub]
    exact tr_conj_diag_nonneg U a ha (effect_sq_le A hA)
  · have he : (∑ p : I × I, b p.1 * Complex.normSq (Z p.1 p.2)) =
        ∑ p : I × I, b p.2 * Complex.normSq (Zᴴ p.1 p.2) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_conj]
    rw [he, ← tr_diag_gram, Matrix.conjTranspose_conjTranspose, hZZ', ← tr_conj_mul]
    rw [← sub_nonneg, ← tr_mul_sub]
    exact tr_conj_diag_nonneg V b hb (effect_sq_le A hA)

private lemma moment_positive (U V : unitaryGroup I ℂ) (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (ht : tr (conjU U (diag a)) = 1)
    (hs : ∀ i j, b j = 0 → a i = 0 ∨ ((V : Mat I)ᴴ * (U : Mat I)) j i = 0)
    (s : ℝ) : 0 < moment a b ((V : Mat I)ᴴ * (U : Mat I)) s := by
  let W := (V : Mat I)ᴴ * (U : Mat I)
  have he : Wᴴ * W = 1 := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [mul_assoc, ← mul_assoc (V : Mat I) ((V : Mat I)ᴴ), unitary_right, one_mul, unitary_left]
  have hsum : (∑ p : I × I, a p.2 * Complex.normSq (W p.1 p.2)) = 1 := by
    rw [← tr_diag_gram, he, mul_one, ← tr_conjU U, ht]
  have hex : ∃ p : I × I, 0 < a p.2 * Complex.normSq (W p.1 p.2) := by
    by_contra! h
    have h' := Finset.sum_nonpos fun (p : I × I) (_ : p ∈ Finset.univ) => h p
    linarith
  obtain ⟨p, hp⟩ := hex
  have hap : 0 < a p.2 := by
    by_contra! h
    exact (not_le_of_gt hp) (mul_nonpos_of_nonpos_of_nonneg h (Complex.normSq_nonneg _))
  have hwp : 0 < Complex.normSq (W p.1 p.2) := by
    by_contra! h
    exact (not_le_of_gt hp) (mul_nonpos_of_nonneg_of_nonpos hap.le h)
  have hbp : 0 < b p.1 := by
    refine lt_of_le_of_ne (hb _) fun hz => ?_
    rcases hs p.2 p.1 hz.symm with h | h
    · exact hap.ne' h
    · exact hwp.ne' (by simp [W, h])
  unfold moment
  apply Finset.sum_pos' (fun j _ => mul_nonneg
    (mul_nonneg (powerCoeff_nonneg (ha j.2) _) (powerCoeff_nonneg (hb j.1) _))
      (Complex.normSq_nonneg _))
  refine ⟨p, Finset.mem_univ _, ?_⟩
  simp only [powerCoeff, if_neg hap.ne', if_neg hbp.ne']
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hap _) (Real.rpow_pos_of_pos hbp _)) hwp

/-- A pointwise weighted Cauchy–Schwarz estimate with the threshold absorbed into
    the weighted arithmetic mean of the two eigenvalues. -/
private lemma cross_sq_bound (a b k s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (w z : ℂ) (hsupp : b = 0 → a = 0 ∨ w = 0) :
    (a * (conj w * z).re)^2 ≤
      (powerCoeff a (1+s) * powerCoeff b (-s) * Complex.normSq w) *
        (k ^ (-s) * ((1-s) * a + s * k * b) * Complex.normSq z) := by
  by_cases ha0 : a = 0
  · simp [ha0, powerCoeff]
  by_cases hb0 : b = 0
  · have hw := (hsupp hb0).resolve_left ha0
    simp [hb0, hw, powerCoeff]
  have hap := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbp := lt_of_le_of_ne hb (Ne.symm hb0)
  have hGM := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hs₁) hs₀ ha
    (mul_nonneg hk.le hb) (show 1-s+s=1 by ring)
  have hc : a ^ (1+s) * b ^ (-s) * k ^ (-s) * (a ^ (1-s) * (k*b) ^ s) = a^2 := by
    rw [Real.mul_rpow hk.le hb]
    calc
      _ = a ^ ((1+s)+(1-s)) * b ^ (-s+s) * k ^ (-s+s) := by
        rw [Real.rpow_add hap (1+s) (1-s), Real.rpow_add hbp (-s) s, Real.rpow_add hk (-s) s]
        ring
      _ = a^2 := by
        rw [show (1:ℝ)+s+(1-s)=2 by ring, neg_add_cancel]
        simp
  have hcomplex : ((conj w * z).re)^2 ≤ Complex.normSq w * Complex.normSq z := by
    simpa only [pow_two, Complex.normSq_mul, Complex.normSq_conj] using
      Complex.re_sq_le_normSq (conj w * z)
  simp only [powerCoeff, if_neg ha0, if_neg hb0]
  calc
    _ = a^2 * ((conj w * z).re)^2 := mul_pow ..
    _ ≤ a^2 * (Complex.normSq w * Complex.normSq z) :=
      mul_le_mul_of_nonneg_left hcomplex (sq_nonneg a)
    _ = (a ^ (1+s) * b ^ (-s) * Complex.normSq w) *
        (k ^ (-s) * (a ^ (1-s) * (k*b)^s) * Complex.normSq z) := by rw [← hc]; ring
    _ ≤ _ := by
      rw [mul_assoc s k b]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hGM (Real.rpow_nonneg hk.le _)) (Complex.normSq_nonneg z))
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _))
          (Complex.normSq_nonneg w))

private lemma trace_test_bound (U V : unitaryGroup I ℂ) (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hsupp : ∀ i j, b j = 0 → a i = 0 ∨ ((V : Mat I)ᴴ * (U : Mat I)) j i = 0)
    (A : Mat I) (hA : IsEffect A) (k s : ℝ) (hk : 0 < k) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    tr (conjU U (diag a) * A) ≤
      k ^ (-s) * moment a b ((V : Mat I)ᴴ * (U : Mat I)) s +
      k * tr (conjU V (diag b) * A) := by
  let W := (V : Mat I)ᴴ * (U : Mat I)
  let Z := (V : Mat I)ᴴ * A * (U : Mat I)
  let p := tr (conjU U (diag a) * A)
  let q := tr (conjU V (diag b) * A)
  let c := moment a b W s
  change p ≤ k ^ (-s) * c + k*q
  let r (ij : I × I) := a ij.2 * (conj (W ij.1 ij.2) * Z ij.1 ij.2).re
  let f (ij : I × I) := powerCoeff (a ij.2) (1+s) * powerCoeff (b ij.1) (-s) *
    Complex.normSq (W ij.1 ij.2)
  let g (ij : I × I) := k ^ (-s) * ((1-s)*a ij.2 + s*k*b ij.1) *
    Complex.normSq (Z ij.1 ij.2)
  have hf (ij : I × I) : 0 ≤ f ij := by
    exact mul_nonneg (mul_nonneg (powerCoeff_nonneg (ha _) _)
      (powerCoeff_nonneg (hb _) _)) (Complex.normSq_nonneg _)
  have hg (ij : I × I) : 0 ≤ g ij := by
    dsimp [g]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hk.le _) (add_nonneg
      (mul_nonneg (sub_nonneg.mpr hs₁) (ha _)) (mul_nonneg (mul_nonneg hs₀ hk.le) (hb _))))
      (Complex.normSq_nonneg _)
  have hc : 0 ≤ c := Finset.sum_nonneg fun ij _ => hf ij
  by_cases hpq : p ≤ k*q
  · have hkc := mul_nonneg (Real.rpow_nonneg hk.le (-s)) hc
    linarith
  have hpq' : k*q ≤ p := le_of_lt (lt_of_not_ge hpq)
  have hp : 0 < p := lt_of_le_of_lt
    (mul_nonneg hk.le (tr_conj_diag_nonneg V b hb hA.1)) (lt_of_not_ge hpq)
  obtain ⟨hp_sum, ha_sum, hb_sum⟩ := tr_effect_expansion U V a b ha hb A hA
  have hp_sum' : p = ∑ ij, r ij := hp_sum
  have hgsum : (∑ ij, g ij) ≤ k ^ (-s) * p := by
    dsimp [g]
    simp only [mul_assoc (k ^ (-s)), ← Finset.mul_sum, add_mul, Finset.sum_add_distrib,
      mul_assoc (1-s), mul_assoc (s*k), ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hk.le _)
    have he : (1-s)*p + (s*k)*q ≤ p := by
      have h := mul_le_mul_of_nonneg_left hpq' hs₀
      nlinarith only [h]
    apply le_trans _ he
    exact add_le_add (mul_le_mul_of_nonneg_left ha_sum (sub_nonneg.mpr hs₁))
      (mul_le_mul_of_nonneg_left hb_sum (mul_nonneg hs₀ hk.le))
  have hcs : p^2 ≤ c * ∑ ij, g ij := by
    rw [hp_sum']
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun ij _ => hf ij) (fun ij _ => hg ij)
      (fun ij _ => cross_sq_bound _ _ _ _ (ha _) (hb _) hk hs₀ hs₁ _ _ (hsupp _ _))
  have hmul := hcs.trans (mul_le_mul_of_nonneg_left hgsum hc)
  have hp_bound : p ≤ k ^ (-s) * c := by
    apply le_of_mul_le_mul_right _ hp
    calc
      p*p = p^2 := (sq p).symm
      _ ≤ c * (k^(-s) * p) := hmul
      _ = (k^(-s)*c)*p := by ring
  have hq := mul_nonneg hk.le (tr_conj_diag_nonneg V b hb hA.1)
  linarith

omit [DecidableEq I] in
private lemma real_trace_pow (A : Mat I) (hreal : (↑(tr A) : ℂ) = A.trace) (n : ℕ) :
    tr (copies n A) = tr A ^ n := by
  change (copies n A).trace.re = _
  rw [trace_copies, ← hreal, ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma supportPower_product_trace_real (U V : unitaryGroup I ℂ)
    (a b : I → ℝ) : (↑(tr (conjU U (diag a) * conjU V (diag b))) : ℂ) =
      (conjU U (diag a) * conjU V (diag b)).trace := by
  have hh (U : unitaryGroup I ℂ) (a : I → ℝ) : (conjU U (diag a))ᴴ = conjU U (diag a) := by
    rw [conjU_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ← mul_assoc]
    simp [diag, Matrix.diagonal_conjTranspose, Pi.star_def]
  apply Complex.conj_eq_iff_re.mp
  rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hh, hh,
    Matrix.trace_mul_comm]

private lemma tensor_support_zero (n : ℕ) (U V : unitaryGroup I ℂ) (a b : I → ℝ)
    (h : ∀ i j, b j = 0 → a i = 0 ∨ ((V : Mat I)ᴴ * (U : Mat I)) j i = 0)
    (i j : Fin n → I) (hj : (∏ k, b (j k)) = 0) :
    (∏ k, a (i k)) = 0 ∨
      ((copiesU n V : Mat (Fin n → I))ᴴ * (copiesU n U : Mat (Fin n → I))) j i = 0 := by
  obtain ⟨k, hk, hz⟩ := Finset.prod_eq_zero_iff.mp hj
  rcases h (i k) (j k) hz with ha | hW
  · exact Or.inl (Finset.prod_eq_zero hk ha)
  · right
    change ((copies n (V : Mat I))ᴴ * copies n (U : Mat I)) j i = 0
    rw [← copies_conjTranspose, ← copies_mul]
    exact Finset.prod_eq_zero hk hW

end FundamentalErrorBound

open FundamentalErrorBound

variable {I : Type} [Fintype I] [DecidableEq I]

theorem solution [Nonempty I]
    (rho sigma : Mat I) (hrho : IsDensityMatrix rho) (hsigma : IsDensityMatrix sigma)
    (hsupp : SupportLE rho sigma) (n : ℕ) (hn : 0 < n) (lambda : ℝ)
    (A : Mat (Fin n → I)) (hA : IsEffect A) :
    IsGreatest ((fun s : ℝ => lambda * s - petzPsi rho sigma s) '' Set.Icc 0 1)
      (petzPhi rho sigma lambda) ∧
    1 - typeI rho n A ≤ Real.exp (-(n : ℝ) * petzPhi rho sigma lambda) +
      Real.exp ((n : ℝ) * lambda) * accept sigma n A := by
  let U := hrho.1.1.eigenvectorUnitary
  let V := hsigma.1.1.eigenvectorUnitary
  let a := hrho.1.1.eigenvalues
  let b := hsigma.1.1.eigenvalues
  let W := (V : Mat I)ᴴ * (U : Mat I)
  have ha : ∀ i, 0 ≤ a i := hrho.1.eigenvalues_nonneg
  have hb : ∀ j, 0 ≤ b j := hsigma.1.eigenvalues_nonneg
  have hR : rho = conjU U (diag a) := spectral hrho.1
  have hS : sigma = conjU V (diag b) := spectral hsigma.1
  have htr : tr rho = 1 := by rw [tr, hrho.2]; rfl
  have hzero : ∀ i j, b j = 0 → a i = 0 ∨ W j i = 0 := spectral_support hrho.1 hsigma.1 hsupp
  have hm (s : ℝ) : tr (supportPower rho (1+s) * supportPower sigma (-s)) = moment a b W s := by
    rw [hR, hS]
    exact tr_supportPowers U V a b ha hb s
  have hpos (s : ℝ) : 0 < moment a b W s :=
    moment_positive U V a b ha hb (hR ▸ htr) hzero s
  have hcPsi : Continuous (petzPsi rho sigma) := by
    have he : petzPsi rho sigma = fun s => Real.log (moment a b W s) :=
      funext fun s => congrArg Real.log (hm s)
    rw [he]
    exact (continuous_moment a b W ha hb).log (fun s => (hpos s).ne')
  let payoff := fun s : ℝ => lambda * s - petzPsi rho sigma s
  have hcompact : IsCompact (payoff '' Set.Icc 0 1) :=
    isCompact_Icc.image ((continuous_const.mul continuous_id).sub hcPsi)
  obtain ⟨v, hv⟩ := hcompact.exists_isGreatest ((Set.nonempty_Icc.mpr zero_le_one).image payoff)
  have heq : petzPhi rho sigma lambda = v := hv.csSup_eq
  refine ⟨heq.symm ▸ hv, ?_⟩
  obtain ⟨s, hs, hsv⟩ := hv.1
  have hphi : petzPhi rho sigma lambda = lambda * s - Real.log (moment a b W s) := by
    rw [heq, ← hsv]
    exact congrArg (fun x => lambda * s - x) (congrArg Real.log (hm s))
  let an (i : Fin n → I) := ∏ k, a (i k)
  let bn (j : Fin n → I) := ∏ k, b (j k)
  let Un := copiesU n U
  let Vn := copiesU n V
  have han : ∀ i, 0 ≤ an i := fun i => Finset.prod_nonneg fun k _ => ha (i k)
  have hbn : ∀ j, 0 ≤ bn j := fun j => Finset.prod_nonneg fun k _ => hb (j k)
  have hRn : copies n rho = conjU Un (diag an) := by rw [hR, copies_conjU, copies_diag]
  have hSn : copies n sigma = conjU Vn (diag bn) := by rw [hS, copies_conjU, copies_diag]
  have hmoment_block : moment an bn ((Vn : Mat (Fin n → I))ᴴ * (Un : Mat (Fin n → I))) s =
      moment a b W s ^ n := by
    rw [← tr_supportPowers Un Vn an bn han hbn, ← hRn, ← hSn,
      copies_supportPower n hrho.1, copies_supportPower n hsigma.1, ← copies_mul, ← hm s]
    apply real_trace_pow
    rw [hR, hS, supportPower_conj_diag U a ha, supportPower_conj_diag V b hb]
    exact supportPower_product_trace_real U V _ _
  have hbound := trace_test_bound Un Vn an bn han hbn (tensor_support_zero n U V a b hzero)
    A hA (Real.exp ((n : ℝ) * lambda)) s (Real.exp_pos _) hs.1 hs.2
  rw [hmoment_block, ← hRn, ← hSn] at hbound
  have hexp : Real.exp ((n : ℝ) * lambda) ^ (-s) * moment a b W s ^ n =
      Real.exp (-(n : ℝ) * petzPhi rho sigma lambda) := by
    have hn_pow : moment a b W s ^ n = Real.exp ((n : ℝ) * Real.log (moment a b W s)) := by
      rw [Real.exp_nat_mul, Real.exp_log (hpos s)]
    rw [hphi, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
      hn_pow, ← Real.exp_add]
    congr 1
    ring
  have htrace : tr (copies n rho) = 1 := by
    change (copies n rho).trace.re = 1
    simp [trace_copies, hrho.2]
  have htype : 1 - typeI rho n A = accept rho n A := by
    rw [typeI, tr_mul_sub, mul_one, htrace, sub_sub_cancel, accept]
  rw [htype, accept, accept, ← hexp]
  exact hbound
