-- Prove2me | solution 1 for SFHeisGap.theorem_1_remark
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:55:17.629784+00:00
-- url     : https://prove2.me/submissions/1513f8ca-22b9-4d0d-8fe1-f61100cad4f1

import Mathlib
import Definitions.hex_a5.hex_86.Def_SFHeisGap_Hamiltonian
import Theorems.hex_80.hex_f1.Thm_SFHeisGap_theorem_2

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace R1R

open SFHeisGap

/-! ## Sorted eigenvalues -/

theorem sort_rev (s : Multiset ℝ) : (s.sort (· ≤ ·)).reverse = s.sort (· ≥ ·) := by
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·))
  · rw [List.pairwise_reverse]
    exact Multiset.pairwise_sort s (· ≤ ·)
  · exact Multiset.pairwise_sort s (· ≥ ·)
  · apply Multiset.coe_eq_coe.mp
    rw [Multiset.coe_reverse, Multiset.sort_eq, Multiset.sort_eq]

theorem map_re (s : Multiset ℂ) : s.map Complex.re = s.map (⇑RCLike.re) := by
  apply Multiset.map_congr rfl
  intro z _
  rfl

theorem eigLam_eq {n : ℕ} (M : QOp n) (hM : M.IsHermitian) (k : ℕ)
    (hk : k < Fintype.card (Fin n → Fin 2)) : eigLam M (k + 1) = hM.eigenvalues₀ ⟨k, hk⟩ := by
  unfold eigLam eigAsc
  rw [sort_rev, map_re, hM.sort_roots_charpoly_eq_eigenvalues₀, Nat.add_sub_cancel,
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn]

theorem eigE_eq {n : ℕ} (M : QOp n) (hM : M.IsHermitian) (k : ℕ)
    (hk : k < Fintype.card (Fin n → Fin 2)) :
    eigE M (k + 1) = hM.eigenvalues₀ ⟨Fintype.card (Fin n → Fin 2) - 1 - k, by omega⟩ := by
  unfold eigE
  have : eigAsc M = (List.ofFn hM.eigenvalues₀).reverse := by
    unfold eigAsc
    rw [← List.reverse_reverse ((Multiset.map Complex.re M.charpoly.roots).sort (· ≤ ·)), sort_rev,
      map_re, hM.sort_roots_charpoly_eq_eigenvalues₀]
  rw [this, Nat.add_sub_cancel,
    List.getD_eq_getElem _ _ (by rw [List.length_reverse, List.length_ofFn]; exact hk),
    List.getElem_reverse, List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp only [List.length_ofFn]

/-! ## Rayleigh quotients -/

section ray

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rayleigh {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (w : EuclideanSpace ℂ ι) :
    RCLike.re ⟪w, toEuclideanLin M w⟫_ℂ =
      ∑ k, hM.eigenvalues₀ k *
        ‖⟪(isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace k, w⟫_ℂ‖ ^ 2 := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hM
  rw [← ((isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis
    finrank_euclideanSpace).sum_inner_mul_inner w (toEuclideanLin M w), map_sum]
  apply Finset.sum_congr rfl
  intro k _
  set b := (isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace
  have h1 : ⟪b k, toEuclideanLin M w⟫_ℂ = (hM.eigenvalues₀ k : ℂ) * ⟪b k, w⟫_ℂ := by
    rw [← hT (b k) w, (isSymmetric_toEuclideanLin_iff.mpr hM).apply_eigenvectorBasis,
      inner_smul_left, RCLike.conj_ofReal]
    rfl
  rw [h1, ← inner_conj_symm w (b k)]
  set z := ⟪b k, w⟫_ℂ
  have : (starRingEnd ℂ) z * ((hM.eigenvalues₀ k : ℂ) * z) =
      ((hM.eigenvalues₀ k * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, Complex.conj_mul']
    push_cast
    ring
  rw [this]
  rfl

theorem ray_le {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (w : EuclideanSpace ℂ ι) (c : ℝ)
    (h : ∀ k, ⟪(isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace k, w⟫_ℂ ≠ 0 →
      hM.eigenvalues₀ k ≤ c) :
    RCLike.re ⟪w, toEuclideanLin M w⟫_ℂ ≤ c * ‖w‖ ^ 2 := by
  rw [rayleigh hM, ← ((isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis
    finrank_euclideanSpace).sum_sq_norm_inner_right w, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : ⟪(isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace k, w⟫_ℂ = 0
  · simp [hk]
  · exact mul_le_mul_of_nonneg_right (h k hk) (sq_nonneg _)

theorem ray_ge {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (w : EuclideanSpace ℂ ι) (c : ℝ)
    (h : ∀ k, ⟪(isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace k, w⟫_ℂ ≠ 0 →
      c ≤ hM.eigenvalues₀ k) :
    c * ‖w‖ ^ 2 ≤ RCLike.re ⟪w, toEuclideanLin M w⟫_ℂ := by
  rw [rayleigh hM, ← ((isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis
    finrank_euclideanSpace).sum_sq_norm_inner_right w, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : ⟪(isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace k, w⟫_ℂ = 0
  · simp [hk]
  · exact mul_le_mul_of_nonneg_right (h k hk) (sq_nonneg _)

theorem ray_basis {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (k : Fin (Fintype.card ι)) :
    RCLike.re ⟪(isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace k,
      toEuclideanLin M ((isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis
        finrank_euclideanSpace k)⟫_ℂ = hM.eigenvalues₀ k := by
  set hT := isSymmetric_toEuclideanLin_iff.mpr hM
  rw [hT.apply_eigenvectorBasis, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 k]
  simp [Matrix.IsHermitian.eigenvalues₀]

/-- a unit vector in the span of two orthonormal basis vectors orthogonal to a given vector -/
theorem exists_perp {N : ℕ} (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ ι)) (i j : Fin N)
    (hij : i ≠ j) (z : EuclideanSpace ℂ ι) :
    ∃ w : EuclideanSpace ℂ ι, ‖w‖ = 1 ∧ ⟪z, w⟫_ℂ = 0 ∧ ∀ k, ⟪b k, w⟫_ℂ ≠ 0 → k = i ∨ k = j := by
  have hon := orthonormal_iff_ite.mp b.orthonormal
  set w' := ⟪z, b j⟫_ℂ • b i - ⟪z, b i⟫_ℂ • b j with hw'
  have hz : ⟪z, w'⟫_ℂ = 0 := by
    rw [hw', inner_sub_right, inner_smul_right, inner_smul_right]; ring
  have hk : ∀ k, k ≠ i → k ≠ j → ⟪b k, w'⟫_ℂ = 0 := by
    intro k hki hkj
    rw [hw', inner_sub_right, inner_smul_right, inner_smul_right, hon, hon, if_neg hki, if_neg hkj]
    ring
  by_cases h0 : w' = 0
  · have e1 : ⟪b i, w'⟫_ℂ = ⟪z, b j⟫_ℂ := by
      rw [hw', inner_sub_right, inner_smul_right, inner_smul_right, hon, hon, if_pos rfl, if_neg hij]
      ring
    rw [h0, inner_zero_right] at e1
    refine ⟨b j, b.orthonormal.1 j, e1.symm, ?_⟩
    intro k hk'
    right
    by_contra hkj
    rw [hon, if_neg hkj] at hk'
    exact hk' rfl
  · have hn : ‖w'‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    refine ⟨((‖w'‖⁻¹ : ℝ) : ℂ) • w', ?_, ?_, ?_⟩
    · rw [norm_smul]
      simp [hn]
    · rw [inner_smul_right, hz, mul_zero]
    · intro k hk'
      by_contra hc
      push Not at hc
      rw [inner_smul_right, hk k hc.1 hc.2, mul_zero] at hk'
      exact hk' rfl

end ray

/-! ## The two largest eigenvalues under a perturbation -/

theorem top_two {n : ℕ} (A H : QOp n) (hA : A.IsHermitian) (hH : H.IsHermitian) (β ε : ℝ)
    (hβ : 0 ≤ β) (hN : 2 ≤ Fintype.card (Fin n → Fin 2))
    (hE : ∀ w : EuclideanSpace ℂ (Fin n → Fin 2), ‖w‖ = 1 →
      |RCLike.re ⟪w, toEuclideanLin A w⟫_ℂ - (1 - β * RCLike.re ⟪w, toEuclideanLin H w⟫_ℂ)| ≤ ε) :
    |eigLam A 1 - (1 - β * eigE H 1)| ≤ ε ∧ |eigLam A 2 - (1 - β * eigE H 2)| ≤ ε := by
  set N := Fintype.card (Fin n → Fin 2) with hNdef
  have e1 : eigLam A 1 = hA.eigenvalues₀ ⟨0, by omega⟩ := eigLam_eq A hA 0 (by omega)
  have e2 : eigLam A 2 = hA.eigenvalues₀ ⟨1, by omega⟩ := eigLam_eq A hA 1 (by omega)
  have f1 : eigE H 1 = hH.eigenvalues₀ ⟨N - 1, by omega⟩ := by
    rw [eigE_eq H hH 0 (by omega)]
    congr 2
  have f2 : eigE H 2 = hH.eigenvalues₀ ⟨N - 2, by omega⟩ := by
    rw [eigE_eq H hH 1 (by omega)]
    congr 2
  set bA := (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace with hbA
  set bH := (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis finrank_euclideanSpace with hbH
  have antiA := hA.eigenvalues₀_antitone
  have antiH := hH.eigenvalues₀_antitone
  have honH := orthonormal_iff_ite.mp bH.orthonormal
  have honA := orthonormal_iff_ite.mp bA.orthonormal
  set i0 : Fin N := ⟨0, by omega⟩
  set i1 : Fin N := ⟨1, by omega⟩
  set j1 : Fin N := ⟨N - 1, by omega⟩
  set j2 : Fin N := ⟨N - 2, by omega⟩
  rw [e1, e2, f1, f2]
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · -- lower bound for the top eigenvalue
    have hw : ‖bH j1‖ = 1 := bH.orthonormal.1 j1
    have h1 := hE (bH j1) hw
    have h2 : RCLike.re ⟪bH j1, toEuclideanLin H (bH j1)⟫_ℂ = hH.eigenvalues₀ j1 := ray_basis hH j1
    have h3 := ray_le hA (bH j1) (hA.eigenvalues₀ i0) (fun k _ => antiA (Fin.zero_le k))
    rw [hw] at h3
    rw [h2] at h1
    have := (abs_le.mp h1).1
    nlinarith
  · -- upper bound for the top eigenvalue
    have hw : ‖bA i0‖ = 1 := bA.orthonormal.1 i0
    have h1 := hE (bA i0) hw
    have h2 : RCLike.re ⟪bA i0, toEuclideanLin A (bA i0)⟫_ℂ = hA.eigenvalues₀ i0 := ray_basis hA i0
    have h3 := ray_ge hH (bA i0) (hH.eigenvalues₀ j1) (fun k _ => antiH (by
      show k.val ≤ N - 1
      omega))
    rw [hw] at h3
    rw [h2] at h1
    have := (abs_le.mp h1).2
    nlinarith [mul_le_mul_of_nonneg_left h3 hβ]
  · -- lower bound for the second eigenvalue
    obtain ⟨w, hw1, hw2, hw3⟩ := exists_perp bH j1 j2 (by
      intro h; have := congrArg Fin.val h; simp [j1, j2] at this; omega) (bA i0)
    have h1 := hE w hw1
    have h3 := ray_le hA w (hA.eigenvalues₀ i1) (by
      intro k hk
      apply antiA
      show 1 ≤ k.val
      by_contra hk0
      have : k = i0 := Fin.ext (show k.val = 0 by omega)
      rw [this] at hk
      exact hk hw2)
    have h4 := ray_le hH w (hH.eigenvalues₀ j2) (by
      intro k hk
      apply antiH
      rcases hw3 k hk with h | h <;> rw [h] <;> simp [j1, j2] <;> omega)
    rw [hw1] at h3 h4
    have := (abs_le.mp h1).1
    nlinarith [mul_le_mul_of_nonneg_left h4 hβ]
  · -- upper bound for the second eigenvalue
    obtain ⟨w, hw1, hw2, hw3⟩ := exists_perp bA i0 i1 (by
      intro h; have := congrArg Fin.val h; simp [i0, i1] at this) (bH j1)
    have h1 := hE w hw1
    have h3 := ray_ge hA w (hA.eigenvalues₀ i1) (by
      intro k hk
      apply antiA
      rcases hw3 k hk with h | h <;> rw [h] <;> simp [i0, i1])
    have h4 := ray_ge hH w (hH.eigenvalues₀ j2) (by
      intro k hk
      apply antiH
      show k.val ≤ N - 2
      by_contra hk0
      have : k = j1 := Fin.ext (show k.val = N - 1 by have := k.isLt; omega)
      rw [this] at hk
      exact hk hw2)
    rw [hw1] at h3 h4
    have := (abs_le.mp h1).2
    nlinarith [mul_le_mul_of_nonneg_left h4 hβ]

/-! ## Perturbation of Rayleigh quotients -/

theorem toE_one {n : ℕ} (w : EuclideanSpace ℂ (Fin n → Fin 2)) :
    toEuclideanLin (1 : QOp n) w = w := by
  rw [toEuclideanLin_apply, Matrix.one_mulVec]

theorem pert_bound {n : ℕ} (A H : QOp n) (β : ℝ) (w : EuclideanSpace ℂ (Fin n → Fin 2))
    (hw : ‖w‖ = 1) :
    |RCLike.re ⟪w, toEuclideanLin A w⟫_ℂ - (1 - β * RCLike.re ⟪w, toEuclideanLin H w⟫_ℂ)| ≤
      ‖A - (1 - (β : ℂ) • H)‖ := by
  have e : RCLike.re ⟪w, toEuclideanLin A w⟫_ℂ - (1 - β * RCLike.re ⟪w, toEuclideanLin H w⟫_ℂ) =
      RCLike.re ⟪w, toEuclideanLin (A - (1 - (β : ℂ) • H)) w⟫_ℂ := by
    rw [map_sub, map_sub, map_smul, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      toE_one, inner_sub_right, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hw]
    simp
  rw [e]
  calc |RCLike.re ⟪w, toEuclideanLin (A - (1 - (β : ℂ) • H)) w⟫_ℂ|
      ≤ ‖⟪w, toEuclideanLin (A - (1 - (β : ℂ) • H)) w⟫_ℂ‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖w‖ * ‖toEuclideanLin (A - (1 - (β : ℂ) • H)) w‖ := norm_inner_le_norm _ _
    _ ≤ ‖w‖ * (‖A - (1 - (β : ℂ) • H)‖ * ‖w‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact Matrix.l2_opNorm_mulVec _ w
    _ = ‖A - (1 - (β : ℂ) • H)‖ := by rw [hw]; ring

/-! ## A logarithmic limit -/

open Filter Topology

theorem log_lim (lam ε : ℝ → ℝ) (e : ℝ)
    (hε : Tendsto (fun β => ε β / β) (𝓝[>] 0) (𝓝 0))
    (hb : ∀ᶠ β in 𝓝[>] 0, |lam β - (1 - β * e)| ≤ ε β) :
    Tendsto (fun β => -(1 / β) * Real.log (lam β)) (𝓝[>] 0) (𝓝 e) ∧
      ∀ᶠ β in 𝓝[>] 0, 0 < lam β := by
  have hpos : ∀ᶠ β in 𝓝[>] (0:ℝ), 0 < β := eventually_mem_nhdsWithin
  have hx : Tendsto (fun β => (lam β - 1) / β) (𝓝[>] 0) (𝓝 (-e)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun β => norm_nonneg _) _ hε
    filter_upwards [hb, hpos] with β h1 h2
    rw [Real.norm_eq_abs, show (lam β - 1) / β - -e = (lam β - (1 - β * e)) / β by
      field_simp; ring, abs_div, abs_of_pos h2]
    exact div_le_div_of_nonneg_right h1 h2.le
  have hid : Tendsto (fun β : ℝ => β) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hy : Tendsto lam (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun β => 1 + β * ((lam β - 1) / β)) (𝓝[>] 0) (𝓝 (1 + 0 * (-e))) :=
      tendsto_const_nhds.add (hid.mul hx)
    rw [zero_mul, add_zero] at this
    apply this.congr'
    filter_upwards [hpos] with β h2
    field_simp
    ring
  have hlpos : ∀ᶠ β in 𝓝[>] 0, 0 < lam β := hy.eventually (lt_mem_nhds one_pos)
  refine ⟨?_, hlpos⟩
  have hL : Tendsto (fun β => -((lam β - 1) / β)) (𝓝[>] 0) (𝓝 e) := by
    simpa using hx.neg
  have hU : Tendsto (fun β => -((lam β - 1) / β) / lam β) (𝓝[>] 0) (𝓝 e) := by
    have h := hx.neg.div hy one_ne_zero
    rw [neg_neg, div_one] at h
    exact h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
  · filter_upwards [hlpos, hpos] with β h1 h2
    have := Real.log_le_sub_one_of_pos h1
    have h3 : (1 / β) * Real.log (lam β) ≤ (1 / β) * (lam β - 1) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    rw [show (lam β - 1) / β = (1 / β) * (lam β - 1) by ring]
    linarith
  · filter_upwards [hlpos, hpos] with β h1 h2
    have := Real.one_sub_inv_le_log_of_pos h1
    have e1 : -((lam β - 1) / β) / lam β = -(1 / β) * (1 - (lam β)⁻¹) := by
      field_simp
    rw [e1, neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left this (by positivity)

/-! ## The total `Z` field -/

def zs {n : ℕ} (x : Fin n → Fin 2) : ℝ := ∑ i : Fin n, (1 - 2 * ((x i).val : ℝ))

theorem pauliZ_apply (a b : Fin 2) :
    pauliZ a b = if a = b then ((1 - 2 * (a.val : ℝ) : ℝ) : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauliZ] <;> norm_num

theorem sumZ_eq (n : ℕ) : sumZ n = diagonal (fun x => ((zs x : ℝ) : ℂ)) := by
  ext x y
  unfold sumZ
  rw [Matrix.sum_apply, diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, zs]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    unfold onQubit
    rw [Matrix.of_apply, if_pos (fun _ _ => rfl), pauliZ_apply, if_pos rfl]
    push_cast
    ring
  · rw [if_neg hxy]
    apply Finset.sum_eq_zero
    intro i _
    unfold onQubit
    rw [Matrix.of_apply]
    split_ifs with h
    · rw [pauliZ_apply, if_neg]
      intro hi
      apply hxy
      funext k
      by_cases hk : k = i
      · rw [hk]; exact hi
      · exact h k hk
    · rfl

theorem expZ (n : ℕ) (c : ℝ) :
    NormedSpace.exp ((c : ℂ) • sumZ n) = diagonal (fun x => ((Real.exp (c * zs x) : ℝ) : ℂ)) := by
  rw [sumZ_eq, ← diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext x
  rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  show Complex.exp ((c : ℂ) * ((zs x : ℝ) : ℂ)) = _
  rw [Complex.ofReal_exp]
  push_cast
  ring_nf

theorem sumZ_herm (n : ℕ) : (sumZ n).IsHermitian := by
  rw [sumZ_eq]
  apply isHermitian_diagonal_of_self_adjoint
  funext x
  simp [Complex.conj_ofReal]

/-! ## Squeezing by the `Z` field -/

theorem exp_zs {n : ℕ} (t : ℝ) (x : Fin n → Fin 2) :
    Real.exp (t / 2 * zs x) = Real.exp (t / 2) ^ n * ∏ i, Real.exp (-t) ^ (x i).val := by
  rw [zs, Finset.mul_sum, Real.exp_sum]
  have : ∀ i : Fin n, Real.exp (t / 2 * (1 - 2 * ((x i).val : ℝ))) =
      Real.exp (t / 2) * Real.exp (-t) ^ (x i).val := by
    intro i
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem ly_squeeze {n : ℕ} (K : QOp n) (t : ℝ) (hK : IsLY 1 (flatten K)) :
    IsLY (Real.exp t) (flatten (NormedSpace.exp (((t / 2 : ℝ) : ℂ) • sumZ n) * K *
      NormedSpace.exp (((t / 2 : ℝ) : ℂ) • sumZ n))) := by
  rw [expZ]
  intro v hv
  have key : genPoly (flatten (diagonal (fun x => ((Real.exp (t / 2 * zs x) : ℝ) : ℂ)) * K *
      diagonal (fun x => ((Real.exp (t / 2 * zs x) : ℝ) : ℂ)))) v =
      ((Real.exp (t / 2) ^ (2 * n) : ℝ) : ℂ) *
        genPoly (flatten K) (fun j => ((Real.exp (-t) : ℝ) : ℂ) * v j) := by
    unfold genPoly flatten
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, exp_zs, exp_zs]
    have hp : ∏ j : Fin (n + n), (((Real.exp (-t) : ℝ) : ℂ) * v j) ^ (w j).val =
        (∏ j : Fin (n + n), ((Real.exp (-t) : ℝ) : ℂ) ^ (w j).val) *
          ∏ j : Fin (n + n), v j ^ (w j).val := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [mul_pow]
    rw [hp, Fin.prod_univ_add (fun j => ((Real.exp (-t) : ℝ) : ℂ) ^ (w j).val)]
    push_cast
    ring
  rw [key]
  apply mul_ne_zero
  · exact_mod_cast (pow_pos (Real.exp_pos _) _).ne'
  · apply hK
    intro j
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-t) * ‖v j‖ < Real.exp (-t) * Real.exp t :=
          mul_lt_mul_of_pos_left (hv j) (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add]; simp

/-! ## Positive definiteness -/

theorem herm_X {n : ℕ} (H : QOp n) (hH : H.IsHermitian) (μ β : ℝ) :
    (-(β : ℂ) • (H + (μ : ℂ) • sumZ n)).IsHermitian := by
  have hZ := sumZ_herm n
  unfold IsHermitian at *
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_smul, hH, hZ]
  simp [Complex.conj_ofReal]

theorem posdef_A {n : ℕ} (H : QOp n) (hH : H.IsHermitian) (μ β : ℝ) :
    (NormedSpace.exp (((β * μ / 2 : ℝ) : ℂ) • sumZ n) *
      NormedSpace.exp (-(β : ℂ) • (H + (μ : ℂ) • sumZ n)) *
      NormedSpace.exp (((β * μ / 2 : ℝ) : ℂ) • sumZ n)).PosDef := by
  set X := -(β : ℂ) • (H + (μ : ℂ) • sumZ n) with hXdef
  have hX : X.IsHermitian := herm_X H hH μ β
  set Y : QOp n := ((1 / 2 : ℝ) : ℂ) • X with hYdef
  have hY : Y.IsHermitian := by
    unfold IsHermitian at *
    rw [hYdef, conjTranspose_smul, hX]
    simp [Complex.conj_ofReal]
  have hYY : Y + Y = X := by
    rw [hYdef, ← add_smul]
    norm_num
  have hK : (NormedSpace.exp X).PosDef := by
    have h1 := (Matrix.PosDef.one (n := Fin n → Fin 2) (R := ℂ)).conjTranspose_mul_mul_same
      (mulVec_injective_of_isUnit (Matrix.isUnit_exp Y))
    rw [hY.exp.eq, Matrix.mul_one, ← Matrix.exp_add_of_commute Y Y (Commute.refl Y), hYY] at h1
    exact h1
  set D := NormedSpace.exp (((β * μ / 2 : ℝ) : ℂ) • sumZ n) with hD
  have hDh : D.IsHermitian := by
    rw [hD, expZ]
    apply isHermitian_diagonal_of_self_adjoint
    funext x
    exact Complex.conj_ofReal _
  have := hK.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (Matrix.isUnit_exp
    (((β * μ / 2 : ℝ) : ℂ) • sumZ n)))
  rw [← hD, hDh.eq] at this
  exact this

/-! ## The derivative at `β = 0` -/

noncomputable def Aop {n : ℕ} (H : QOp n) (μ β : ℝ) : QOp n :=
  NormedSpace.exp (((β * μ / 2 : ℝ) : ℂ) • sumZ n) *
    NormedSpace.exp (-(β : ℂ) • (H + (μ : ℂ) • sumZ n)) *
    NormedSpace.exp (((β * μ / 2 : ℝ) : ℂ) • sumZ n)

theorem deriv_A {n : ℕ} (H : QOp n) (μ : ℝ) : HasDerivAt (fun β : ℝ => Aop H μ β) (-H) 0 := by
  set X1 : QOp n := ((μ / 2 : ℝ) : ℂ) • sumZ n with hX1
  set X2 : QOp n := -(H + (μ : ℂ) • sumZ n) with hX2
  have e1 : ∀ β : ℝ, ((β * μ / 2 : ℝ) : ℂ) • sumZ n = β • X1 := by
    intro β
    ext i j
    simp only [hX1, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  have e2 : ∀ β : ℝ, -(β : ℂ) • (H + (μ : ℂ) • sumZ n) = β • X2 := by
    intro β
    ext i j
    simp only [hX2, Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Matrix.neg_apply]
    ring
  have hf : (fun β : ℝ => Aop H μ β) =
      fun β : ℝ => NormedSpace.exp (β • X1) * NormedSpace.exp (β • X2) * NormedSpace.exp (β • X1) := by
    funext β
    unfold Aop
    rw [e1, e2]
  rw [hf]
  have d1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X1 0
  have d2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X2 0
  have := (d1.mul d2).mul d1
  refine HasDerivAt.congr_deriv this ?_
  simp only [Pi.mul_apply, zero_smul, NormedSpace.exp_zero, one_mul, mul_one]
  rw [hX1, hX2]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  push_cast
  ring

open Filter Topology in
theorem eps_lim {n : ℕ} (H : QOp n) (μ : ℝ) :
    Tendsto (fun β => ‖Aop H μ β - (1 - (β : ℂ) • H)‖ / β) (𝓝[>] 0) (𝓝 0) := by
  have hd := deriv_A H μ
  rw [hasDerivAt_iff_tendsto] at hd
  have hA0 : Aop H μ 0 = 1 := by
    unfold Aop
    simp [NormedSpace.exp_zero]
  refine (hd.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with β hβ
  have hβ' : (0 : ℝ) < β := hβ
  rw [hA0, sub_zero, Real.norm_eq_abs, abs_of_pos hβ', RCLike.real_smul_eq_coe_smul (K := ℂ),
    div_eq_inv_mul]
  congr 2
  rw [smul_neg]
  abel

theorem eigen0_pos {n : ℕ} {M : QOp n} (hM : M.PosDef) (k : Fin (Fintype.card (Fin n → Fin 2))) :
    0 < hM.1.eigenvalues₀ k := by
  have := hM.eigenvalues_pos ((Fintype.equivOfCardEq (Fintype.card_fin _)) k)
  simpa [Matrix.IsHermitian.eigenvalues] using this

end R1R

open SFHeisGap

open R1R Filter Topology in
/-- **Remark after the proof of Theorem 1** (arXiv:2607.14401v1, p. 5). -/
theorem solution {n : ℕ} (hn : 1 ≤ n) (H : QOp n) (hH : H.IsHermitian) (μ : ℝ)
    (hμ : 0 < μ) (β₀ : ℝ) (hβ₀ : 0 < β₀)
    (hLY : ∀ β ∈ Set.Icc (0 : ℝ) β₀,
      IsLY 1 (flatten (NormedSpace.exp (-(β : ℂ) • (H + (μ : ℂ) • sumZ n))))) :
    let A : ℝ → QOp n := fun β =>
      NormedSpace.exp (((β * μ / 2 : ℝ) : ℂ) • sumZ n) *
        NormedSpace.exp (-(β : ℂ) • (H + (μ : ℂ) • sumZ n)) *
        NormedSpace.exp (((β * μ / 2 : ℝ) : ℂ) • sumZ n)
    (∀ β ∈ Set.Ioc (0 : ℝ) β₀,
      (A β).PosDef ∧ IsLY (Real.exp (β * μ)) (flatten (A β)) ∧
        2 * μ ≤ -(1 / β) * Real.log (eigLam (A β) 2 / eigLam (A β) 1)) ∧
      Filter.Tendsto (fun β : ℝ => -(1 / β) * Real.log (eigLam (A β) 2 / eigLam (A β) 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (eigE H 2 - eigE H 1)) ∧
      2 * μ ≤ eigE H 2 - eigE H 1 := by
  intro A
  have hAeq : ∀ β, A β = Aop H μ β := fun β => rfl
  have hN : 2 ≤ Fintype.card (Fin n → Fin 2) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hpd : ∀ β, (A β).PosDef := fun β => posdef_A H hH μ β
  -- the bound (8) for every `β ∈ (0, β₀]`
  have part1 : ∀ β ∈ Set.Ioc (0 : ℝ) β₀,
      (A β).PosDef ∧ IsLY (Real.exp (β * μ)) (flatten (A β)) ∧
        2 * μ ≤ -(1 / β) * Real.log (eigLam (A β) 2 / eigLam (A β) 1) := by
    intro β hβ
    have hb : 0 < β := hβ.1
    have hly : IsLY (Real.exp (β * μ)) (flatten (A β)) :=
      ly_squeeze _ (β * μ) (hLY β ⟨hβ.1.le, hβ.2⟩)
    refine ⟨hpd β, hly, ?_⟩
    obtain ⟨hl1, _, hratio⟩ := SFHeisGap.theorem_2 (Real.exp (β * μ))
      (Real.one_lt_exp_iff.mpr (mul_pos hb hμ)) (A β) (hpd β).posSemidef hly
    have hratio' := hratio hn
    have hl2 : 0 < eigLam (A β) 2 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, eigLam_eq (A β) (hpd β).1 1 (by omega)]
      exact eigen0_pos (hpd β) _
    have hlog : Real.log (eigLam (A β) 2 / eigLam (A β) 1) ≤ -2 * (β * μ) := by
      calc Real.log (eigLam (A β) 2 / eigLam (A β) 1)
          ≤ Real.log (1 / Real.exp (β * μ) ^ 2) := Real.log_le_log (div_pos hl2 hl1) hratio'
        _ = -2 * (β * μ) := by
          rw [one_div, Real.log_inv, Real.log_pow, Real.log_exp]
          push_cast
          ring
    have h1 := mul_le_mul_of_nonpos_left hlog (by
      have : 0 < 1 / β := by positivity
      linarith : -(1 / β) ≤ 0)
    have h2 : -(1 / β) * (-2 * (β * μ)) = 2 * μ := by
      field_simp
    linarith
  -- eigenvalue asymptotics
  have hbound : ∀ β : ℝ, 0 ≤ β →
      |eigLam (A β) 1 - (1 - β * eigE H 1)| ≤ ‖Aop H μ β - (1 - (β : ℂ) • H)‖ ∧
        |eigLam (A β) 2 - (1 - β * eigE H 2)| ≤ ‖Aop H μ β - (1 - (β : ℂ) • H)‖ := by
    intro β hβ
    exact top_two (A β) H (hpd β).1 hH β _ hβ hN (fun w hw => pert_bound (A β) H β w hw)
  have hpos : ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < β := eventually_mem_nhdsWithin
  obtain ⟨hg1, hp1⟩ := log_lim (fun β => eigLam (A β) 1) (fun β => ‖Aop H μ β - (1 - (β : ℂ) • H)‖)
    (eigE H 1) (eps_lim H μ) (by
      filter_upwards [hpos] with β hβ
      exact (hbound β hβ.le).1)
  obtain ⟨hg2, hp2⟩ := log_lim (fun β => eigLam (A β) 2) (fun β => ‖Aop H μ β - (1 - (β : ℂ) • H)‖)
    (eigE H 2) (eps_lim H μ) (by
      filter_upwards [hpos] with β hβ
      exact (hbound β hβ.le).2)
  have hlim : Tendsto (fun β : ℝ => -(1 / β) * Real.log (eigLam (A β) 2 / eigLam (A β) 1))
      (𝓝[>] 0) (𝓝 (eigE H 2 - eigE H 1)) := by
    apply (hg2.sub hg1).congr'
    filter_upwards [hp1, hp2] with β h1 h2
    show -(1 / β) * Real.log (eigLam (A β) 2) - -(1 / β) * Real.log (eigLam (A β) 1) =
      -(1 / β) * Real.log (eigLam (A β) 2 / eigLam (A β) 1)
    rw [Real.log_div h2.ne' h1.ne']
    ring
  refine ⟨part1, hlim, ?_⟩
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT hβ₀] with β hβ
  exact (part1 β ⟨hβ.1, hβ.2.le⟩).2.2
