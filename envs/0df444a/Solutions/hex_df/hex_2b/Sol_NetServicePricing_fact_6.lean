-- Prove2me | solution 1 for NetServicePricing.fact_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:08:43.03116+00:00
-- url     : https://prove2.me/submissions/1984f623-ecd6-4392-abde-a9bd63fcc597

import Mathlib

open Matrix

lemma ns6_eig_le {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hnn : ∀ i j, 0 ≤ A i j) (Abar : ℝ) (hrow : ∀ i, ∑ j, A i j = Abar)
    (l : ℝ) (x : Fin n → ℝ) (hx : x ≠ 0) (hAx : A *ᵥ x = l • x) : l ≤ Abar := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hxi : 0 < |x i| := by
    by_contra h
    apply hx; funext j
    have h1 := hi j (Finset.mem_univ _)
    have : |x j| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    simpa using this
  have key : |l| * |x i| ≤ Abar * |x i| := by
    have h1 : l * x i = ∑ j, A i j * x j := by
      have := congrFun hAx i
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      linarith
    rw [← abs_mul, h1, ← hrow i, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (hnn i j)]
    exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (hnn i j)
  exact (le_abs_self l).trans (le_of_mul_le_mul_right key hxi)

theorem solution {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hsymm : A.IsSymm)
    (hnn : ∀ i j, 0 ≤ A i j) (Abar : ℝ) (hrow : ∀ i, ∑ j, A i j = Abar) :
    A *ᵥ (1 : Fin n → ℝ) = Abar • (1 : Fin n → ℝ) ∧
    Module.End.HasEigenvalue (Matrix.toLin' A) Abar ∧
    (∀ l : ℝ, Module.End.HasEigenvalue (Matrix.toLin' A) l → l ≤ Abar) ∧
    ∃ (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ) (i₀ : Fin n),
      (∀ i, A *ᵥ ⇑(v i) = lam i • ⇑(v i)) ∧ lam i₀ = Abar ∧
      ⇑(v i₀) = (1 / Real.sqrt n) • (1 : Fin n → ℝ) ∧
      ∀ i, i ≠ i₀ → ∑ j, v i₀ j * v i j = 0 := by
  have hA1 : A *ᵥ (1 : Fin n → ℝ) = Abar • (1 : Fin n → ℝ) := by
    funext i; simp [mulVec, dotProduct, hrow]
  have hne1 : (1 : Fin n → ℝ) ≠ 0 := fun h => by simpa using congrFun h ⟨0, hn⟩
  have hev : Module.End.HasEigenvalue (Matrix.toLin' A) Abar := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := 1)
    refine ⟨?_, hne1⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hA1]
  have hle : ∀ l : ℝ, Module.End.HasEigenvalue (Matrix.toLin' A) l → l ≤ Abar := by
    intro l hl
    obtain ⟨x, hx⟩ := hl.exists_hasEigenvector
    refine ns6_eig_le hn A hnn Abar hrow l x hx.2 ?_
    have := Module.End.mem_eigenspace_iff.mp hx.1
    rwa [Matrix.toLin'_apply] at this
  refine ⟨hA1, hev, hle, ?_⟩
  set J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1 with hJdef
  have hB : (A + J).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, star_trivial, Matrix.add_apply, hJdef, of_apply]
    rw [hsymm.apply i j]
  set w := hB.eigenvectorBasis with hw
  set μ := hB.eigenvalues with hμ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hJv : ∀ y : Fin n → ℝ, J *ᵥ y = (∑ j, y j) • (1 : Fin n → ℝ) := by
    intro y; funext i; simp [hJdef, mulVec, dotProduct]
  have hcol : ∀ j, ∑ i, A i j = Abar := by
    intro j; rw [← hrow j]; exact Finset.sum_congr rfl fun i _ => hsymm.apply j i
  have hsumA : ∀ y : Fin n → ℝ, ∑ i, (A *ᵥ y) i = Abar * ∑ i, y i := by
    intro y
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hcol j]
  -- each eigenvector of A + J
  have hAw : ∀ i, A *ᵥ ⇑(w i) + (∑ j, w i j) • (1 : Fin n → ℝ) = μ i • ⇑(w i) := by
    intro i
    rw [← hJv, ← add_mulVec]
    exact hB.mulVec_eigenvectorBasis i
  have hpar : ∀ i, (∑ j, w i j) ≠ 0 → ⇑(w i) = ((∑ j, w i j) / n) • (1 : Fin n → ℝ) := by
    intro i hs
    set s := ∑ j, w i j with hsdef
    have hsum := congrArg (fun y : Fin n → ℝ => ∑ k, y k) (hAw i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, hsumA,
      Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have hmu : μ i = Abar + n := by
      apply mul_right_cancel₀ hs; rw [← hsdef] at hsum; linarith
    by_contra hne
    set u : Fin n → ℝ := ⇑(w i) - (s / n) • (1 : Fin n → ℝ) with hu
    have hu0 : u ≠ 0 := fun h => hne (sub_eq_zero.mp h)
    have hAu : A *ᵥ u = (Abar + n) • u := by
      rw [hu, mulVec_sub, mulVec_smul, hA1]
      have h2 := hAw i
      rw [hmu] at h2
      funext k
      have h3 := congrFun h2 k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, Pi.sub_apply] at h3 ⊢
      field_simp
      linear_combination n * h3
    have := ns6_eig_le hn A hnn Abar hrow _ u hu0 hAu
    linarith
  have hex : ∃ i₀, (∑ j, w i₀ j) ≠ 0 := by
    by_contra hall
    push Not at hall
    set x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (1 : Fin n → ℝ)
    have h := w.sum_inner_mul_inner x x
    have hin : ∀ i, inner ℝ x (w i) = ∑ j, w i j := by
      intro i; simp [x, PiLp.inner_apply]
    simp only [hin, hall, zero_mul, Finset.sum_const_zero] at h
    have : inner ℝ x x = (n : ℝ) := by rw [PiLp.inner_apply]; simp [x]
    rw [this] at h
    linarith
  obtain ⟨i₀, hs₀⟩ := hex
  set c := (∑ j, w i₀ j) / n with hc
  have hw0 : ⇑(w i₀) = c • (1 : Fin n → ℝ) := hpar i₀ hs₀
  have hc2 : c ^ 2 * n = 1 := by
    have h1 : inner ℝ (w i₀) (w i₀) = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, w.orthonormal.1 i₀]; norm_num
    rw [PiLp.inner_apply] at h1
    have : ∀ j, (w i₀) j = c := fun j => by
      have := congrFun hw0 j; simpa using this
    simp only [this, RCLike.inner_apply, conj_trivial, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h1
    linarith
  have habs : |c| = 1 / Real.sqrt n := by
    rw [← Real.sqrt_sq_eq_abs, one_div, ← Real.sqrt_inv]
    congr 1
    field_simp
    linarith
  set lam : Fin n → ℝ := fun i => if (∑ j, w i j) = 0 then μ i else Abar with hlam
  have hlamw : ∀ i, A *ᵥ ⇑(w i) = lam i • ⇑(w i) := by
    intro i
    by_cases hs : (∑ j, w i j) = 0
    · have := hAw i
      simp only [hs, zero_smul, add_zero] at this
      simp only [hlam, hs, if_true]
      exact this
    · simp only [hlam, hs, if_false]
      rw [hpar i hs, mulVec_smul, hA1, smul_comm]
  have final : ∀ (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (ε : ℝ),
      (∀ i, ⇑(v i) = ε • ⇑(w i)) → ε * c = 1 / Real.sqrt n →
      ∃ (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ)
        (i₀ : Fin n),
        (∀ i, A *ᵥ ⇑(v i) = lam i • ⇑(v i)) ∧ lam i₀ = Abar ∧
        ⇑(v i₀) = (1 / Real.sqrt n) • (1 : Fin n → ℝ) ∧
        ∀ i, i ≠ i₀ → ∑ j, v i₀ j * v i j = 0 := by
    intro v ε hv hεc
    refine ⟨v, lam, i₀, ?_, ?_, ?_, ?_⟩
    · intro i; rw [hv i, mulVec_smul, hlamw i, smul_comm]
    · simp [hlam, hs₀]
    · rw [hv i₀, hw0, smul_smul, hεc]
    · intro i hi
      have h := v.orthonormal.2 hi.symm
      simp only at h; rw [PiLp.inner_apply] at h
      simpa [mul_comm] using h
  rcases le_or_gt 0 c with h | h
  · exact final w 1 (fun i => by simp) (by rw [one_mul, ← habs, abs_of_nonneg h])
  · refine final (w.map (LinearIsometryEquiv.neg ℝ)) (-1) (fun i => ?_)
      (by rw [← habs, abs_of_neg h]; ring)
    simp
