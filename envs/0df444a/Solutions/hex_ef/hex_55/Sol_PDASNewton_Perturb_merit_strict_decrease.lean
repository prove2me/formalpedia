-- Prove2me | solution 1 for PDASNewton.Perturb.merit_strict_decrease
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-01T21:48:22.668742+00:00
-- url     : https://prove2.me/submissions/0e9be860-6cc5-4d3e-bee3-339f130b5082

import Mathlib
import Definitions.hex_9d.hex_ca.Def_PDASNewton_Perturb_Setting

open Matrix

namespace PDASMeritSol

open PDASNewton.MMatrix

variable {n : ℕ}

lemma entry_le_oneNorm (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |K i j| ≤ PDASNewton.Perturb.oneNorm K := by
  unfold PDASNewton.Perturb.oneNorm
  have h1 : |K i j| ≤ ∑ i', |K i' j| :=
    Finset.single_le_sum (f := fun i' => |K i' j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 : (∑ i', |K i' j|).toNNReal ≤
      Finset.univ.sup (fun j : Fin n => (∑ i, |K i j|).toNNReal) :=
    Finset.le_sup (f := fun j : Fin n => (∑ i, |K i j|).toNNReal) (Finset.mem_univ j)
  calc |K i j| ≤ ∑ i', |K i' j| := h1
    _ ≤ ((∑ i', |K i' j|).toNNReal : ℝ) := Real.le_coe_toNNReal _
    _ ≤ _ := NNReal.coe_le_coe.mpr h2

/-- A principal block of an M-matrix is monotone: `M_S v ≥ 0 → v ≥ 0`. -/
lemma principal_monotone (M : Matrix (Fin n) (Fin n) ℝ) (hM : PDASNewton.Perturb.IsMMatrix M)
    (S : Finset (Fin n)) (v : S → ℝ) (hv : ∀ i, 0 ≤ (principal M S *ᵥ v) i) :
    ∀ i, 0 ≤ v i := by
  obtain ⟨hdet, hoff, hinv⟩ := hM
  set x : Fin n → ℝ := M⁻¹ *ᵥ (fun _ => 1) with hx
  have hMx : M *ᵥ x = fun _ => 1 := by
    rw [hx, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hx0 : ∀ j, 0 ≤ x j := fun j => by
    simp only [hx, mulVec, dotProduct, mul_one]
    exact Finset.sum_nonneg (fun l _ => hinv j l)
  have hxpos : ∀ j, 0 < x j := by
    intro j
    rcases (hx0 j).lt_or_eq with h | h
    · exact h
    exfalso
    have hrow : ∀ l, M⁻¹ j l = 0 := by
      have hs : ∑ l, M⁻¹ j l = 0 := by
        rw [h]; simp only [hx, mulVec, dotProduct, mul_one]
      intro l
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hinv j l)).mp hs l (Finset.mem_univ l)
    have h1 : (M⁻¹ * M) j j = 1 := by rw [nonsing_inv_mul _ hdet]; simp
    rw [mul_apply] at h1
    simp [hrow] at h1
  by_contra hneg
  push Not at hneg
  obtain ⟨i1, hi1⟩ := hneg
  haveI : Nonempty S := ⟨i1⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_min (fun i : S => v i / x i)
  set t := v i0 / x i0 with ht
  have htneg : t < 0 := lt_of_le_of_lt (hi0 i1) (div_neg_of_neg_of_pos hi1 (hxpos _))
  have hvt : ∀ j : S, t * x j ≤ v j := fun j => by
    have := hi0 j
    rwa [le_div_iff₀ (hxpos _)] at this
  have hvi0 : v i0 = t * x i0 := by rw [ht, div_mul_cancel₀ _ (hxpos _).ne']
  -- the S-part of `M x` at row i0 is at least 1
  have hSx : 1 ≤ ∑ j : S, M i0 j * x j := by
    have hrow : ∑ j, M i0 j * x j = 1 := by
      have := congrFun hMx i0; simpa [mulVec, dotProduct] using this
    rw [← Finset.sum_add_sum_compl S (fun j => M i0 j * x j)] at hrow
    rw [Finset.sum_coe_sort S (fun j => M i0 j * x j)]
    have : ∑ j ∈ Sᶜ, M i0 j * x j ≤ 0 := by
      apply Finset.sum_nonpos
      intro j hj
      have hne : (i0 : Fin n) ≠ j := by
        intro h; rw [← h] at hj; exact (Finset.mem_compl.mp hj) i0.2
      exact mul_nonpos_of_nonpos_of_nonneg (hoff _ _ hne) (hx0 j)
    linarith
  have hw : ∑ j : S, M i0 j * (v j - t * x j) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    by_cases hj : j = i0
    · subst hj; simp [hvi0]
    · have hne : (i0 : Fin n) ≠ j := fun h => hj (Subtype.ext h).symm
      exact mul_nonpos_of_nonpos_of_nonneg (hoff _ _ hne) (by linarith [hvt j])
  have hv0 := hv i0
  have hexp : (principal M S *ᵥ v) i0 =
      ∑ j : S, M i0 j * (v j - t * x j) + t * ∑ j : S, M i0 j * x j := by
    simp only [mulVec, dotProduct, PDASNewton.MMatrix.principal, submatrix_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  have : t * ∑ j : S, M i0 j * x j ≤ t := by nlinarith
  linarith

lemma principal_det (M : Matrix (Fin n) (Fin n) ℝ) (hM : PDASNewton.Perturb.IsMMatrix M)
    (S : Finset (Fin n)) : IsUnit (principal M S).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hv0
  funext i
  have h1 := principal_monotone M hM S v (fun i => by simp [hv]) i
  have h2 := principal_monotone M hM S (-v) (fun i => by simp [mulVec_neg, hv]) i
  simp at h2
  simp; linarith

lemma principal_inv_nonneg (M : Matrix (Fin n) (Fin n) ℝ) (hM : PDASNewton.Perturb.IsMMatrix M)
    (S : Finset (Fin n)) (i j : S) : 0 ≤ (principal M S)⁻¹ i j := by
  have hd := principal_det M hM S
  have h := principal_monotone M hM S ((principal M S)⁻¹ *ᵥ Pi.single j 1) (by
    intro l
    rw [mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]
    by_cases hl : l = j
    · subst hl; simp
    · simp [hl]) i
  simpa [mulVec_single] using h

end PDASMeritSol

open PDASMeritSol in
theorem solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : PDASNewton.Perturb.IsMMatrix M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : Matrix (Fin n) (Fin n) ℝ, PDASNewton.Perturb.oneNorm K < ε →
      ∀ (f ψ : Fin n → ℝ) (c : ℝ), 0 < c →
        ∀ y lam : ℕ → Fin n → ℝ, PDASNewton.Local.IsRun (M + K) f ψ c y lam →
          ∀ k, 1 ≤ k → y (k + 1) ≠ y k → ∑ i, y (k + 1) i < ∑ i, y k i := by
  set B : ℝ := ∑ S : Finset (Fin n), ∑ i : S, ∑ j : S,
    |(PDASNewton.MMatrix.principal M S)⁻¹ i j| with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨1 / (4 * (B + 1)), by positivity, ?_⟩
  intro K hK f ψ c hc y lam hrun k hk hne
  set ε : ℝ := 1 / (4 * (B + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεB : ε * B ≤ 1 / 4 := by
    rw [hε, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hKe : ∀ i j, |K i j| ≤ ε := fun i j => (entry_le_oneNorm K i j).trans hK.le
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨hA1, hact1, hin1⟩ := hrun k'
  obtain ⟨hA2, hact2, hin2⟩ := hrun (k' + 1)
  set S : Finset (Fin n) :=
    Finset.univ.filter (fun i => lam (k' + 1) i + c * (y (k' + 1) i - ψ i) ≤ 0) with hS
  set d : Fin n → ℝ := y (k' + 1 + 1) - y (k' + 1) with hd
  set e : Fin n → ℝ := lam (k' + 1 + 1) - lam (k' + 1) with he
  have hAd : (M + K) *ᵥ d + e = 0 := by
    rw [hd, he, mulVec_sub]
    have : (M + K) *ᵥ y (k' + 1 + 1) + lam (k' + 1 + 1) - ((M + K) *ᵥ y (k' + 1) + lam (k' + 1))
      = 0 := by rw [hA1, hA2, sub_self]
    rw [← this]; abel
  have hdA : ∀ j ∈ Sᶜ, d j ≤ 0 := by
    intro j hj
    simp only [hS, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      not_le] at hj
    have h2 := hact2 j hj
    simp only [hd, Pi.sub_apply, h2]
    by_cases ha : 0 < lam k' j + c * (y k' j - ψ j)
    · rw [hact1 j ha]; simp
    · have := hin1 j (not_lt.mp ha)
      rw [this] at hj
      have : 0 < y (k' + 1) j - ψ j := by
        by_contra h; push Not at h; nlinarith
      linarith
  have heS : ∀ i ∈ S, 0 ≤ e i := by
    intro i hi
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [he, Pi.sub_apply, hin2 i hi]
    by_cases ha : 0 < lam k' i + c * (y k' i - ψ i)
    · rw [hact1 i ha] at hi; simp at hi; linarith
    · rw [hin1 i (not_lt.mp ha)]; simp
  set N := (PDASNewton.MMatrix.principal M S)⁻¹ with hN
  have hNM : N * PDASNewton.MMatrix.principal M S = 1 := nonsing_inv_mul _ (principal_det M hM S)
  have hN0 : ∀ i j, 0 ≤ N i j := principal_inv_nonneg M hM S
  set x : S → ℝ := fun i => d i with hx
  set u : S → ℝ := fun i => -(∑ j ∈ Sᶜ, M i j * d j) - e i with hu
  set r : S → ℝ := fun i => -(∑ j, K i j * d j) with hr
  have hPx : PDASNewton.MMatrix.principal M S *ᵥ x = u + r := by
    funext i
    have hrow := congrFun hAd i
    simp only [mulVec, dotProduct, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
      Pi.add_apply, Pi.zero_apply] at hrow
    rw [← Finset.sum_add_sum_compl S (fun j => M i j * d j)] at hrow
    simp only [mulVec, dotProduct, PDASNewton.MMatrix.principal, submatrix_apply, hx, hu, hr,
      Pi.add_apply]
    rw [Finset.sum_coe_sort S (fun j => M i j * d j)]
    linarith
  have hxN : x = N *ᵥ u + N *ᵥ r := by
    rw [← mulVec_add, ← hPx, mulVec_mulVec, hNM, one_mulVec]
  set z := N *ᵥ u with hz
  set w := N *ᵥ r with hw
  have hu0 : ∀ l, u l ≤ 0 := by
    intro l
    have h1 : 0 ≤ ∑ j ∈ Sᶜ, M l j * d j := by
      apply Finset.sum_nonneg
      intro j hj
      have hne : (l : Fin n) ≠ j := by
        intro h; rw [← h] at hj; exact (Finset.mem_compl.mp hj) l.2
      exact mul_nonneg_of_nonpos_of_nonpos (hM.2.1 _ _ hne) (hdA j hj)
    have h2 := heS l l.2
    simp only [hu]; linarith
  have hz0 : ∀ i, z i ≤ 0 := fun i => by
    simp only [hz, mulVec, dotProduct]
    exact Finset.sum_nonpos (fun l _ => mul_nonpos_of_nonneg_of_nonpos (hN0 _ _) (hu0 l))
  set D := ∑ j, |d j| with hDdef
  have hD0 : 0 ≤ D := by positivity
  have hr' : ∀ l, |r l| ≤ ε * D := by
    intro l
    simp only [hr, abs_neg, hDdef, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hKe _ _) (abs_nonneg _)
  have hBS : ∑ i : S, ∑ l : S, |N i l| ≤ B :=
    Finset.single_le_sum (f := fun S : Finset (Fin n) => ∑ i : S, ∑ j : S,
      |(PDASNewton.MMatrix.principal M S)⁻¹ i j|) (fun _ _ => by positivity) (Finset.mem_univ S)
  have hNr : ∑ i, |w i| ≤ ε * B * D := by
    calc ∑ i, |w i| ≤ ∑ i : S, ∑ l : S, |N i l| * (ε * D) := by
          apply Finset.sum_le_sum; intro i _
          simp only [hw, mulVec, dotProduct]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hr' l) (abs_nonneg _)
      _ = (∑ i : S, ∑ l : S, |N i l|) * (ε * D) := by simp only [Finset.sum_mul]
      _ ≤ B * (ε * D) := mul_le_mul_of_nonneg_right hBS (by positivity)
      _ = ε * B * D := by ring
  set X := ∑ i : S, |x i| with hXdef
  set Y := ∑ j ∈ Sᶜ, |d j| with hYdef
  set Zs := ∑ i, |z i| with hZdef
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hZ0 : 0 ≤ Zs := by positivity
  have hDXY : D = X + Y := by
    rw [hDdef, ← Finset.sum_add_sum_compl S (fun j => |d j|), hXdef, hx,
      Finset.sum_coe_sort S (fun j => |d j|)]
  have hYd : ∑ j ∈ Sᶜ, d j = -Y := by
    rw [hYdef, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j hj
    rw [abs_of_nonpos (hdA j hj), neg_neg]
  have hsum : ∑ i, d i = ∑ i : S, x i + ∑ j ∈ Sᶜ, d j := by
    rw [← Finset.sum_add_sum_compl S (fun j => d j), hx, Finset.sum_coe_sort S (fun j => d j)]
  have hzs : ∑ i, z i = -Zs := by
    rw [hZdef, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [abs_of_nonpos (hz0 i), neg_neg]
  have hxs : ∑ i : S, x i ≤ -Zs + ε * B * D := by
    have : ∑ i : S, x i = ∑ i, z i + ∑ i, w i := by
      rw [← Finset.sum_add_distrib, hxN]; rfl
    have hw' : ∑ i, w i ≤ ∑ i, |w i| := Finset.sum_le_sum fun i _ => le_abs_self _
    linarith
  have hX : X ≤ Zs + ε * B * D := by
    have : X ≤ ∑ i, |z i| + ∑ i, |w i| := by
      rw [hXdef, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro i _
      rw [show x i = z i + w i from congrFun hxN i]
      exact abs_add_le _ _
    linarith
  have hρ0 : 0 ≤ ε * B := by positivity
  have ha : ε * B * X ≤ X / 4 := by nlinarith
  have hb : ε * B * Y ≤ Y / 4 := by nlinarith
  have hDsplit : ε * B * D = ε * B * X + ε * B * Y := by rw [hDXY]; ring
  have hgoal : ∑ i, d i < 0 := by
    by_contra hcon
    push Not at hcon
    have hZ : Zs = 0 := by linarith
    have hY : Y = 0 := by linarith
    have hXz : X = 0 := by linarith
    have hDz : D = 0 := by linarith
    apply hne
    funext j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (d j))).mp hDz j
      (Finset.mem_univ j)
    have : d j = 0 := abs_eq_zero.mp this
    simp only [hd, Pi.sub_apply] at this
    linarith
  have : ∑ i, d i = ∑ i, y (k' + 1 + 1) i - ∑ i, y (k' + 1) i := by
    rw [hd, ← Finset.sum_sub_distrib]; rfl
  linarith
