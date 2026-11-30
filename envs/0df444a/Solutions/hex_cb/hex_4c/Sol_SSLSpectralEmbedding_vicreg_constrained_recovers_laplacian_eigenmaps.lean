-- Prove2me | solution 1 for SSLSpectralEmbedding.vicreg_constrained_recovers_laplacian_eigenmaps
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T17:21:47.290382+00:00
-- url     : https://prove2.me/submissions/2b4fe1fd-4ef3-4b70-bf0c-cc3a7b38af56

import Mathlib
import Definitions.hex_ae.hex_34.Def_SSLSpectralEmbedding_Basic

open Matrix

namespace SSLSpectralEmbedding

theorem _root_.solution {N K : ℕ} (hKN : K + 1 ≤ N)
    (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : IsRelationMatrix G)
    (c : ℝ) (hc : 0 < c) (hdeg : ∀ i, ∑ j, G i j = c) :
    (∃ Z : Matrix (Fin N) (Fin K) ℝ, IsLESolution G Z) ∧
    ∀ ZLE : Matrix (Fin N) (Fin K) ℝ, IsLESolution G ZLE →
      varTerm (Real.sqrt (c * N) • ZLE) = 0 ∧ covTerm (Real.sqrt (c * N) • ZLE) = 0 ∧
      ∀ Z : Matrix (Fin N) (Fin K) ℝ, varTerm Z = 0 → covTerm Z = 0 →
        vicLoss α β γ G (Real.sqrt (c * N) • ZLE) ≤ invTerm γ G Z := by
  classical
  have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hd : degMat G = c • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j; by_cases h : i = j <;> simp [degMat, Matrix.diagonal_apply, Matrix.one_apply, h, hdeg]
  have normalized (Z : Matrix (Fin N) (Fin K) ℝ) (hz : IsLESolution G Z) :
      cov (Real.sqrt (c * N) • Z) = 1 := by
    have hcZ : centering N * Z = Z := by
      unfold centering
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_self]
      ext i k
      simp [Matrix.mul_apply, ← Finset.mul_sum, hz.1.2]
    have hg := hz.1.1
    rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at hg
    unfold cov
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, hcZ, smul_smul, smul_smul]
    have hs := Real.mul_self_sqrt (mul_nonneg hc.le hn.le)
    convert hg using 2 <;> field_simp <;> nlinarith only [Real.sq_sqrt (mul_nonneg hn.le hc.le)]
  have penalties (Z : Matrix (Fin N) (Fin K) ℝ) (hz : IsLESolution G Z) :
      varTerm (Real.sqrt (c * N) • Z) = 0 ∧ covTerm (Real.sqrt (c * N) • Z) = 0 := by
    unfold varTerm covTerm
    rw [normalized Z hz]
    simp +contextual [Matrix.one_apply, eq_comm]
  have de_vec {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hsym : ∀ i j, G j i = G i j)
      (z : Fin n → ℝ) :
      ∑ i, ∑ j, G i j * (z i - z j) ^ 2 =
        2 * ∑ j, (∑ i, z i * laplacian G i j) * z j := by
    have hL : ∀ j, (∑ i, z i * laplacian G i j) = z j * (∑ i, G j i) - ∑ i, z i * G i j := by
      intro j
      simp only [laplacian, degMat, Matrix.sub_apply, Matrix.diagonal_apply, mul_sub,
        Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [hL]
    have e1 : ∀ i j, G i j * (z i - z j) ^ 2 =
        G i j * z i ^ 2 + G i j * z j ^ 2 - 2 * (z i * G i j * z j) := by intros; ring
    simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have e2 : ∑ i, ∑ j, G i j * z j ^ 2 = ∑ i, ∑ j, G i j * z i ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      rw [hsym]
    have e3 : ∑ j, (∑ i, z i * G i j) * z j = ∑ i, ∑ j, z i * G i j * z j := by
      simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    have e4 : ∑ j, z j * (∑ i, G j i) * z j = ∑ i, ∑ j, G i j * z i ^ 2 := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [e2, e3, e4]
    have e5 : ∑ i, ∑ j, 2 * (z i * G i j * z j) = 2 * ∑ i, ∑ j, z i * G i j * z j := by
      simp only [Finset.mul_sum]
    rw [e5]; ring

  have energy {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
      (hG : IsRelationMatrix G) (Z : Matrix (Fin n) (Fin k) ℝ) :
      pairSum G Z = 2 * (Zᵀ * laplacian G * Z).trace := by
    have hsym : ∀ i j, G j i = G i j := fun i j => by
      have := hG.1; have h := congrFun (congrFun this i) j
      simpa [Matrix.transpose_apply] using h
    unfold pairSum
    have e : ∀ i j, G i j * ∑ k, (Z i k - Z j k) ^ 2 = ∑ k, G i j * (Z i k - Z j k) ^ 2 :=
      fun i j => Finset.mul_sum _ _ _
    simp only [e]
    have e' : ∑ i, ∑ j, ∑ k, G i j * (Z i k - Z j k) ^ 2 =
        ∑ k, ∑ i, ∑ j, G i j * (Z i k - Z j k) ^ 2 := by
      calc ∑ i, ∑ j, ∑ k, G i j * (Z i k - Z j k) ^ 2
          = ∑ i, ∑ k, ∑ j, G i j * (Z i k - Z j k) ^ 2 :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        _ = ∑ k, ∑ i, ∑ j, G i j * (Z i k - Z j k) ^ 2 := Finset.sum_comm
    rw [e']
    have ht : (Zᵀ * laplacian G * Z).trace =
        ∑ k, ∑ j, (∑ i, Z i k * laplacian G i j) * Z j k := by
      simp [Matrix.trace, Matrix.mul_apply]
    rw [ht, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => de_vec G hsym (fun i => Z i k))
  constructor
  · let F : Set (Matrix (Fin N) (Fin K) ℝ) :=
      {Z | Zᵀ * degMat G * Z = 1 ∧ ∀ k, ∑ i, Z i k = 0}
    have closed : IsClosed F := by
      change IsClosed ({Z : Matrix (Fin N) (Fin K) ℝ | Zᵀ * degMat G * Z = 1} ∩ {Z : Matrix (Fin N) (Fin K) ℝ | ∀ k, ∑ i, Z i k = 0})
      apply IsClosed.inter
      · apply isClosed_eq <;> fun_prop
      · have h (k : Fin K) : IsClosed {Z : Matrix (Fin N) (Fin K) ℝ | ∑ i, Z i k = 0} := by
          apply isClosed_eq <;> fun_prop
        rw [← Set.iInter_setOf]; exact isClosed_iInter h
    have compact : IsCompact F := by
      apply (IsCompact.matrix (m := Fin N) (n := Fin K) (isCompact_Icc (a := -(1/c + 1)) (b := 1/c + 1))).of_isClosed_subset closed
      intro Z hZ i k
      have hg := hZ.1
      rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at hg
      have he := congrFun (congrFun hg k) k
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at he
      have hi := Finset.single_le_sum (f := fun l => Z l k * Z l k) (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
      have hsum : (∑ l, Z l k * Z l k) = 1 / c := (eq_div_iff hc.ne').mpr (by linarith only [he])
      rw [hsum] at hi
      constructor <;> nlinarith only [hi, sq_nonneg (Z i k + 1), sq_nonneg (Z i k - 1), one_div_nonneg.mpr hc.le]
    have nonempty : F.Nonempty := by
      let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun _ => 1)
      have hv : v ≠ 0 := by
        intro h
        have hh := congrArg (fun w : EuclideanSpace ℝ (Fin N) => w ⟨0, by omega⟩) h
        exact one_ne_zero (α := ℝ) hh
      letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = (N-1)+1) :=
        ⟨by simp; omega⟩
      let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (N-1) hv
      let idx := Fin.castLE (show K ≤ N-1 by omega)
      let U : Matrix (Fin N) (Fin K) ℝ := fun i k => ((b (idx k)).val : EuclideanSpace ℝ (Fin N)) i
      have gram : Uᵀ * U = 1 := by
        ext j k
        have hh := b.inner_eq_ite (idx j) (idx k)
        change inner ℝ ((b (idx j)).val) ((b (idx k)).val) = _ at hh
        rw [PiLp.inner_apply] at hh
        have hij : idx j = idx k ↔ j = k := ⟨fun e => Fin.ext (congrArg (fun l : Fin (N-1) => l.val) e), congrArg idx⟩
        change (∑ i, U i j * U i k) = _
        rw [Matrix.one_apply]
        simpa [Matrix.transpose_apply, U, hij, real_inner_comm, Real.inner_apply, mul_comm] using hh
      have mu (k : Fin K) : ∑ i, U i k = 0 := by
        have hh := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b (idx k)).property
        simpa [v, PiLp.inner_apply, Real.inner_apply, U] using hh
      refine ⟨(Real.sqrt c)⁻¹ • U, ?_, ?_⟩
      · simp only [hd, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, gram, smul_smul]
        convert one_smul ℝ (1 : Matrix (Fin K) (Fin K) ℝ) using 2
        field_simp [(Real.sqrt_pos.mpr hc).ne'] <;> nlinarith only [Real.sq_sqrt hc.le]
      · intro k; simp [Matrix.smul_apply, ← Finset.mul_sum, mu]
    obtain ⟨Z, hz, hmin⟩ := compact.exists_isMinOn nonempty
      (f := fun Z => (Zᵀ * laplacian G * Z).trace) (by fun_prop)
    exact ⟨Z, hz, fun W hw hm => hmin ⟨hw, hm⟩⟩
  · intro Z hZ
    obtain ⟨hv, hc'⟩ := penalties Z hZ
    refine ⟨hv, hc', ?_⟩
    simp only [vicLoss, hv, hc', mul_zero, zero_add]

    intro Y hyv hyc
    let t (k : Fin K) := Real.sqrt (cov Y k k)
    have ht (k : Fin K) : 1 ≤ t k := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => le_max_left 0 (1 - Real.sqrt (cov Y j j)))).mp hyv k (Finset.mem_univ _)
      have := le_max_right 0 (1 - Real.sqrt (cov Y k k))
      dsimp [t]; linarith only [h, this]
    have tp (k : Fin K) : 0 < t k := lt_of_lt_of_le zero_lt_one (ht k)
    have off (i j : Fin K) (hne : j ≠ i) : cov Y i j = 0 := by
      have nn (i j : Fin K) : 0 ≤ (if j = i then 0 else cov Y i j ^ 2) := by split <;> positivity
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => nn i j))).mp hyc i (Finset.mem_univ _)
      have e := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).mp h j (Finset.mem_univ _)
      simpa [hne] using e
    let m (k : Fin K) := (1 / (N : ℝ)) * ∑ i, Y i k
    let U := centering N * Y
    have hu (i : Fin N) (k : Fin K) : U i k = Y i k - m k := by
      dsimp only [U, centering]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]
      simp [m, ← Finset.mul_sum]
    have hsum (k : Fin K) : ∑ i, U i k = 0 := by
      simp [hu, m, Finset.sum_sub_distrib, ← mul_assoc, hn.ne']
    have hgram (j k : Fin K) : (Uᵀ * U) j k = N * cov Y j k := by
      have h : (Yᵀ * U) j k = N * cov Y j k := by
        unfold cov
        rw [Matrix.mul_assoc, Matrix.smul_apply, smul_eq_mul]
        dsimp [U]; field_simp
      rw [← h, Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
      conv_lhs => arg 2; ext i; rw [hu i j, sub_mul]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero]
    let a := Real.sqrt (c * N)
    have ha : 0 < a := Real.sqrt_pos.mpr (mul_pos hc hn)
    have ha2 : a * a = c * N := Real.mul_self_sqrt (mul_nonneg hc.le hn.le)
    let T : Matrix (Fin N) (Fin K) ℝ := fun i k => U i k / (a * t k)
    have hmean (k : Fin K) : ∑ i, T i k = 0 := by simp [T, ← Finset.sum_div, hsum]
    have hnorm : Tᵀ * degMat G * T = 1 := by
      rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      ext j k
      change c * (∑ i, (U i j / (a * t j)) * (U i k / (a * t k))) = _
      simp only [div_mul_div_comm, ← Finset.sum_div]
      change c * ((Uᵀ * U) j k / _) = _
      rw [hgram, Matrix.one_apply]
      by_cases h : j = k
      · subst j
        simp only [if_pos rfl]
        have hv : 0 ≤ cov Y k k := by
          by_contra! he
          have := ht k; simp [t, Real.sqrt_eq_zero_of_nonpos he.le] at this; norm_num at this
        have hs : t k * t k = cov Y k k := Real.mul_self_sqrt hv
        simp only [if_true]; field_simp [ha.ne', (tp k).ne']; linear_combination -(cov Y k k) * ha2 - a^2 * hs
      · simp [h, off j k (Ne.symm h)]
    have he := hZ.2 T hnorm hmean
    have ep := energy G hG T
    have ez := energy G hG Z
    have scaled (W : Matrix (Fin N) (Fin K) ℝ) : pairSum G (a • W) = a^2 * pairSum G W := by
      simp only [pairSum, Matrix.smul_apply, smul_eq_mul, ← mul_sub, mul_pow, ← Finset.mul_sum]
      simp only [mul_left_comm (G _ _) (a^2), ← Finset.mul_sum]
    have contraction : pairSum G (a • T) ≤ pairSum G Y := by
      unfold pairSum
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      apply mul_le_mul_of_nonneg_left _ (hG.2.1 i j)
      apply Finset.sum_le_sum; intro k _
      change (a * (U i k / (a * t k)) - a * (U j k / (a * t k)))^2 ≤ _
      rw [hu, hu]
      have hh (x : ℝ) : a * (x / (a * t k)) = x / t k := by field_simp
      rw [hh, hh, ← sub_div, sub_sub_sub_cancel_right, div_pow]
      apply div_le_self (sq_nonneg _)
      exact one_le_pow₀ (ht k)
    change γ / N * pairSum G (a • Z) ≤ γ / N * pairSum G Y
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hγ hn.le)
    apply le_trans _ contraction
    rw [scaled, scaled, ep, ez]
    gcongr

end SSLSpectralEmbedding
