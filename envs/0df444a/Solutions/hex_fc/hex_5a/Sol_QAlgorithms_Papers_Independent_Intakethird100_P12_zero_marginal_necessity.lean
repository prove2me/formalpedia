-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P12.zero_marginal_necessity
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:43:43.486176+00:00
-- url     : https://prove2.me/submissions/fd153e61-b613-4a81-9460-4c496aa1ead4

import Definitions.hex_db.hex_1c.Def_QAlgorithms_Papers_Independent_Intakethird100_P12
open scoped ComplexConjugate ComplexOrder Matrix
open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P12

namespace P12Aux

lemma herm_bound {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ∃ c : ℝ, 0 < c ∧ ((c : ℂ) • (1 : Matrix n n ℂ) + H).PosSemidef ∧
      ((c : ℂ) • (1 : Matrix n n ℂ) - H).PosSemidef := by
  set U := (hH.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : U * star U = 1 := by
    have := (Unitary.mem_iff.mp hH.eigenvectorUnitary.2).2
    simpa [hU] using this
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [← hU] at hspec
  set c : ℝ := 1 + ∑ i, |hH.eigenvalues i| with hc
  have hcpos : 0 < c := by
    have : 0 ≤ ∑ i, |hH.eigenvalues i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hbd : ∀ i, |hH.eigenvalues i| ≤ c := by
    intro i
    have : |hH.eigenvalues i| ≤ ∑ j, |hH.eigenvalues j| :=
      Finset.single_le_sum (f := fun j => |hH.eigenvalues j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  refine ⟨c, hcpos, ?_, ?_⟩
  · have : (c : ℂ) • (1 : Matrix n n ℂ) + H =
        U * Matrix.diagonal (fun i => ((c + hH.eigenvalues i : ℝ) : ℂ)) * star U := by
      conv_lhs => rw [hspec]
      have h1 : (c : ℂ) • (1 : Matrix n n ℂ) = U * ((c : ℂ) • (1 : Matrix n n ℂ)) * star U := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
      rw [h1, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal]
      · simp [Matrix.diagonal, hij]
    rw [this]
    have hd : (Matrix.diagonal (fun i => ((c + hH.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      have := hbd i
      have := neg_abs_le (hH.eigenvalues i)
      exact_mod_cast (by linarith : (0:ℝ) ≤ c + hH.eigenvalues i)
    have := hd.mul_mul_conjTranspose_same U
    simpa [Matrix.star_eq_conjTranspose] using this
  · have : (c : ℂ) • (1 : Matrix n n ℂ) - H =
        U * Matrix.diagonal (fun i => ((c - hH.eigenvalues i : ℝ) : ℂ)) * star U := by
      conv_lhs => rw [hspec]
      have h1 : (c : ℂ) • (1 : Matrix n n ℂ) = U * ((c : ℂ) • (1 : Matrix n n ℂ)) * star U := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
      rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal]
      · simp [Matrix.diagonal, hij]
    rw [this]
    have hd : (Matrix.diagonal (fun i => ((c - hH.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      have := hbd i
      have := le_abs_self (hH.eigenvalues i)
      exact_mod_cast (by linarith : (0:ℝ) ≤ c - hH.eigenvalues i)
    have := hd.mul_mul_conjTranspose_same U
    simpa [Matrix.star_eq_conjTranspose] using this


lemma exists_whiten {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) (hK : K.PosDef) :
    ∃ W : Matrix n n ℂ, IsUnit W ∧ Wᴴ * K * W = 1 := by
  set U := (hK.1.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : U * star U = 1 := by
    have := (Unitary.mem_iff.mp hK.1.eigenvectorUnitary.2).2
    simpa [hU] using this
  have hUU' : star U * U = 1 := by
    have := (Unitary.mem_iff.mp hK.1.eigenvectorUnitary.2).1
    simpa [hU] using this
  have hspec := hK.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [← hU] at hspec
  have hpos := hK.eigenvalues_pos
  set d : n → ℂ := fun i => (((Real.sqrt (hK.1.eigenvalues i))⁻¹ : ℝ) : ℂ) with hd
  refine ⟨U * Matrix.diagonal d, ?_, ?_⟩
  · have h1 : IsUnit U := by
      refine ⟨⟨U, star U, hUU, hUU'⟩, rfl⟩
    have h2 : IsUnit (Matrix.diagonal d) := by
      rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
      intro i
      simp only [hd]
      have := Real.sqrt_pos.mpr (hpos i)
      exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (inv_pos.mpr this).ne')
    exact h1.mul h2
  · have hKe : K = U * Matrix.diagonal (fun i => ((hK.1.eigenvalues i : ℝ) : ℂ)) * star U := by
      conv_lhs => rw [hspec]
      rfl
    have hc : Uᴴ = star U := rfl
    rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, hc]
    have e1 : star U * K * U = Matrix.diagonal (fun i => ((hK.1.eigenvalues i : ℝ) : ℂ)) := by
      have hh := congrArg (fun M => star U * M * U) hKe
      refine hh.trans ?_
      calc star U * (U * Matrix.diagonal (fun i => ((hK.1.eigenvalues i : ℝ) : ℂ)) * star U) * U
          = (star U * U) * Matrix.diagonal (fun i => ((hK.1.eigenvalues i : ℝ) : ℂ)) * (star U * U) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUU']; simp
    calc Matrix.diagonal (star d) * star U * K * (U * Matrix.diagonal d)
        = Matrix.diagonal (star d) * (star U * K * U) * Matrix.diagonal d := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [e1, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1
          ext i
          have := Real.sqrt_pos.mpr (hpos i)
          have h3 := Real.mul_self_sqrt (hpos i).le
          simp only [hd, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
          have : ((Real.sqrt (hK.1.eigenvalues i))⁻¹ : ℝ) * (hK.1.eigenvalues i) * (Real.sqrt (hK.1.eigenvalues i))⁻¹ = 1 := by
            field_simp
            nlinarith [h3]
          exact_mod_cast this

lemma exists_pert {n : Type*} [Fintype n] [DecidableEq n] (K L : Matrix n n ℂ) (hK : K.PosDef)
    (hL : L.IsHermitian) :
    ∃ t : ℝ, 0 < t ∧ (K + (t : ℂ) • L).PosSemidef ∧ (K - (t : ℂ) • L).PosSemidef := by
  obtain ⟨W, hW, hWK⟩ := exists_whiten K hK
  have hH : (Wᴴ * L * W).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hL.eq, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  obtain ⟨c, hc, hp, hm⟩ := herm_bound _ hH
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_, ?_⟩
  · have hu : (Wᴴ * (K + ((c⁻¹ : ℝ) : ℂ) • L) * W).PosSemidef := by
      have : Wᴴ * (K + ((c⁻¹ : ℝ) : ℂ) • L) * W = ((c⁻¹ : ℝ) : ℂ) • ((c : ℂ) • (1 : Matrix n n ℂ) + Wᴴ * L * W) := by
        rw [Matrix.mul_add, Matrix.add_mul, hWK, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
        have : ((c⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by
          have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
          push_cast; field_simp
        rw [this, one_smul]
      rw [this]
      exact hp.smul (by exact_mod_cast (inv_pos.mpr hc).le)
    exact (Matrix.IsUnit.posSemidef_star_left_conjugate_iff hW).mp (by simpa [Matrix.star_eq_conjTranspose] using hu)
  · have hu : (Wᴴ * (K - ((c⁻¹ : ℝ) : ℂ) • L) * W).PosSemidef := by
      have : Wᴴ * (K - ((c⁻¹ : ℝ) : ℂ) • L) * W = ((c⁻¹ : ℝ) : ℂ) • ((c : ℂ) • (1 : Matrix n n ℂ) - Wᴴ * L * W) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hWK, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul]
        have : ((c⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by
          have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
          push_cast; field_simp
        rw [this, one_smul]
      rw [this]
      exact hm.smul (by exact_mod_cast (inv_pos.mpr hc).le)
    exact (Matrix.IsUnit.posSemidef_star_left_conjugate_iff hW).mp (by simpa [Matrix.star_eq_conjTranspose] using hu)


lemma rankRow_eq {n k : ℕ} (h : k ≤ n) (A : Matrix (Fin k) (Fin (n-k)) ℂ) :
    rankRow h A = (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) ℂ) A).submatrix id (rankSplitEquiv h).symm := by
  ext i j
  simp only [rankRow, Matrix.submatrix_apply, id]
  rcases hj : (rankSplitEquiv h).symm j with l | l
  · simp [Matrix.fromCols, Matrix.one_apply, eq_comm]
  · simp [Matrix.fromCols]

lemma blk_eq {n k : ℕ} (h : k ≤ n) (K : Matrix (Fin k) (Fin k) ℂ) (A : Matrix (Fin k) (Fin (n-k)) ℂ) :
    rankBlockMatrix h K A = (rankRow h A)ᴴ * K * rankRow h A := by
  rw [rankRow_eq, Matrix.conjTranspose_submatrix]
  have e1 : ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) ℂ) A)ᴴ * K * (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) ℂ) A)).submatrix
      (rankSplitEquiv h).symm (rankSplitEquiv h).symm =
      (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) ℂ) A)ᴴ.submatrix (rankSplitEquiv h).symm id * K *
      (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) ℂ) A).submatrix id (rankSplitEquiv h).symm := by
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    simp
  rw [← e1]
  unfold rankBlockMatrix
  congr 1
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose]
  rw [Matrix.fromRows_mul, Matrix.mul_fromCols, ← Matrix.fromRows_fromCols_eq_fromBlocks]
  simp [Matrix.fromRows_mul, Matrix.mul_fromCols, Matrix.fromRows_mul_fromCols]


lemma blk_add {n k : ℕ} (h : k ≤ n) (K L : Matrix (Fin k) (Fin k) ℂ) (t : ℂ)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) :
    rankBlockMatrix h (K + t • L) A = rankBlockMatrix h K A + t • rankBlockMatrix h L A := by
  rw [blk_eq, blk_eq, blk_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma blk_sub {n k : ℕ} (h : k ≤ n) (K L : Matrix (Fin k) (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) :
    rankBlockMatrix h (K - L) A = rankBlockMatrix h K A - rankBlockMatrix h L A := by
  rw [blk_eq, blk_eq, blk_eq, Matrix.mul_sub, Matrix.sub_mul]

lemma blk_smul {n k : ℕ} (h : k ≤ n) (K : Matrix (Fin k) (Fin k) ℂ) (t : ℂ)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) :
    rankBlockMatrix h (t • K) A = t • rankBlockMatrix h K A := by
  rw [blk_eq, blk_eq, Matrix.mul_smul, Matrix.smul_mul]

lemma blk_psd {n k : ℕ} (h : k ≤ n) (K : Matrix (Fin k) (Fin k) ℂ) (hK : K.PosSemidef)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) : (rankBlockMatrix h K A).PosSemidef := by
  rw [blk_eq]
  exact hK.conjTranspose_mul_mul_same _

lemma blk_apply_ll {n k : ℕ} (h : k ≤ n) (K : Matrix (Fin k) (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) (i j : Fin k) :
    rankBlockMatrix h K A (rankSplitEquiv h (Sum.inl i)) (rankSplitEquiv h (Sum.inl j)) = K i j := by
  simp [rankBlockMatrix, Matrix.submatrix]

lemma blk_eq_zero {n k : ℕ} (h : k ≤ n) (K : Matrix (Fin k) (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) (h0 : rankBlockMatrix h K A = 0) : K = 0 := by
  ext i j
  have := blk_apply_ll h K A i j
  rw [h0] at this
  simpa using this.symm

lemma blk_inj {n k : ℕ} (h : k ≤ n) (K L : Matrix (Fin k) (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) (h0 : rankBlockMatrix h K A = rankBlockMatrix h L A) : K = L := by
  ext i j
  have := blk_apply_ll h K A i j
  rw [h0, blk_apply_ll] at this
  exact this.symm

/-- the coordinate change -/
def Phi {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) : Matrix (Fin (d1*d2)) (Fin (d1*d2)) ℂ :=
  permuteMatrix p (flatMatrix M)

lemma Phi_apply {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) :
    Phi p M = M.submatrix (fun i => finProdFinEquiv.symm (p i)) (fun i => finProdFinEquiv.symm (p i)) := rfl

lemma Phi_add {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) (t : ℂ) :
    Phi p (M + t • N) = Phi p M + t • Phi p N := by
  ext i j; simp [Phi_apply]

lemma Phi_sub {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) :
    Phi p (M - N) = Phi p M - Phi p N := by
  ext i j; simp [Phi_apply]

lemma Phi_psd_iff {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) : (Phi p M).PosSemidef ↔ M.PosSemidef := by
  rw [Phi_apply]
  exact Matrix.posSemidef_submatrix_equiv (p.trans finProdFinEquiv.symm) 

lemma Phi_inj {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) (h : Phi p M = Phi p N) : M = N := by
  ext a b
  have := congrFun (congrFun h (p.symm (finProdFinEquiv a))) (p.symm (finProdFinEquiv b))
  simpa only [Phi_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using this

lemma Phi_phys {d1 d2 k : ℕ} (h : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (L : Matrix (Fin k) (Fin k) ℂ) :
    Phi p (physicalPerturbation h p A L) = rankBlockMatrix h L A := by
  ext i j
  simp only [Phi_apply, physicalPerturbation, permuteMatrix, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

lemma traceRight_add {d1 d2 : ℕ} (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) (t : ℂ) :
    traceRight (M + t • N) = traceRight M + t • traceRight N := by
  ext i j; simp [traceRight, Finset.sum_add_distrib, Finset.mul_sum]

lemma traceLeft_add {d1 d2 : ℕ} (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) (t : ℂ) :
    traceLeft (M + t • N) = traceLeft M + t • traceLeft N := by
  ext i j; simp [traceLeft, Finset.sum_add_distrib, Finset.mul_sum]

lemma traceRight_sub {d1 d2 : ℕ} (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) :
    traceRight (M - N) = traceRight M - traceRight N := by
  ext i j; simp [traceRight, Finset.sum_sub_distrib]

lemma traceLeft_sub {d1 d2 : ℕ} (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) :
    traceLeft (M - N) = traceLeft M - traceLeft N := by
  ext i j; simp [traceLeft, Finset.sum_sub_distrib]

lemma trace_traceRight {d1 d2 : ℕ} (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) :
    (traceRight M).trace = M.trace := by
  simp [Matrix.trace, traceRight, Fintype.sum_prod_type]

lemma trace_traceLeft {d1 d2 : ℕ} (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) :
    (traceLeft M).trace = M.trace := by
  simp only [Matrix.trace, traceLeft, Fintype.sum_prod_type, Matrix.diag_apply, Matrix.of_apply]
  exact Finset.sum_comm

end P12Aux

open P12Aux

theorem solution {d1 d2 k : ℕ}
    (rho1 : Matrix (Fin d1) (Fin d1) ℂ) (rho2 : Matrix (Fin d2) (Fin d2) ℂ)
    (hm1 : IsDensityMatrix rho1) (hm2 : IsDensityMatrix rho2)
    (rho : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ)
    (hmem : rho ∈ finiteCouplingSet rho1 rho2) (hrank : rho.rank = k)
    (hkn : k < d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (K : Matrix (Fin k) (Fin k) ℂ)
    (hK : K.PosDef) (hblock : permuteMatrix p (flatMatrix rho) = rankBlockMatrix hkn.le K A)
    (hext : rho ∈ Set.extremePoints ℝ (finiteCouplingSet rho1 rho2)) :
    NoZeroMarginalPerturbation hkn.le p A := by
  intro L hL h1 h2
  obtain ⟨t, ht, hp, hm⟩ := exists_pert K L hK hL
  set Q := physicalPerturbation hkn.le p A L with hQ
  have hPhi : Phi p rho = rankBlockMatrix hkn.le K A := hblock
  have hPQ : Phi p Q = rankBlockMatrix hkn.le L A := Phi_phys _ _ _ _
  have hQtr : Q.trace = 0 := by rw [← trace_traceRight, h1]; simp
  obtain ⟨hmemd, hr, hl⟩ := hmem
  have key : ∀ s : ℝ, (K + (s : ℂ) • L).PosSemidef →
      rho + (s : ℂ) • Q ∈ finiteCouplingSet rho1 rho2 := by
    intro s hs
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [← Phi_psd_iff p, Phi_add, hPhi, hPQ, ← blk_add]
      exact blk_psd _ _ hs _
    · rw [Matrix.trace_add, Matrix.trace_smul, hQtr, hmemd.2]; simp
    · rw [traceRight_add, h1, hr]; simp
    · rw [traceLeft_add, h2, hl]; simp
  have hP := key t hp
  have hM := key (-t) (by
    have : K + ((-t : ℝ) : ℂ) • L = K - (t : ℂ) • L := by simp [sub_eq_add_neg]
    rw [this]; exact hm)
  have hseg : rho ∈ openSegment ℝ (rho + (t : ℂ) • Q) (rho + ((-t : ℝ) : ℂ) • Q) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i j
    simp
    ring
  have := (hext.2 hP hM hseg)
  have h0 : (t : ℂ) • Q = 0 := by
    have := add_eq_left.mp this
    exact this
  have h00 : Q = 0 := by
    rcases smul_eq_zero.mp h0 with h | h
    · exact absurd (by exact_mod_cast h) ht.ne'
    · exact h
  have : rankBlockMatrix hkn.le L A = 0 := by rw [← hPQ, h00]; ext i j; simp [Phi_apply]
  exact blk_eq_zero _ _ _ this
