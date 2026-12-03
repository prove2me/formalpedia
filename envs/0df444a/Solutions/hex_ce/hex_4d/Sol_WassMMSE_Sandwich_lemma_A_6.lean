-- Prove2me | solution 1 for WassMMSE.Sandwich.lemma_A_6
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T23:46:38.107446+00:00
-- url     : https://prove2.me/submissions/d10e9a6b-a5cc-486b-b347-ce8497c8c8ce

import Mathlib
import Definitions.hex_6a.hex_0c.Def_WassInvCov_Shrinkage_Setting

open Matrix WassersteinDRO.Gelbrich WassMMSE.Sandwich
open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem trace_block_reals {p : ℕ} (A B C D : Matrix (Fin p) (Fin p) ℝ) :
    (Matrix.fromBlocks A B C D).trace = A.trace+D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

private theorem psd_cross_trace_sq_le {p : ℕ} {A B C : Matrix (Fin p) (Fin p) ℝ}
    (hD : (Matrix.fromBlocks A C Cᵀ B).PosSemidef) :
    C.trace ^ 2 ≤ A.trace * B.trace := by
  have hquad (t : ℝ) : 0 ≤ B.trace * (t*t) + (2*C.trace) * t + A.trace := by
    let I : Matrix (Fin p) (Fin p) ℝ := 1
    let W := Matrix.fromBlocks I (0 : Matrix (Fin p) (Fin p) ℝ) (t • I) 0
    have h := (hD.conjTranspose_mul_mul_same W).trace_nonneg
    simp only [W, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.transpose_zero, Matrix.transpose_smul,
      I, Matrix.transpose_one, Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      smul_zero, smul_add, smul_smul, trace_block_reals, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_zero, Matrix.trace_transpose, smul_eq_mul] at h
    nlinarith only [h]
  have h := discrim_le_zero hquad
  unfold discrim at h
  nlinarith only [h]

private theorem psd_entries_le_trace {p : ℕ} {A R : Matrix (Fin p) (Fin p) ℝ}
    (hR : Rᵀ = R) (hA : R*R = A) (i j : Fin p) : |A i j| ≤ A.trace := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p))
    (fun k => R k i) (fun k => R k j)
  have hentry (i j : Fin p) : A i j = ∑ k : Fin p, R k i * R k j := by
    conv_lhs => rw [← hA, show R*R = Rᵀ*R by rw [hR], Matrix.mul_apply]
    rfl
  have hdiag (i : Fin p) : A i i = ∑ k : Fin p, (R k i)^2 := by
    simpa only [pow_two] using hentry i i
  rw [← hentry i j, ← hdiag i, ← hdiag j] at hCS
  have hnon (k : Fin p) : 0 ≤ A k k := by rw [hdiag]; positivity
  have hle (k : Fin p) : A k k ≤ A.trace :=
    Finset.single_le_sum (fun i _ => hnon i) (Finset.mem_univ k)
  have ht : 0 ≤ A.trace := Finset.sum_nonneg fun k _ => hnon k
  have hh : A i i * A j j ≤ A.trace * A.trace :=
    mul_le_mul (hle i) (hle j) (hnon j) ht
  exact (abs_le_of_sq_le_sq (by simpa only [pow_two] using hCS.trans hh) ht)


private theorem block_covariance_of_contraction {p : ℕ}
    {R T U : Matrix (Fin p) (Fin p) ℝ}
    (hR : Rᵀ = R) (hT : Tᵀ = T)
    (hU : ((1 : Matrix (Fin p) (Fin p) ℝ) - Uᵀ * U).PosSemidef) :
    (Matrix.fromBlocks (R*R) (R*U*T) (R*U*T)ᵀ (T*T)).PosSemidef := by
  let I : Matrix (Fin p) (Fin p) ℝ := 1
  have hI : I.PosDef := Matrix.PosDef.one
  letI : Invertible I := invertibleOne
  have hc : (Matrix.fromBlocks I U Uᴴ I).PosSemidef := by
    apply (Matrix.PosDef.fromBlocks₁₁ U I hI).2
    simpa [I, Matrix.conjTranspose_eq_transpose_of_trivial] using hU
  let W := Matrix.fromBlocks R (0 : Matrix (Fin p) (Fin p) ℝ) 0 T
  have h := hc.conjTranspose_mul_mul_same W
  simpa [W, I, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.transpose_mul, Matrix.mul_assoc, hR, hT] using h


theorem exists_polar_contraction {p : ℕ} {M H : Matrix (Fin p) (Fin p) ℝ}
    (hH : H.PosSemidef) (hH2 : H*H = Mᵀ*M) :
    ∃ U : Matrix (Fin p) (Fin p) ℝ, ((1 : Matrix (Fin p) (Fin p) ℝ) - Uᵀ * U).PosSemidef ∧
      Mᵀ * U = H := by
  classical
  let Q := hH.1.eigenvectorUnitary
  let a := Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) Q
  let l := hH.1.eigenvalues
  let L := Matrix.diagonal l
  let V := Matrix.diagonal (fun i => (l i)⁻¹)
  let P := a V
  have he : H = a L := by simpa [Q,a,L,l] using hH.1.spectral_theorem
  have hp : Pᵀ = P := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    change star (a V) = a V
    rw [← map_star]
    congr 1
    exact (Matrix.isHermitian_diagonal _)
  have hL : L * L * V = L := by
    dsimp [L,V]
    simp only [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : l i = 0
    · simp [h]
    · field_simp
  have hPS : ((1 : Matrix (Fin p) (Fin p) ℝ) - V * L * L * V).PosSemidef := by
    dsimp [L,V]
    rw [← Matrix.diagonal_one]
    simp only [Matrix.diagonal_mul_diagonal]
    rw [Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro i
    change 0 ≤ 1 - (l i)⁻¹ * l i * l i * (l i)⁻¹
    by_cases h : l i = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h, one_mul, mul_inv_cancel₀ h, sub_self]
  refine ⟨M*P, ?_, ?_⟩
  · rw [Matrix.transpose_mul, hp, Matrix.mul_assoc P Mᵀ, ← Matrix.mul_assoc Mᵀ M,
      ← hH2, he, ← Matrix.mul_assoc P]
    change ((1 : Matrix (Fin p) (Fin p) ℝ) - (a V) * (a L * a L) * (a V)).PosSemidef
    have hm := hPS.mul_mul_conjTranspose_same (Q : Matrix (Fin p) (Fin p) ℝ)
    have hm' : (a ((1 : Matrix (Fin p) (Fin p) ℝ) - V*L*L*V)).PosSemidef := by
      exact hm
    simpa only [map_sub, map_one, map_mul, Matrix.mul_assoc] using hm'
  · rw [← Matrix.mul_assoc, ← hH2, he]
    change a L * a L * a V = a L
    rw [← map_mul, ← map_mul, hL]


private theorem platform_sqrt_spec {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) : (psdSqrt A).PosSemidef ∧ psdSqrt A * psdSqrt A = A := by
  classical
  have hex : ∃ R : Matrix (Fin p) (Fin p) ℝ, R.PosSemidef ∧ R * R = A :=
    ⟨CFC.sqrt A, (CFC.sqrt_nonneg A).posSemidef, CFC.sqrt_mul_sqrt_self A hA.nonneg⟩
  rw [psdSqrt, dif_pos hex]
  exact hex.choose_spec

private theorem psd_transpose_real {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) : Aᵀ = A := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1.eq



open Matrix
open scoped MatrixOrder

/-- A spectral polar contraction factors the rectangular map even when its square root has a kernel. -/
theorem polar_factor_of_contraction {p : ℕ} {M U H : Matrix (Fin p) (Fin p) ℝ}
    (hh : Hᵀ = H) (hsq : H*H = Mᵀ*M) (hopt : Mᵀ*U = H)
    (hc : ((1 : Matrix (Fin p) (Fin p) ℝ) - Uᵀ*U).PosSemidef) :
    M = U*H := by
  have hopt' : Uᵀ * M = H := by
    simpa [Matrix.transpose_mul, hh] using congrArg Matrix.transpose hopt
  let N := M - U*H
  have hnon := Matrix.posSemidef_conjTranspose_mul_self N
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hnon
  have hneg := hc.conjTranspose_mul_mul_same H
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hh] at hneg
  have he : Nᵀ*N = -(H * (1 - Uᵀ*U) * H) := by
    dsimp [N]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, hh]
    calc
      (Mᵀ - H * Uᵀ) * (M - U * H)
          = Mᵀ*M - (Mᵀ*U)*H - H*(Uᵀ*M) + H*(Uᵀ*U)*H := by noncomm_ring
      _ = _ := by rw [← hsq, hopt, hopt']; noncomm_ring
  have hzero : Nᵀ*N = 0 := le_antisymm
    (Matrix.le_iff.mpr (by simpa [he] using hneg)) hnon.nonneg
  have hn : N = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hzero)
  exact sub_eq_zero.mp hn

/-- In a fixed polar factorization, no other contraction improves the cross trace. -/
theorem contraction_cross_trace_le {p : ℕ} {M U K H Q : Matrix (Fin p) (Fin p) ℝ}
    (hh : Hᵀ = H) (hq : Qᵀ = Q) (hq2 : Q*Q = H) (hM : M = U*H)
    (hU : ((1 : Matrix (Fin p) (Fin p) ℝ) - Uᵀ*U).PosSemidef)
    (hK : ((1 : Matrix (Fin p) (Fin p) ℝ) - Kᵀ*K).PosSemidef) :
    (Mᵀ*K).trace ≤ H.trace := by
  let D := (1 : Matrix (Fin p) (Fin p) ℝ) + 1 - Uᵀ*K - Kᵀ*U
  have hG := Matrix.posSemidef_conjTranspose_mul_self (U-K)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub] at hG
  have hD : D.PosSemidef := by
    have hh := (hU.add hK).add hG
    convert hh using 1
    dsimp [D]
    noncomm_ring
  have hp := (hD.conjTranspose_mul_mul_same Q).trace_nonneg
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hq, Matrix.trace_mul_cycle, hq2] at hp
  have htr : (H * (Kᵀ * U)).trace = (H * (Uᵀ * K)).trace := by
    rw [← Matrix.trace_transpose (H * (Kᵀ * U)), Matrix.transpose_mul,
      Matrix.transpose_mul, hh]
    simp only [Matrix.transpose_transpose]
    exact Matrix.trace_mul_comm _ _
  dsimp [D] at hp
  simp only [mul_sub, mul_add, mul_one, Matrix.trace_sub, Matrix.trace_add, htr] at hp
  rw [hM, Matrix.transpose_mul, hh, Matrix.mul_assoc]
  linarith only [hp]



open Matrix

private theorem symmetric_pinv {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hH : H.PosSemidef) :
    ∃ P : Matrix (Fin p) (Fin p) ℝ,
      Pᵀ = P ∧ P*H = H*P ∧ H*P*H = H ∧
      ((1 : Matrix (Fin p) (Fin p) ℝ) - H*P).PosSemidef := by
  classical
  let Q := hH.1.eigenvectorUnitary
  let a := Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) Q
  let l := hH.1.eigenvalues
  let L := Matrix.diagonal l
  let V := Matrix.diagonal (fun i => (l i)⁻¹)
  have he : H = a L := by simpa [Q,a,L,l] using hH.1.spectral_theorem
  have hv : (a V)ᵀ = a V := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    change star (a V) = a V
    rw [← map_star]
    congr 1
    exact Matrix.isHermitian_diagonal _
  refine ⟨a V,hv,?_,?_,?_⟩
  · rw [he, ← map_mul, ← map_mul]
    simp only [L,V,Matrix.diagonal_mul_diagonal,mul_comm]
  · rw [he, ← map_mul, ← map_mul]
    congr 1
    dsimp [L,V]
    simp only [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : l i = 0
    · simp [hi]
    · field_simp
  · have hm : ((1 : Matrix (Fin p) (Fin p) ℝ) - L*V).PosSemidef := by
      dsimp [L,V]
      rw [← Matrix.diagonal_one, Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub,
        Matrix.posSemidef_diagonal_iff]
      intro i
      change 0 ≤ 1 - l i * (l i)⁻¹
      by_cases hi : l i = 0
      · simp [hi]
      · rw [mul_inv_cancel₀ hi, sub_self]
    have h := hm.mul_mul_conjTranspose_same (Q : Matrix (Fin p) (Fin p) ℝ)
    change (a ((1 : Matrix (Fin p) (Fin p) ℝ)-L*V)).PosSemidef at h
    simpa only [he, map_sub, map_one, map_mul] using h

private theorem psd_block_diagonal {p : ℕ}
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hA.1.fromBlocks (by simp) hB.1)
  intro w
  rw [Matrix.fromBlocks_mulVec]
  simpa [dotProduct, Fintype.sum_sum_type, Function.comp_def, star_trivial] using
    add_nonneg (hA.dotProduct_mulVec_nonneg (w ∘ Sum.inl)) (hB.dotProduct_mulVec_nonneg (w ∘ Sum.inr))

private theorem cross_block_kills_right {p : ℕ} {A B C J : Matrix (Fin p) (Fin p) ℝ}
    (hD : (Matrix.fromBlocks A C Cᵀ B).PosSemidef) (hJ : B*J = 0) :
    C*J = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  let x : Fin p → ℝ := J *ᵥ Pi.single i 1
  let v : (Fin p ⊕ Fin p) → ℝ := Sum.elim 0 x
  have hBx : B *ᵥ x = 0 := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec, hJ, Matrix.zero_mulVec]
  have hval : (Matrix.fromBlocks A C Cᵀ B) *ᵥ v = Sum.elim (C*ᵥx) 0 := by
    rw [Matrix.fromBlocks_mulVec]
    change Sum.elim (A*ᵥ(0 : Fin p → ℝ) + C*ᵥx) (Cᵀ*ᵥ(0 : Fin p → ℝ) + B*ᵥx) = _
    rw [Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add, hBx, zero_add]
  have hq : star v ⬝ᵥ ((Matrix.fromBlocks A C Cᵀ B) *ᵥ v) = 0 := by
    rw [hval]
    simp [dotProduct, Fintype.sum_sum_type, v, star_trivial]
  have h := (hD.dotProduct_mulVec_zero_iff v).mp hq
  rw [hval] at h
  have hx : C *ᵥ x = 0 := funext fun j => congrFun h (Sum.inl j)
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  exact hx

theorem psd_block_contraction_factor {p : ℕ} {R T C : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosSemidef) (hT : T.PosSemidef)
    (hD : (Matrix.fromBlocks (R*R) C Cᵀ (T*T)).PosSemidef) :
    ∃ K : Matrix (Fin p) (Fin p) ℝ,
      ((1 : Matrix (Fin p) (Fin p) ℝ)-Kᵀ*K).PosSemidef ∧ C = R*K*T := by
  obtain ⟨P,hPs,hP,hRPR,hPr⟩ := symmetric_pinv hR
  obtain ⟨Q,hQs,hQ,hTQT,hQr⟩ := symmetric_pinv hT
  have hRs : Rᵀ = R := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.1.eq
  have hTs : Tᵀ = T := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hT.1.eq
  let K := P*C*Q
  have hRproj : R*R*(1-R*P) = 0 := by
    calc
      R*R*(1-R*P) = R*(R-R*(R*P)) := by noncomm_ring
      _ = R*(R-R*(P*R)) := by rw [hP]
      _ = 0 := by rw [← Matrix.mul_assoc R P R, hRPR, sub_self, mul_zero]
  have hTproj : T*T*(1-T*Q) = 0 := by
    calc
      T*T*(1-T*Q) = T*(T-T*(T*Q)) := by noncomm_ring
      _ = T*(T-T*(Q*T)) := by rw [hQ]
      _ = 0 := by rw [← Matrix.mul_assoc T Q T, hTQT, sub_self, mul_zero]
  have hzT := cross_block_kills_right hD hTproj
  have hleft : (Matrix.fromBlocks (T*T) Cᵀ C (R*R)).PosSemidef := by
    have hs := hD.submatrix (Equiv.sumComm (Fin p) (Fin p))
    simpa [Equiv.sumComm_apply, Matrix.fromBlocks_submatrix_sum_swap_sum_swap] using hs
  have hzR := cross_block_kills_right
    (show (Matrix.fromBlocks (T*T) Cᵀ (Cᵀ)ᵀ (R*R)).PosSemidef by simpa using hleft) hRproj
  have hzR' := congrArg Matrix.transpose hzR
  simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_zero,
    Matrix.transpose_one, Matrix.transpose_transpose, hRs, hPs, hP] at hzR'
  have hRC : (R*P)*C = C := by
    rw [sub_mul, one_mul, sub_eq_zero] at hzR'
    exact hzR'.symm
  have hCT : C*(T*Q) = C := by
    rw [mul_sub, mul_one, sub_eq_zero] at hzT
    exact hzT.symm
  have hd₁ : P*(R*R)*P = R*P := by
    calc
      P*(R*R)*P = (P*R)*R*P := by noncomm_ring
      _ = (R*P)*R*P := by rw [hP]
      _ = R*P := by rw [hRPR]
  have hd₂ : Q*(T*T)*Q = T*Q := by
    calc
      Q*(T*T)*Q = (Q*T)*T*Q := by noncomm_ring
      _ = (T*Q)*T*Q := by rw [hQ]
      _ = T*Q := by rw [hTQT]
  have hd₁' : P*R*R*P = R*P := by
    calc
      P*R*R*P = P*(R*R)*P := by noncomm_ring
      _ = _ := hd₁
  have hd₂' : Q*T*T*Q = T*Q := by
    calc
      Q*T*T*Q = Q*(T*T)*Q := by noncomm_ring
      _ = _ := hd₂
  let W := Matrix.fromBlocks P (0 : Matrix (Fin p) (Fin p) ℝ) 0 Q
  have hc := hD.conjTranspose_mul_mul_same W
  have hc' : (Matrix.fromBlocks (R*P) K Kᵀ (T*Q)).PosSemidef := by
    simpa [W, K, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_mul,
      hPs, hQs, ← Matrix.mul_assoc, hd₁', hd₂'] using hc
  have hp := (psd_block_diagonal hPr hQr).add hc'
  rw [Matrix.fromBlocks_add, sub_add_cancel, sub_add_cancel, zero_add, zero_add] at hp
  let I : Matrix (Fin p) (Fin p) ℝ := 1
  letI : Invertible I := invertibleOne
  have hI : I.PosDef := Matrix.PosDef.one
  have hcon := (Matrix.PosDef.fromBlocks₁₁ K I hI).1
    (show (Matrix.fromBlocks I K Kᴴ I).PosSemidef by
      simpa [I, Matrix.conjTranspose_eq_transpose_of_trivial] using hp)
  refine ⟨K,by simpa [I, Matrix.conjTranspose_eq_transpose_of_trivial] using hcon,?_⟩
  dsimp [K]
  calc
    C = ((R*P)*C)*(T*Q) := by rw [hRC,hCT]
    _ = _ := by rw [← hQ]; noncomm_ring


private theorem polar_cross_max {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    let H := psdSqrt (psdSqrt B * A * psdSqrt B)
    (∃ C : Matrix (Fin p) (Fin p) ℝ,
      (Matrix.fromBlocks A C Cᵀ B).PosSemidef ∧ C.trace = H.trace) ∧
    ∀ C : Matrix (Fin p) (Fin p) ℝ, (Matrix.fromBlocks A C Cᵀ B).PosSemidef →
      C.trace ≤ H.trace := by
  dsimp only
  let R := psdSqrt A
  let T := psdSqrt B
  let M := R*T
  obtain ⟨hR,hR2⟩ := platform_sqrt_spec hA
  obtain ⟨hT,hT2⟩ := platform_sqrt_spec hB
  have hRs : Rᵀ = R := psd_transpose_real hR
  have hTs : Tᵀ = T := psd_transpose_real hT
  have hM : Mᵀ*M = T*A*T := by
    change (R*T)ᵀ*(R*T) = T*A*T
    rw [Matrix.transpose_mul,hRs,hTs]
    calc
      (T*R)*(R*T) = T*(R*R)*T := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hR2]
  let H := psdSqrt (T*A*T)
  have hPSD : (Mᵀ*M).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M
  obtain ⟨hH,hH2⟩ := platform_sqrt_spec (hM ▸ hPSD)
  have hHs := psd_transpose_real hH
  have hHM : H*H = Mᵀ*M := hH2.trans hM.symm
  obtain ⟨U,hU,hopt⟩ := exists_polar_contraction hH hHM
  have hMfac := polar_factor_of_contraction hHs hHM hopt hU
  let Q := psdSqrt H
  obtain ⟨hQ,hQ2⟩ := platform_sqrt_spec hH
  have hQs := psd_transpose_real hQ
  constructor
  · refine ⟨R*U*T, ?_, ?_⟩
    · have h := block_covariance_of_contraction hRs hTs hU
      rwa [hR2,hT2] at h
    · change (R*U*T).trace = H.trace
      rw [Matrix.trace_mul_cycle]
      have h : (R*T)ᵀ*U = H := hopt
      rw [Matrix.transpose_mul,hRs,hTs] at h
      rw [h]
  · intro C hD
    rw [← hR2, ← hT2] at hD
    obtain ⟨K,hK,hC⟩ := psd_block_contraction_factor hR hT hD
    change C.trace ≤ H.trace
    rw [hC,Matrix.trace_mul_cycle]
    have h := contraction_cross_trace_le hHs hQs hQ2 hMfac hU hK
    change ((R*T)ᵀ*K).trace ≤ H.trace at h
    rw [Matrix.transpose_mul,hRs,hTs] at h
    exact h
private theorem platform_sqrt_cfc {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) : psdSqrt A = CFC.sqrt A :=
  (CFC.sqrt_unique (platform_sqrt_spec hA).2 (platform_sqrt_spec hA).1.nonneg).symm

theorem solution {d : ℕ} (Sh : Matrix (Fin d) (Fin d) ℝ) (hSh : Sh.PosSemidef) (ρ : ℝ)
    (hρ : 0 ≤ ρ) :
    Convex ℝ (covGelbrichSet ρ Sh) ∧ IsCompact (covGelbrichSet ρ Sh) ∧
      ∀ S ∈ covGelbrichSet ρ Sh, S.trace ≤ (ρ + Real.sqrt Sh.trace) ^ 2 := by
  let V := Matrix (Fin d) (Fin d) ℝ
  let T := psdSqrt Sh
  have hT : T.PosSemidef := (platform_sqrt_spec hSh).1
  have hT2 : T*T = Sh := (platform_sqrt_spec hSh).2
  have hTs : Tᵀ = T := psd_transpose_real hT
  let P : Set V := Set.Ici 0
  have hPc : Convex ℝ P := convex_Ici 0
  have ht0 : Continuous (Matrix.trace : V → ℝ) :=
    continuous_finset_sum _ (fun i _ => continuous_apply_apply i i)
  have hPclosed : IsClosed P := by
    have hsym : IsClosed {S : V | Sᴴ = S} :=
      isClosed_eq continuous_id.matrix_conjTranspose continuous_id
    have htest (w : Fin d → ℝ) : IsClosed {S : V | (0 : ℝ) ≤ star w ⬝ᵥ (S*ᵥw)} := by
      apply isClosed_le continuous_const
      unfold dotProduct Matrix.mulVec
      exact continuous_finset_sum _ (fun i _ => continuous_const.mul
        (continuous_finset_sum _ (fun j _ => (continuous_apply_apply i j).mul continuous_const)))
    have hc := hsym.inter (isClosed_iInter htest)
    convert hc using 1
    ext S
    simp [P]
    exact (Matrix.nonneg_iff_posSemidef (A := S)).trans
      (by simpa [Matrix.IsHermitian] using
        (Matrix.posSemidef_iff_dotProduct_mulVec (M := S)))
  let L : V → V := fun S => T*S*T
  let F : V → ℝ := fun S => S.trace + Sh.trace - 2*(CFC.sqrt (L S)).trace
  have hL (S : V) (hS : S ∈ P) : (L S).PosSemidef := by
    have hp := hS
    change 0 ≤ S at hp
    simpa [L, Matrix.conjTranspose_eq_transpose_of_trivial, hTs] using
      hp.posSemidef.conjTranspose_mul_mul_same T
  have heq : covGelbrichSet ρ Sh = {S ∈ P | F S ≤ ρ^2} := by
    ext S
    constructor
    · intro hs
      exact ⟨hs.1.nonneg, by
        simpa only [F,L,T,Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,
          platform_sqrt_cfc (hL S hs.1.nonneg)] using hs.2⟩
    · intro hs
      have hp : S.PosSemidef := (show 0 ≤ S from hs.1).posSemidef
      refine ⟨hp, ?_⟩
      simpa only [F,L,T,Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,
        platform_sqrt_cfc (hL S hs.1)] using hs.2
  have hbound : ∀ S ∈ covGelbrichSet ρ Sh, S.trace ≤ (ρ+Real.sqrt Sh.trace)^2 := by
    intro S hs
    let R := psdSqrt S
    let M := R*T
    obtain ⟨hR,hR2⟩ := platform_sqrt_spec hs.1
    have hRs : Rᵀ = R := psd_transpose_real hR
    have hM : Mᵀ*M = L S := by
      change (R*T)ᵀ*(R*T) = T*S*T
      rw [Matrix.transpose_mul, hRs, hTs]
      calc
        (T*R)*(R*T) = T*(R*R)*T := by simp only [Matrix.mul_assoc]
        _ = T*S*T := by rw [hR2]
    let H := psdSqrt (L S)
    obtain ⟨hH,hH2⟩ := platform_sqrt_spec (hL S hs.1.nonneg)
    have hm : H*H = Mᵀ*M := hH2.trans hM.symm
    obtain ⟨U,hU,hopt⟩ := exists_polar_contraction hH hm
    have hD := block_covariance_of_contraction hRs hTs hU
    rw [hR2,hT2] at hD
    have htrace : (R*U*T).trace = H.trace := by
      rw [Matrix.trace_mul_cycle]
      change (T*R*U).trace = H.trace
      have hop : (R*T)ᵀ*U = H := hopt
      rw [Matrix.transpose_mul,hRs,hTs] at hop
      rw [hop]
    have hsq := psd_cross_trace_sq_le hD
    rw [htrace] at hsq
    have htrS := hs.1.trace_nonneg
    have htrSh := hSh.trace_nonneg
    have hsq₁ := Real.sq_sqrt htrS
    have hsq₂ := Real.sq_sqrt htrSh
    have hkey : H.trace ≤ Real.sqrt S.trace * Real.sqrt Sh.trace := by
      apply le_trans (le_abs_self _)
      apply abs_le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      simpa only [mul_pow,hsq₁,hsq₂] using hsq
    have ht : S.trace + Sh.trace - 2*H.trace ≤ ρ^2 := by
      simpa only [H,L,T,Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul] using hs.2
    have hd : (Real.sqrt S.trace - Real.sqrt Sh.trace)^2 ≤ ρ^2 := by
      nlinarith only [ht,hkey,hsq₁,hsq₂]
    have hle : Real.sqrt S.trace ≤ ρ+Real.sqrt Sh.trace := by
      have habs := abs_le_of_sq_le_sq hd hρ
      exact sub_le_iff_le_add.mp ((le_abs_self _).trans habs)
    have hm := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [hsq₁] at hm
  refine ⟨?_, ?_, hbound⟩
  · rw [heq]
    intro X hX Y hY a b ha hb hab
    have hp := hPc hX.1 hY.1 ha hb hab
    refine ⟨hp, ?_⟩
    obtain ⟨Cx,hCx,htx⟩ := (polar_cross_max (show 0 ≤ X from hX.1).posSemidef hSh).1
    obtain ⟨Cy,hCy,hty⟩ := (polar_cross_max (show 0 ≤ Y from hY.1).posSemidef hSh).1
    have hD := (hCx.smul ha).add (hCy.smul hb)
    have hthird : a • Sh + b • Sh = Sh := by rw [← add_smul, hab, one_smul]
    rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_smul, Matrix.fromBlocks_add, hthird,
      ← Matrix.transpose_smul, ← Matrix.transpose_smul, ← Matrix.transpose_add] at hD
    have ht := (polar_cross_max (show 0 ≤ a • X+b • Y from hp).posSemidef hSh).2 _ hD
    change (a • Cx+b • Cy).trace ≤ (psdSqrt (L (a • X+b • Y))).trace at ht
    have htx' : Cx.trace = (CFC.sqrt (L X)).trace := by
      change Cx.trace = (psdSqrt (L X)).trace at htx
      rwa [platform_sqrt_cfc (hL X hX.1)] at htx
    have hty' : Cy.trace = (CFC.sqrt (L Y)).trace := by
      change Cy.trace = (psdSqrt (L Y)).trace at hty
      rwa [platform_sqrt_cfc (hL Y hY.1)] at hty
    rw [platform_sqrt_cfc (hL (a • X+b • Y) hp)] at ht
    have ht' : a*(CFC.sqrt (L X)).trace + b*(CFC.sqrt (L Y)).trace ≤
        (CFC.sqrt (L (a • X+b • Y))).trace := by
      simpa only [Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,htx',hty'] using ht
    have hxa := mul_le_mul_of_nonneg_left hX.2 ha
    have hyb := mul_le_mul_of_nonneg_left hY.2 hb
    change F (a • X+b • Y) ≤ ρ^2
    dsimp only [F] at hxa hyb ⊢
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    have hw₁ := congrArg (fun t : ℝ => t * Sh.trace) hab
    have hw₂ := congrArg (fun t : ℝ => t * ρ ^ 2) hab
    nlinarith only [hxa, hyb, ht', hw₁, hw₂]
  · have hLc : Continuous L := by dsimp [L]; fun_prop
    have hFc : ContinuousOn F P := by
      have hcc : ContinuousOn (fun S : V => CFC.sqrt (L S)) P :=
        CFC.continuousOn_sqrt.comp hLc.continuousOn (fun S hS => (hL S hS).nonneg)
      exact ((ht0.add continuous_const).continuousOn).sub
        (continuousOn_const.mul (ht0.comp_continuousOn hcc))
    have hclosed : IsClosed (covGelbrichSet ρ Sh) := by
      rw [heq]
      exact hPclosed.isClosed_le hFc continuousOn_const
    let B := (ρ+Real.sqrt Sh.trace)^2
    let Box : Set V := Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (-B) B))
    have hBox : IsCompact Box :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    refine hBox.of_isClosed_subset hclosed ?_
    intro S hs i hi j hj
    obtain ⟨hR,hR2⟩ := platform_sqrt_spec hs.1
    exact abs_le.mp ((psd_entries_le_trace (psd_transpose_real hR) hR2 i j).trans (hbound S hs))

#print axioms solution
