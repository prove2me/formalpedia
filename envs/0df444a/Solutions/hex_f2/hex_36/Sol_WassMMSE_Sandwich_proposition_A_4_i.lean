-- Prove2me | solution 1 for WassMMSE.Sandwich.proposition_A_4_i
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T12:18:39.457791+00:00
-- url     : https://prove2.me/submissions/2cef26de-de4e-4362-b287-8628301e7f68

import Mathlib
import Definitions.hex_6a.hex_0c.Def_WassInvCov_Shrinkage_Setting

/- The block-polar covariance helper is taken from Yasufumi Nakata's accepted
   proof of WassMMSE.Sandwich.lemma_A_6 (Prove2Me submission
   d10e9a6b-a5cc-486b-b347-ce8497c8c8ce). The remaining code proves A.4(i). -/
set_option autoImplicit false

namespace ProveA4A6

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


theorem gelbrich_polar_cross_max {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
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

end ProveA4A6
open ProveA4A6

namespace ProveA4CheckedBridge
open Matrix
open WassMMSE.Sandwich
open WassInvCov.Shrinkage
set_option autoImplicit false

theorem dual_obj_bridge {p : ℕ} (ρ γ : ℝ) (X Sh : Matrix (Fin p) (Fin p) ℝ) :
    γ * (ρ ^ 2 + frob (γ • (γ • (1 : Matrix (Fin p) (Fin p) ℝ) - X)⁻¹ - 1) Sh) =
    γ * (ρ ^ 2 - Sh.trace) + γ ^ 2 * frob (γ • (1 : Matrix (Fin p) (Fin p) ℝ) - X)⁻¹ Sh := by
  simp only [frob, transpose_sub, transpose_smul, transpose_one, sub_mul, smul_mul_assoc,
    one_mul, trace_sub, trace_smul, smul_eq_mul]
  ring

section Sqrt
open scoped MatrixOrder Matrix.Norms.L2Operator
open WassersteinDRO.Gelbrich

theorem platform_sqrt_eq_cfc {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (hA : A.PosSemidef) :
    psdSqrt A = CFC.sqrt A := by
  have hex : ∃ B : Matrix (Fin p) (Fin p) ℝ, B.PosSemidef ∧ B * B = A :=
    ⟨CFC.sqrt A, (CFC.sqrt_nonneg A).posSemidef, CFC.sqrt_mul_sqrt_self A hA.nonneg⟩
  unfold psdSqrt
  rw [dif_pos hex]
  exact (CFC.sqrt_unique hex.choose_spec.2 hex.choose_spec.1.nonneg).symm

theorem gelbrich_center_mem {p : ℕ} (ρ : ℝ) (Sh : Matrix (Fin p) (Fin p) ℝ)
    (hSh : Sh.PosSemidef) : Sh ∈ covGelbrichSet ρ Sh := by
  rw [covGelbrichSet, Set.mem_ofPred_eq]
  refine ⟨hSh, ?_⟩
  rw [platform_sqrt_eq_cfc Sh hSh]
  have hs := CFC.sqrt_mul_sqrt_self Sh hSh.nonneg
  have hcongr : CFC.sqrt Sh * Sh * CFC.sqrt Sh = Sh * Sh := calc
    _ = CFC.sqrt Sh * (CFC.sqrt Sh * CFC.sqrt Sh) * CFC.sqrt Sh :=
      congrArg (fun X => CFC.sqrt Sh * X * CFC.sqrt Sh) hs.symm
    _ = (CFC.sqrt Sh * CFC.sqrt Sh) * (CFC.sqrt Sh * CFC.sqrt Sh) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hs]
  rw [hcongr]
  have hss : (Sh * Sh).PosSemidef := by
    simpa only [hSh.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self Sh
  rw [platform_sqrt_eq_cfc _ hss, CFC.sqrt_mul_self Sh hSh.nonneg]
  rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  nlinarith [sq_nonneg ρ]


end Sqrt

section SqrtContinuity
open scoped MatrixOrder Matrix.Norms.L2Operator
open WassersteinDRO.Gelbrich

theorem platform_sqrt_continuousOn_psd {p : ℕ} :
    ContinuousOn (psdSqrt (m := p)) {A | A.PosSemidef} := by
  refine (CFC.continuousOn_sqrt.mono ?_).congr ?_
  · exact fun _ hA => (Matrix.nonneg_iff_posSemidef.mpr hA)
  · exact fun A hA => platform_sqrt_eq_cfc A hA

end SqrtContinuity


end ProveA4CheckedBridge
open ProveA4CheckedBridge

namespace ProveA4CompactBridge

open Matrix WassMMSE.Sandwich
set_option autoImplicit false

section Attainment
open scoped MatrixOrder Matrix.Norms.L2Operator
open WassersteinDRO.Gelbrich
open Finset

private abbrev MatCompactBridge (p : ℕ) := Matrix (Fin p) (Fin p) ℝ

private theorem hsym {p : ℕ} {Q : MatCompactBridge p} (hQ : Q.IsHermitian) (i j : Fin p) :
    Q j i = Q i j := by
  simpa using congrArg (fun A : MatCompactBridge p => A i j) hQ.eq

theorem gelbrich_psd_closed (p : ℕ) : IsClosed {S : MatCompactBridge p | S.PosSemidef} := by
  convert (isClosed_eq (by fun_prop : Continuous fun S : MatCompactBridge p => Sᴴ) continuous_id).inter
    (isClosed_iInter fun x : Fin p → ℝ =>
      isClosed_le continuous_const (by
        simp only [dotProduct, mulVec]
        fun_prop : Continuous fun S : MatCompactBridge p => star x ⬝ᵥ (S *ᵥ x))) using 1
  ext S
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, posSemidef_iff_dotProduct_mulVec]
  rfl

theorem gelbrich_closed {p : ℕ} (ρ : ℝ) {H : MatCompactBridge p} (hH : H.PosSemidef) :
    IsClosed (covGelbrichSet ρ H) := by
  let R := psdSqrt H
  have hR : R.PosSemidef := by
    dsimp [R]
    rw [platform_sqrt_eq_cfc H hH]
    exact (CFC.sqrt_nonneg _).posSemidef
  have hmaps : Set.MapsTo (fun S : MatCompactBridge p => R * S * R) {S | S.PosSemidef} {S | S.PosSemidef} := by
    intro S hS
    change (R * S * R).PosSemidef
    simpa only [hR.isHermitian.eq] using hS.conjTranspose_mul_mul_same R
  have hc : ContinuousOn (fun S : MatCompactBridge p => psdSqrt (R * S * R)) {S | S.PosSemidef} :=
    platform_sqrt_continuousOn_psd.comp (by fun_prop) hmaps
  have ht : Continuous fun S : MatCompactBridge p => S.trace := by
    simp only [Matrix.trace]
    fun_prop
  have hf : ContinuousOn (fun S : MatCompactBridge p => (S + H - (2 : ℝ) • psdSqrt (R * S * R)).trace)
      {S | S.PosSemidef} := by
    exact ht.comp_continuousOn ((continuous_id.continuousOn.add continuous_const.continuousOn).sub
      ((continuous_const (y := (2 : ℝ))).continuousOn.smul hc))
  have heq : covGelbrichSet ρ H =
      {S : MatCompactBridge p | S.PosSemidef} ∩ (fun S : MatCompactBridge p => (S + H - (2 : ℝ) • psdSqrt (R * S * R)).trace) ⁻¹' Set.Iic (ρ ^ 2) := by
    ext S
    rfl
  rw [heq]
  exact hf.preimage_isClosed_of_isClosed (gelbrich_psd_closed p) (isClosed_Iic (a := ρ ^ 2))

private theorem diag_le_trace {p : ℕ} {S : MatCompactBridge p} (hS : S.PosSemidef) (i : Fin p) :
    S i i ≤ S.trace := by
  exact Finset.single_le_sum (f := fun j => S j j) (fun j _ => hS.diag_nonneg (i := j)) (mem_univ i)

theorem gelbrich_abs_entry_le_trace {p : ℕ} {S : MatCompactBridge p} (hS : S.PosSemidef) (i j : Fin p) :
    |S i j| ≤ S.trace := by
  let Q := CFC.sqrt S
  have hQ : Q.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hQQ : Q * Q = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have he (a b : Fin p) : S a b = ∑ k, Q a k * Q b k := by
    rw [← hQQ, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hsym hQ.isHermitian b k]
  have haux : (∑ k : Fin p, |Q i k * Q j k|) ≤ ∑ k : Fin p, (Q i k * Q i k + Q j k * Q j k) / 2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul]
    nlinarith [sq_nonneg (|Q i k| - |Q j k|), sq_abs (Q i k), sq_abs (Q j k)]
  calc
    |S i j| = |∑ k, Q i k * Q j k| := by rw [he]
    _ ≤ ∑ k, |Q i k * Q j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := haux
    _ = (S i i + S j j) / 2 := by simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, ← he]
    _ ≤ S.trace := by linarith [diag_le_trace hS i, diag_le_trace hS j]


private theorem gelbrich_diag_sq_le_trace_mul {p : ℕ} {B : MatCompactBridge p}
    (hB : B.IsHermitian) : (∑ i, B i i ^ 2) ≤ (B * B).trace := by
  unfold Matrix.trace
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  simpa only [pow_two] using
    (Finset.single_le_sum (f := fun j => B i j * B j i)
      (fun j _ => by rw [hsym hB i j]; exact mul_self_nonneg _) (mem_univ i))

private theorem gelbrich_trace_sq_bound {p : ℕ} {B : MatCompactBridge p}
    (hB : B.IsHermitian) {a : ℝ} (ha : 0 < a) :
    2 * B.trace ≤ (B * B).trace / a + (p : ℝ) * a := by
  have h (i : Fin p) : 2 * B i i ≤ B i i ^ 2 / a + a := by
    have ht : 2 * B i i - a ≤ B i i ^ 2 / a := by
      exact (le_div_iff₀ ha).2 (by nlinarith [sq_nonneg (B i i - a)])
    linarith
  calc
    2 * B.trace = ∑ i : Fin p, 2 * B i i := by simp [Matrix.trace, Finset.mul_sum]
    _ ≤ ∑ i : Fin p, (B i i ^ 2 / a + a) := Finset.sum_le_sum fun i _ => h i
    _ = (∑ i : Fin p, B i i ^ 2) / a + (p : ℝ) * a := by
      simp [Finset.sum_add_distrib, Finset.sum_div, nsmul_eq_mul]
    _ ≤ _ := add_le_add_left (div_le_div_of_nonneg_right (gelbrich_diag_sq_le_trace_mul hB) ha.le) _

private theorem gelbrich_trace_product_bound {p : ℕ} {S H : MatCompactBridge p} (hS : S.PosSemidef) :
    (S * H).trace ≤ (∑ i : Fin p, ∑ j : Fin p, |H j i|) * S.trace := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  calc
    S i j * H j i ≤ |S i j * H j i| := le_abs_self _
    _ = |H j i| * |S i j| := by rw [abs_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (gelbrich_abs_entry_le_trace hS i j) (abs_nonneg _)

theorem gelbrich_cov_entry_bound {p : ℕ} (ρ : ℝ) {H S : MatCompactBridge p}
    (hH : H.PosSemidef) (hS : S ∈ covGelbrichSet ρ H) (i j : Fin p) :
    |S i j| ≤ 2 * ρ ^ 2 + 4 * (p : ℝ) * ((∑ k : Fin p, ∑ l : Fin p, |H l k|) + 1) := by
  rw [covGelbrichSet, Set.mem_ofPred_eq] at hS
  let R := psdSqrt H
  have hRdef : R = CFC.sqrt H := platform_sqrt_eq_cfc H hH
  have hR : R.PosSemidef := by rw [hRdef]; exact (CFC.sqrt_nonneg _).posSemidef
  have hRR : R * R = H := by rw [hRdef, CFC.sqrt_mul_sqrt_self H hH.nonneg]
  have hRSR : (R * S * R).PosSemidef := by
    simpa only [hR.isHermitian.eq] using hS.1.conjTranspose_mul_mul_same R
  let B := psdSqrt (R * S * R)
  have hBdef : B = CFC.sqrt (R * S * R) := platform_sqrt_eq_cfc _ hRSR
  have hB : B.PosSemidef := by rw [hBdef]; exact (CFC.sqrt_nonneg _).posSemidef
  have hBB : B * B = R * S * R := by rw [hBdef, CFC.sqrt_mul_sqrt_self _ hRSR.nonneg]
  let K := ∑ k : Fin p, ∑ l : Fin p, |H l k|
  let a := 2 * (K + 1)
  have hK : 0 ≤ K := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have ha : 0 < a := by dsimp [a]; positivity
  have ht := hS.1.trace_nonneg
  have hp : (B * B).trace ≤ K * S.trace := by
    rw [hBB, Matrix.trace_mul_cycle, hRR, Matrix.trace_mul_comm]
    exact gelbrich_trace_product_bound hS.1
  have hdiv : (B * B).trace / a ≤ S.trace / 2 := by
    apply (div_le_iff₀ ha).2
    dsimp [a]
    nlinarith [mul_nonneg hK ht]
  have hh : S.trace + H.trace - 2 * B.trace ≤ ρ ^ 2 := by
    have hh := hS.2
    rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at hh
    exact hh
  have hbound := gelbrich_trace_sq_bound hB.isHermitian ha
  have htrace : S.trace ≤ 2 * ρ ^ 2 + 2 * (p : ℝ) * a := by
    linarith [hH.trace_nonneg]
  refine (gelbrich_abs_entry_le_trace hS.1 i j).trans ?_
  dsimp [a, K] at htrace
  linarith

theorem gelbrich_compact {p : ℕ} (ρ : ℝ) {H : MatCompactBridge p} (hH : H.PosSemidef) :
    IsCompact (covGelbrichSet ρ H) := by
  let C := 2 * ρ ^ 2 + 4 * (p : ℝ) * ((∑ k : Fin p, ∑ l : Fin p, |H l k|) + 1)
  have hk : IsCompact (Set.pi Set.univ (fun _ : Fin p =>
      Set.pi Set.univ (fun _ : Fin p => Set.Icc (-C) C))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hk.of_isClosed_subset (gelbrich_closed ρ hH) ?_
  intro S hS
  exact Set.mem_pi.mpr fun i _ => Set.mem_pi.mpr fun j _ =>
    (abs_le.mp (gelbrich_cov_entry_bound ρ hH hS i j))

theorem gelbrich_frob_attained {p : ℕ} (ρ : ℝ) (D H : MatCompactBridge p) (hH : H.PosSemidef) :
    ∃ Sstar ∈ covGelbrichSet ρ H, ∀ S ∈ covGelbrichSet ρ H, frob D S ≤ frob D Sstar := by
  have hf : Continuous fun S : MatCompactBridge p => frob D S := by
    simp only [frob, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    fun_prop
  exact (gelbrich_compact ρ hH).exists_isMaxOn ⟨H, gelbrich_center_mem ρ H hH⟩ hf.continuousOn



end Attainment

end ProveA4CompactBridge
open ProveA4CompactBridge

namespace ProveA4PlanarDual

set_option autoImplicit false

private theorem linear_functional_plane (f : StrongDual ℝ (ℝ × ℝ)) (z : ℝ × ℝ) :
    f z = f (1, 0) * z.1 + f (0, 1) * z.2 := by
  have hz : z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp [smul_eq_mul]
  conv_lhs => rw [hz]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

theorem planar_lagrange_separation {E : Set (ℝ × ℝ)} (hE : Convex ℝ E) (hclosed : IsClosed E)
    (hup : ∀ (x y t : ℝ), (x, y) ∈ E → x ≤ t → (t, y) ∈ E)
    {b m ε : ℝ} (hε : 0 < ε) (hm : (b, m) ∈ E) (hout : (b, m + ε) ∉ E) :
    ∃ γ : ℝ, 0 ≤ γ ∧ ∃ v : ℝ, v < m + ε ∧ ∀ z ∈ E, z.2 + γ * (b - z.1) ≤ v := by
  obtain ⟨f,t,ht,htout⟩ := geometric_hahn_banach_closed_point hE hclosed hout
  let a := f (1, 0)
  let c := f (0, 1)
  have hf (z : ℝ × ℝ) : f z = a * z.1 + c * z.2 := linear_functional_plane f z
  have hfm := ht (b,m) hm
  rw [hf] at hfm htout
  change a * b + c * m < t at hfm
  change t < a * b + c * (m + ε) at htout
  have hc : 0 < c := by
    by_contra! hnc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hnc hε.le]
  have ha : a ≤ 0 := by
    by_contra! hna
    let x := b + (max 0 (t - (a * b + c * m)) + 1) / a
    have hx : b ≤ x := by
      dsimp [x]
      exact le_add_of_nonneg_right (div_nonneg (by positivity) hna.le)
    have hfx := ht (x,m) (hup b m x hm hx)
    rw [hf] at hfx
    change a * x + c * m < t at hfx
    have hid : a * x = a * b + (max 0 (t - (a * b + c * m)) + 1) := by
      dsimp [x]
      field_simp
    rw [hid] at hfx
    linarith [le_max_right 0 (t - (a * b + c * m))]
  refine ⟨-a / c, div_nonneg (neg_nonneg.mpr ha) hc.le, (t - a * b) / c, ?_, ?_⟩
  · exact (div_lt_iff₀ hc).2 (by linarith)
  · intro z hz
    have hz' := ht z hz
    rw [hf] at hz'
    apply (le_div_iff₀ hc).2
    have hrel : (z.2 + -a / c * (b - z.1)) * c = c * z.2 - a * (b - z.1) := by
      field_simp
      <;> ring
    rw [hrel]
    linarith


end ProveA4PlanarDual
open ProveA4PlanarDual

namespace ProveA4FeasibleGraph

open Matrix WassMMSE.Sandwich WassersteinDRO.Gelbrich
open scoped MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
private abbrev MatFeasibleGraph (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

noncomputable def gelbrichCost {d : ℕ} (H S : MatFeasibleGraph d) : ℝ :=
  S.trace + H.trace - 2 * (psdSqrt (psdSqrt H * S * psdSqrt H)).trace

theorem gelbrich_mem_iff_cost {d : ℕ} {S H : MatFeasibleGraph d} {ρ : ℝ} :
    S ∈ covGelbrichSet ρ H ↔ S.PosSemidef ∧ gelbrichCost H S ≤ ρ ^ 2 := by
  simp [covGelbrichSet, gelbrichCost, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

theorem gelbrich_cost_continuousOn {d : ℕ} {H : MatFeasibleGraph d} (hH : H.PosSemidef) :
    ContinuousOn (gelbrichCost H) {S | S.PosSemidef} := by
  let R := psdSqrt H
  have hR : R.PosSemidef := by
    dsimp [R]
    rw [platform_sqrt_eq_cfc H hH]
    exact (CFC.sqrt_nonneg _).posSemidef
  have hmaps : Set.MapsTo (fun S : MatFeasibleGraph d => R * S * R) {S | S.PosSemidef} {S | S.PosSemidef} := by
    intro S hS
    change (R * S * R).PosSemidef
    simpa only [hR.isHermitian.eq] using hS.conjTranspose_mul_mul_same R
  have hc : ContinuousOn (fun S : MatFeasibleGraph d => psdSqrt (R * S * R)) {S | S.PosSemidef} :=
    platform_sqrt_continuousOn_psd.comp (by fun_prop) hmaps
  have ht : Continuous fun S : MatFeasibleGraph d => S.trace := by
    simp only [Matrix.trace]
    fun_prop
  unfold gelbrichCost
  exact ((ht.add continuous_const).continuousOn).sub
    (continuousOn_const.mul (ht.comp_continuousOn hc))

theorem gelbrich_cost_convexOn {d : ℕ} {H : MatFeasibleGraph d} (hH : H.PosSemidef) :
    ConvexOn ℝ {S : MatFeasibleGraph d | S.PosSemidef} (gelbrichCost H) := by
  refine ⟨?_, ?_⟩
  · have heq : {S : MatFeasibleGraph d | S.PosSemidef} = Set.Ici (0 : MatFeasibleGraph d) := by
      ext S
      change S.PosSemidef ↔ 0 ≤ S
      exact (Matrix.nonneg_iff_posSemidef (A := S)).symm
    rw [heq]
    exact convex_Ici _
  · intro X hX Y hY a b ha hb hab
    obtain ⟨Cx,hCx,htx⟩ := (gelbrich_polar_cross_max hX hH).1
    obtain ⟨Cy,hCy,hty⟩ := (gelbrich_polar_cross_max hY hH).1
    have hD := (hCx.smul ha).add (hCy.smul hb)
    have hthird : a • H + b • H = H := by rw [← add_smul, hab, one_smul]
    rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_smul, Matrix.fromBlocks_add, hthird,
      ← Matrix.transpose_smul, ← Matrix.transpose_smul, ← Matrix.transpose_add] at hD
    have hXY := (hX.smul ha).add (hY.smul hb)
    have ht := (gelbrich_polar_cross_max hXY hH).2 _ hD
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htx, hty] at ht
    simp only [gelbrichCost, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    nlinarith only [ht, congrArg (fun t : ℝ => t * H.trace) hab]

noncomputable def gelbrichFrontier {d : ℕ} (D H : MatFeasibleGraph d) : Set (ℝ × ℝ) :=
    {z | ∃ S : MatFeasibleGraph d, S.PosSemidef ∧ gelbrichCost H S ≤ z.1 ∧ z.2 ≤ frob D S}

theorem gelbrichFrontier_convex {d : ℕ} (D H : MatFeasibleGraph d) (hH : H.PosSemidef) :
    Convex ℝ (gelbrichFrontier D H) := by
  rintro x ⟨S,hS,hSx,hSy⟩ y ⟨T,hT,hTx,hTy⟩ a b ha hb hab
  refine ⟨a • S + b • T, (hS.smul ha).add (hT.smul hb), ?_, ?_⟩
  · change gelbrichCost H (a • S + b • T) ≤ a * x.1 + b * y.1
    exact ((gelbrich_cost_convexOn hH).2 hS hT ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hSx ha) (mul_le_mul_of_nonneg_left hTx hb))
  · change a * x.2 + b * y.2 ≤ frob D (a • S + b • T)
    simp only [frob, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hSy ha) (mul_le_mul_of_nonneg_left hTy hb)


open Filter Topology

theorem gelbrichFrontier_closed {d : ℕ} (D H : MatFeasibleGraph d) (hH : H.PosSemidef) :
    IsClosed (gelbrichFrontier D H) := by
  apply isClosed_of_closure_subset
  intro z hz
  let u := max z.1 0 + 1
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hzu : z.1 < u := by dsimp [u]; linarith [le_max_left z.1 0]
  let R := Real.sqrt u
  have hR : R ^ 2 = u := Real.sq_sqrt hu
  let K := covGelbrichSet R H
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp
    (gelbrich_compact R hH)
  have hFc : Continuous fun S : K => gelbrichCost H S.val :=
    continuousOn_iff_continuous_domRestrict.mp <|
      (gelbrich_cost_continuousOn hH).mono (fun _ h => h.1)
  have hfc : Continuous fun S : K => frob D S.val := by
    have h : Continuous fun S : MatFeasibleGraph d => frob D S := by
      simp only [frob, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      fun_prop
    exact h.comp continuous_subtype_val
  let B : Set (K × (ℝ × ℝ)) :=
    {p | gelbrichCost H p.1.val ≤ p.2.1 ∧ p.2.2 ≤ frob D p.1.val}
  have hB : IsClosed B := (isClosed_le (hFc.comp continuous_fst) (continuous_fst.comp continuous_snd)).inter
    (isClosed_le (continuous_snd.comp continuous_snd) (hfc.comp continuous_fst))
  have hP : IsClosed (Prod.snd '' B) := isClosedMap_snd_of_compactSpace _ hB
  haveI : NeBot (𝓝[gelbrichFrontier D H] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hE : ∀ᶠ y in 𝓝[gelbrichFrontier D H] z, y ∈ gelbrichFrontier D H :=
    self_mem_nhdsWithin
  have hU : ∀ᶠ y : ℝ × ℝ in 𝓝[gelbrichFrontier D H] z, y.1 < u :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_fst continuous_const).mem_nhds hzu)
  have hmem : ∀ᶠ y in 𝓝[gelbrichFrontier D H] z, y ∈ Prod.snd '' B := by
    filter_upwards [hE, hU] with y hy hyu
    obtain ⟨S,hS,hSy,hfSy⟩ := hy
    have hSK : S ∈ K := gelbrich_mem_iff_cost.mpr ⟨hS, by rw [hR]; exact hSy.trans hyu.le⟩
    exact ⟨(⟨S,hSK⟩,y), ⟨hSy,hfSy⟩, rfl⟩
  have hz' : z ∈ Prod.snd '' B := hP.mem_of_tendsto
    (f := id) (tendsto_id.mono_left nhdsWithin_le_nhds) hmem
  obtain ⟨⟨S,y⟩, hS, he⟩ := hz'
  have hy : y ∈ gelbrichFrontier D H := ⟨S.val,S.property.1,hS.1,hS.2⟩
  exact he ▸ hy


theorem gelbrich_cost_nonneg {d : ℕ} {H S : MatFeasibleGraph d} (hH : H.PosSemidef) (hS : S.PosSemidef) :
    0 ≤ gelbrichCost H S := by
  obtain ⟨C,hC,hCt⟩ := (gelbrich_polar_cross_max hS hH).1
  let I : MatFeasibleGraph d := 1
  let W := Matrix.fromRows I (-I)
  have h := (hC.conjTranspose_mul_mul_same W).trace_nonneg
  simp only [W, I, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_fromRows,
    Matrix.transpose_neg, Matrix.transpose_one, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_transpose] at h
  unfold gelbrichCost
  rw [← hCt]
  linarith


end ProveA4FeasibleGraph
open ProveA4FeasibleGraph

namespace ProveA4Penalized

open Matrix WassMMSE.Sandwich WassersteinDRO.Gelbrich
open scoped MatrixOrder Matrix.Norms.L2Operator

private abbrev MatPenalized (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private theorem tr_psd_mul_nonneg {d : ℕ} {Q X : MatPenalized d}
    (hQ : Q.PosSemidef) (hX : X.PosSemidef) : 0 ≤ (Q * X).trace := by
  let R := CFC.sqrt Q
  have hR : R.PosSemidef := (CFC.sqrt_nonneg Q).posSemidef
  have hRR : R * R = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  rw [← hRR, ← Matrix.trace_mul_cycle R X R]
  simpa only [hR.isHermitian.eq] using (hX.conjTranspose_mul_mul_same R).trace_nonneg

private theorem schur_cost_psd {d : ℕ} {S C H K : MatPenalized d}
    (h : (Matrix.fromBlocks S C Cᵀ H).PosSemidef) :
    (S - C * K - Kᵀ * Cᵀ + Kᵀ * H * K).PosSemidef := by
  let W := Matrix.fromBlocks (1 : MatPenalized d) (0 : MatPenalized d) (-K) (0 : MatPenalized d)
  have hW := h.conjTranspose_mul_mul_same W
  simp only [W, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_neg,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg,
    Matrix.neg_mul, add_zero, zero_add] at hW
  have h11 := hW.submatrix (Sum.inl : Fin d → Fin d ⊕ Fin d)
  convert h11 using 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.add_mul, Matrix.neg_mul,
    neg_add_rev, neg_neg, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
  ring

theorem gelbrich_penalized_upper {d : ℕ} {D S H K : MatPenalized d} {γ : ℝ}
    (hD : D.IsHermitian) (hS : S.PosSemidef) (hH : H.PosSemidef)
    (hQ : (γ • (1 : MatPenalized d) - D).PosSemidef) (hK : Kᵀ = K)
    (hKQ : K * (γ • (1 : MatPenalized d) - D) = γ • 1)
    (hQK : (γ • (1 : MatPenalized d) - D) * K = γ • 1) :
    frob D S - γ * (S - (2 : ℝ) • psdSqrt (psdSqrt H * S * psdSqrt H)).trace ≤ γ * (K * H).trace := by
  obtain ⟨C,hC,hCt⟩ := (gelbrich_polar_cross_max hS hH).1
  let Q := γ • (1 : MatPenalized d) - D
  have hc := tr_psd_mul_nonneg hQ (schur_cost_psd (K := K) hC)
  have htD : Dᵀ = D := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.eq
  have h1 : (Q * (C * K)).trace = γ * C.trace := by
    rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc, hKQ, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  have h2 : (Q * (Kᵀ * Cᵀ)).trace = γ * C.trace := by
    rw [hK, ← Matrix.mul_assoc, hQK, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      Matrix.trace_transpose, smul_eq_mul]
  have h3 : (Q * (Kᵀ * H * K)).trace = γ * (K * H).trace := by
    rw [hK, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, hQK, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
  have h4 : (Q * S).trace = γ * S.trace - frob D S := by
    simp [Q, frob, htD, Matrix.sub_mul, Matrix.trace_smul,
      Matrix.trace_sub, smul_eq_mul]
  change 0 ≤ (Q * (S - C * K - Kᵀ * Cᵀ + Kᵀ * H * K)).trace at hc
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, h1, h2, h3, h4] at hc
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, ← hCt]
  linarith


theorem gelbrich_penalized_exact {d : ℕ} {D H K : MatPenalized d} {γ : ℝ}
    (hD : D.IsHermitian) (hH : H.PosSemidef) (hγ : 0 ≤ γ)
    (hQ : (γ • (1 : MatPenalized d) - D).PosSemidef) (hK : Kᵀ = K)
    (hKQ : K * (γ • (1 : MatPenalized d) - D) = γ • 1)
    (hQK : (γ • (1 : MatPenalized d) - D) * K = γ • 1) :
    let J := fun S : MatPenalized d =>
      frob D S - γ * (S - (2 : ℝ) • psdSqrt (psdSqrt H * S * psdSqrt H)).trace
    (⨆ (S : MatPenalized d) (_ : S.PosSemidef), (J S : EReal)) = ((γ * (K * H).trace : ℝ) : EReal) := by
  intro J
  have hu (S : MatPenalized d) (hS : S.PosSemidef) : J S ≤ γ * (K * H).trace :=
    gelbrich_penalized_upper hD hS hH hQ hK hKQ hQK
  let S := K * H * K
  let C := K * H
  have htH : Hᵀ = H := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq
  have htD : Dᵀ = D := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.eq
  have hS : S.PosSemidef := by
    simpa only [S, Matrix.conjTranspose_eq_transpose_of_trivial, hK] using hH.conjTranspose_mul_mul_same K
  have hblock : (Matrix.fromBlocks S C Cᵀ H).PosSemidef := by
    have h := hH.conjTranspose_mul_mul_same (Matrix.fromCols K (1 : MatPenalized d))
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_fromCols,
      Matrix.transpose_one, Matrix.fromRows_mul, Matrix.mul_fromCols, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.transpose_mul,
      Matrix.one_mul, Matrix.mul_one, htH, hK, C, S] using h
  have hcross := (gelbrich_polar_cross_max hS hH).2 _ hblock
  have hd : ((γ • (1 : MatPenalized d) - D) * S).trace = γ * (K * H).trace := by
    dsimp only [S]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQK, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
  have hDform : ((γ • (1 : MatPenalized d) - D) * S).trace = γ * S.trace - frob D S := by
    simp [frob, htD, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
  have hl : γ * (K * H).trace ≤ J S := by
    dsimp only [J]
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    change (K * H).trace ≤ _ at hcross
    linarith [mul_le_mul_of_nonneg_left hcross hγ]
  exact le_antisymm (iSup_le fun X => iSup_le fun hX => EReal.coe_le_coe (hu X hX))
    (le_iSup_of_le S (le_iSup_of_le hS (EReal.coe_le_coe hl)))


theorem gelbrich_posdef_shift {d : ℕ} {D : MatPenalized d} (hD : D.IsHermitian) {γ : ℝ}
    (hg : lamMax D < γ) : (γ • (1 : MatPenalized d) - D).PosDef := by
  classical
  let U := hD.eigenvectorUnitary
  let f := Unitary.conjStarAlgAut ℝ (MatPenalized d) U
  have he (i : Fin d) : hD.eigenvalues i < γ := by
    have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
    have hm : hD.eigenvalues i ≤ lamMax D := by
      unfold lamMax
      rw [dif_pos ⟨hD, hd⟩]
      exact Finset.le_sup' (f := hD.eigenvalues) (Finset.mem_univ i)
    exact hm.trans_lt hg
  have hfD : f (diagonal hD.eigenvalues) = D := by
    simpa [f, U, Function.comp_def] using hD.spectral_theorem.symm
  have hh : diagonal (fun i => γ - hD.eigenvalues i) = γ • (1 : MatPenalized d) - diagonal hD.eigenvalues := by
    ext i j
    by_cases hij : i = j <;> simp [hij, smul_eq_mul]
  have hf : f (diagonal fun i => γ - hD.eigenvalues i) = γ • (1 : MatPenalized d) - D := by
    rw [hh, map_sub, map_smul, map_one, hfD]
  have hp : (diagonal fun i => γ - hD.eigenvalues i).PosDef :=
    Matrix.PosDef.diagonal fun i => sub_pos.mpr (he i)
  have hU : Function.Injective ((U : MatPenalized d)ᴴ).mulVec := by
    intro x y hxy
    have hxy' := congrArg (fun v => (U : MatPenalized d) *ᵥ v) hxy
    have hu : (U : MatPenalized d) * (U : MatPenalized d)ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose, ← Unitary.coe_star]
      exact Unitary.coe_mul_star_self U
    change (U : MatPenalized d) *ᵥ ((U : MatPenalized d)ᴴ *ᵥ x) =
      (U : MatPenalized d) *ᵥ ((U : MatPenalized d)ᴴ *ᵥ y) at hxy'
    simpa only [Matrix.mulVec_mulVec, hu, Matrix.one_mulVec] using hxy' 
  rw [← hf]
  simpa [f, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
    hp.conjTranspose_mul_mul_same (B := (U : MatPenalized d)ᴴ) hU

theorem gelbrich_penalized_strict {d : ℕ} {D H : MatPenalized d} {γ : ℝ}
    (hD : D.IsHermitian) (hH : H.PosSemidef) (hγ : 0 ≤ γ) (hg : lamMax D < γ) :
    (⨆ (S : MatPenalized d) (_ : S.PosSemidef),
       ((frob D S - γ * (S - (2 : ℝ) • psdSqrt (psdSqrt H * S * psdSqrt H)).trace : ℝ) : EReal)) =
     ((γ ^ 2 * frob (γ • (1 : MatPenalized d) - D)⁻¹ H : ℝ) : EReal) := by
  let Q := γ • (1 : MatPenalized d) - D
  let K := γ • Q⁻¹
  have hQ : Q.PosDef := gelbrich_posdef_shift hD hg
  have hQi : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  have htQ : Qᵀ = Q := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  have hK : Kᵀ = K := by simp only [K, Matrix.transpose_smul, Matrix.transpose_nonsing_inv, htQ]
  have hKQ : K * Q = γ • 1 := by rw [show K = γ • Q⁻¹ from rfl, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hQi]
  have hQK : Q * K = γ • 1 := by rw [show K = γ • Q⁻¹ from rfl, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hQi]
  rw [gelbrich_penalized_exact hD hH hγ hQ.posSemidef hK hKQ hQK]
  congr 1
  change γ * (K * H).trace = γ ^ 2 * ((Q⁻¹)ᵀ * H).trace
  simp only [K, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.transpose_nonsing_inv, htQ]
  ring


theorem gelbrich_a4_weak_duality {d : ℕ} (D H : MatPenalized d) (hD : D.IsHermitian)
    (hH : H.PosSemidef) (ρ : ℝ) :
    (⨆ (S : MatPenalized d) (_ : S ∈ covGelbrichSet ρ H), (frob D S : EReal)) ≤
      ⨅ (γ : ℝ) (_ : 0 ≤ γ ∧ lamMax D < γ),
        ((γ * (ρ ^ 2 + frob (γ • (γ • (1 : MatPenalized d) - D)⁻¹ - 1) H) : ℝ) : EReal) := by
  refine le_iInf fun γ => le_iInf fun hγ => iSup_le fun S => iSup_le fun hS => ?_
  rw [dual_obj_bridge]
  apply EReal.coe_le_coe
  let B := psdSqrt (psdSqrt H * S * psdSqrt H)
  have hJ : ((frob D S - γ * (S - (2 : ℝ) • B).trace : ℝ) : EReal) ≤
       ((γ ^ 2 * frob (γ • (1 : MatPenalized d) - D)⁻¹ H : ℝ) : EReal) := by
    rw [← gelbrich_penalized_strict hD hH hγ.1 hγ.2]
    exact le_iSup_of_le S (le_iSup_of_le hS.1 le_rfl)
  have hh : (S - (2 : ℝ) • B).trace ≤ ρ ^ 2 - H.trace := by
    have hs := hS.2
    change (S + H - (2 : ℝ) • B).trace ≤ ρ ^ 2 at hs
    simp only [Matrix.trace_sub, Matrix.trace_add] at hs ⊢
    linarith
  linarith [EReal.coe_le_coe_iff.mp hJ, mul_le_mul_of_nonneg_left hh hγ.1]


end ProveA4Penalized
open ProveA4Penalized

namespace ProveA4SpectralRay

open Matrix WassMMSE.Sandwich WassersteinDRO.Gelbrich
open scoped MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
private abbrev MatSpectralRay (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

theorem gelbrich_ray {d : ℕ} {D : MatSpectralRay d} (hD : D.IsHermitian) (i : Fin d) :
    ∃ V : MatSpectralRay d, V.PosSemidef ∧ V.trace = 1 ∧ frob D V = hD.eigenvalues i := by
  classical
  let U := hD.eigenvectorUnitary
  let f := Unitary.conjStarAlgAut ℝ (MatSpectralRay d) U
  let e : Fin d → ℝ := fun j => if j = i then 1 else 0
  let A := diagonal e
  have hd : f (diagonal hD.eigenvalues : MatSpectralRay d) = D := by
    simpa [f, U, Function.comp_def] using hD.spectral_theorem.symm
  have hs : Dᵀ = D := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.eq
  have hA : A.PosSemidef := Matrix.PosSemidef.diagonal (fun j => by dsimp [e]; split <;> norm_num)
  have hf (X : MatSpectralRay d) : (f X).trace = X.trace := by
    dsimp only [f]
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  refine ⟨f A, ?_, ?_, ?_⟩
  · simpa [f, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      hA.mul_mul_conjTranspose_same (U : MatSpectralRay d)
  · rw [hf]
    simp [A, e, Matrix.trace]
  · unfold frob
    rw [hs]
    conv_lhs => rw [← hd, ← map_mul, hf]
    rw [show A = diagonal e from rfl, Matrix.diagonal_mul_diagonal]
    simp [e, Matrix.trace, mul_ite]

theorem gelbrich_cost_le_trace_add {d : ℕ} {S H : MatSpectralRay d} (hH : H.PosSemidef)
    (hS : S.PosSemidef) : gelbrichCost H S ≤ S.trace + H.trace := by
  let R := psdSqrt H
  have hR : R.PosSemidef := by
    dsimp [R]
    rw [platform_sqrt_eq_cfc H hH]
    exact (CFC.sqrt_nonneg _).posSemidef
  have hP : (R * S * R).PosSemidef := by
    simpa only [hR.isHermitian.eq] using hS.conjTranspose_mul_mul_same R
  change S.trace + H.trace - 2 * (psdSqrt (R * S * R)).trace ≤ S.trace + H.trace
  rw [platform_sqrt_eq_cfc _ hP]
  have h := (CFC.sqrt_nonneg (R * S * R)).posSemidef.trace_nonneg
  linarith

theorem gelbrich_multiplier_ge_lamMax {d : ℕ} {D H : MatSpectralRay d} (hD : D.IsHermitian)
    (hH : H.PosSemidef) {γ b v : ℝ} (hγ : 0 ≤ γ)
    (hv : ∀ S : MatSpectralRay d, S.PosSemidef → frob D S + γ * (b - gelbrichCost H S) ≤ v) :
    lamMax D ≤ γ := by
  by_cases hd : 0 < d
  · unfold lamMax
    rw [dif_pos ⟨hD,hd⟩]
    apply Finset.sup'_le
    intro i _
    by_contra! hi
    obtain ⟨V,hV,hVt,hVf⟩ := gelbrich_ray hD i
    let t := (max 0 (v - γ * (b - H.trace)) + 1) / (hD.eigenvalues i - γ)
    have ht : 0 ≤ t := (div_pos (by positivity) (sub_pos.mpr hi)).le
    have htV : (t • V).PosSemidef := hV.smul ht
    have hC := gelbrich_cost_le_trace_add hH htV
    rw [Matrix.trace_smul, smul_eq_mul, hVt, mul_one] at hC
    have hvt := hv (t • V) htV
    have htf : frob D (t • V) = t * hD.eigenvalues i := by
      unfold frob at hVf ⊢
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hVf]
    rw [htf] at hvt
    have hlin := mul_le_mul_of_nonneg_left (sub_le_sub_left hC b) hγ
    have htid : t * (hD.eigenvalues i - γ) = max 0 (v - γ * (b - H.trace)) + 1 := by
      dsimp only [t]
      exact div_mul_cancel₀ _ (sub_pos.mpr hi).ne'
    nlinarith only [hvt, hlin, htid, le_max_right 0 (v - γ * (b - H.trace))]
  · simpa [lamMax, hd] using hγ


end ProveA4SpectralRay
open ProveA4SpectralRay


open Matrix Topology WassMMSE.Sandwich WassersteinDRO.Gelbrich
set_option autoImplicit false
private abbrev MatFullA4 (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

theorem solution {d : ℕ} (D Sh : Matrix (Fin d) (Fin d) ℝ) (hD : D.IsHermitian)
    (hSh : Sh.PosSemidef) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (∃ Ss ∈ covGelbrichSet ρ Sh, ∀ S ∈ covGelbrichSet ρ Sh, frob D S ≤ frob D Ss) ∧
    (⨆ (S : Matrix (Fin d) (Fin d) ℝ) (_ : S ∈ covGelbrichSet ρ Sh), (frob D S : EReal)) =
      ⨅ (γ : ℝ) (_ : 0 ≤ γ ∧ lamMax D < γ),
        ((γ * (ρ ^ 2 + frob (γ • (γ • (1 : Matrix (Fin d) (Fin d) ℝ) - D)⁻¹ - 1) Sh) : ℝ) :
          EReal) := by
  have hat := gelbrich_frob_attained ρ D Sh hSh
  refine ⟨hat, le_antisymm (gelbrich_a4_weak_duality D Sh hD hSh ρ) ?_⟩
  obtain ⟨Sstar,hSstar,hmax⟩ := hat
  let m := frob D Sstar
  let b := ρ ^ 2
  have hb : 0 ≤ b := sq_nonneg ρ
  have hsup : (⨆ (S : MatFullA4 d) (_ : S ∈ covGelbrichSet ρ Sh), (frob D S : EReal)) = (m : EReal) :=
    le_antisymm (iSup_le fun S => iSup_le fun hS => EReal.coe_le_coe (hmax S hS))
      (le_iSup_of_le Sstar (le_iSup_of_le hSstar le_rfl))
  rw [hsup]
  by_contra! hlt
  obtain ⟨x,hx,hxlt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  have hmx : m < x := by exact_mod_cast hx
  let E := gelbrichFrontier D Sh
  have hm : (b,m) ∈ E := ⟨Sstar,hSstar.1,(gelbrich_mem_iff_cost.mp hSstar).2,le_rfl⟩
  have hnot : (b, m + (x-m)) ∉ E := by
    rintro ⟨S,hS,hSc,hSf⟩
    have h := hmax S (gelbrich_mem_iff_cost.mpr ⟨hS,hSc⟩)
    change m + (x-m) ≤ frob D S at hSf
    change frob D S ≤ m at h
    linarith
  obtain ⟨γ,hγ,v,hv,hbd⟩ := planar_lagrange_separation
    (gelbrichFrontier_convex D Sh hSh) (gelbrichFrontier_closed D Sh hSh)
    (fun u y t ⟨S,hS,hSc,hSf⟩ hut => ⟨S,hS,hSc.trans hut,hSf⟩)
    (sub_pos.mpr hmx) hm hnot
  have hbound (S : MatFullA4 d) (hS : S.PosSemidef) :
      frob D S + γ * (b - gelbrichCost Sh S) ≤ v :=
    hbd (gelbrichCost Sh S, frob D S) ⟨S,hS,le_rfl,le_rfl⟩
  have hthreshold := gelbrich_multiplier_ge_lamMax hD hSh hγ hbound
  have hvx : v < x := by linarith
  let δ := (x-v) / (2*(b+1))
  have hden : 0 < 2 * (b + 1) := by positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr hvx) hden
  have hδid : δ * (2*(b+1)) = x-v := div_mul_cancel₀ _ hden.ne'
  have hmix : v + δ * b < x := by nlinarith [mul_nonneg hδ.le hb]
  let g := γ + δ
  have hg : 0 ≤ g := add_nonneg hγ hδ.le
  have hgl : lamMax D < g := hthreshold.trans_lt (lt_add_of_pos_right _ hδ)
  have hstrictBd (S : MatFullA4 d) (hS : S.PosSemidef) :
      frob D S + g * (b - gelbrichCost Sh S) ≤ v + δ*b := by
    dsimp only [g]
    nlinarith only [hbound S hS, mul_nonneg hδ.le (gelbrich_cost_nonneg hSh hS)]
  have hupper : ((g ^ 2 * frob (g • (1 : MatFullA4 d) - D)⁻¹ Sh : ℝ) : EReal) ≤
        ((v + δ*b - g*(b-Sh.trace) : ℝ) : EReal) := by
    rw [← gelbrich_penalized_strict hD hSh hg hgl]
    refine iSup_le fun S => iSup_le fun hS => EReal.coe_le_coe ?_
    have h := hstrictBd S hS
    simp only [gelbrichCost, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at h ⊢
    linarith
  have hobj : g * (ρ^2 + frob (g • (g • (1 : MatFullA4 d) - D)⁻¹ - 1) Sh) < x := by
    rw [dual_obj_bridge]
    have hh := EReal.coe_le_coe_iff.mp hupper
    change g * (b - Sh.trace) + g ^ 2 * frob (g • (1 : MatFullA4 d) - D)⁻¹ Sh < x
    linarith
  have hle : (⨅ (γ : ℝ) (_ : 0 ≤ γ ∧ lamMax D < γ),
        ((γ * (ρ ^ 2 + frob (γ • (γ • (1 : MatFullA4 d) - D)⁻¹ - 1) Sh) : ℝ) : EReal))
      ≤ (x : EReal) :=
    iInf_le_of_le g (iInf_le_of_le ⟨hg,hgl⟩ (EReal.coe_le_coe hobj.le))
  exact (not_lt_of_ge hle) hxlt


