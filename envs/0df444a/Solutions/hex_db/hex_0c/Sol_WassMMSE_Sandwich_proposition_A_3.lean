-- Prove2me | solution 1 for WassMMSE.Sandwich.proposition_A_3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T06:05:59.479512+00:00
-- url     : https://prove2.me/submissions/3dffcbbf-13ac-48b9-812e-fdb596750c8c

import Mathlib
import Definitions.hex_6a.hex_0c.Def_WassInvCov_Shrinkage_Setting

/- The block-polar covariance helper is taken from Yasufumi Nakata's accepted
   proof of WassMMSE.Sandwich.lemma_A_6 (Prove2Me submission
   d10e9a6b-a5cc-486b-b347-ce8497c8c8ce). The supporting code is carried over from the accepted A.4(i) solution. -/
set_option autoImplicit false

namespace ProveA4A6

open Matrix WassersteinDRO.Gelbrich WassMMSE.Sandwich
open scoped MatrixOrder Matrix.Norms.L2Operator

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

end Sqrt

end ProveA4CheckedBridge
open ProveA4CheckedBridge

namespace ProveA4FeasibleGraph

open Matrix WassMMSE.Sandwich WassersteinDRO.Gelbrich
open scoped MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
private abbrev MatFeasibleGraph (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

noncomputable def gelbrichCost {d : ℕ} (H S : MatFeasibleGraph d) : ℝ :=
  S.trace + H.trace - 2 * (psdSqrt (psdSqrt H * S * psdSqrt H)).trace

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




open Filter Topology

-- Candidate helper for the A.3 boundary branch: not Lean-compiled yet.
theorem tendsto_right_affine_sup_ereal {ι : Type*} (a b : ι → ℝ) (C x : ℝ)
    (hb : ∀ i, b i ≤ C) :
    Tendsto (fun y : ℝ => ⨆ i, ((a i + y * b i : ℝ) : EReal))
      (𝓝[>] x) (𝓝 (⨆ i, ((a i + x * b i : ℝ) : EReal))) := by
  let F := fun y : ℝ => ⨆ i, ((a i + y * b i : ℝ) : EReal)
  change Tendsto F (𝓝[>] x) (𝓝 (F x))
  have hmem (t : ℝ) (i : ι) :
      ((a i + t * b i : ℝ) : EReal) ≤ F t := le_iSup (fun j => ((a j + t * b j : ℝ) : EReal)) i
  apply tendsto_order.2
  constructor
  · intro s hs
    have hex : ∃ i, s < ((a i + x * b i : ℝ) : EReal) := by
      by_contra! hn
      exact (not_le_of_gt hs) (iSup_le hn)
    obtain ⟨i, hi⟩ := hex
    have hc : Continuous (fun y : ℝ => ((a i + y * b i : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp (by fun_prop)
    have he : ∀ᶠ y in 𝓝 x, s < ((a i + y * b i : ℝ) : EReal) :=
      (isOpen_lt continuous_const hc).mem_nhds hi
    have he' : ∀ᶠ y in 𝓝[>] x, s < ((a i + y * b i : ℝ) : EReal) := nhdsWithin_le_nhds he
    exact he'.mono fun y hy => hy.trans_le (hmem y i)
  · intro s hs
    obtain ⟨r, hr, hrs⟩ := EReal.lt_iff_exists_real_btwn.mp hs
    have hic (i : ι) : a i + x * b i ≤ r :=
      EReal.coe_le_coe_iff.mp ((hmem x i).trans hr.le)
    have hc : Continuous (fun y : ℝ => ((r + (y - x) * C : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp (by fun_prop)
    have ht : ∀ᶠ y in 𝓝 x, ((r + (y - x) * C : ℝ) : EReal) < s :=
      (isOpen_lt hc continuous_const).mem_nhds (by simpa using hrs)
    have hx : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
    filter_upwards [hx, nhdsWithin_le_nhds ht] with y hy hys
    refine lt_of_le_of_lt (iSup_le fun i => EReal.coe_le_coe ?_) hys
    have h := mul_le_mul_of_nonneg_left (hb i) (sub_nonneg.mpr hy.le)
    nlinarith only [hic i, h]


-- Candidate helpers, not Lean-compiled. Append above the theorem solution
-- to a local copy of the accepted A.4(i) bundle plus A3RightAffineSup-draft.
open Filter Topology Matrix WassMMSE.Sandwich WassersteinDRO.Gelbrich
open ProveA4FeasibleGraph ProveA4Penalized ProveA4SpectralRay
section CandidateA3
private abbrev A3Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

noncomputable def a3J {d : ℕ} (D H : A3Mat d) (γ : ℝ) (S : A3Mat d) : ℝ :=
  frob D S - γ * (S - (2 : ℝ) • psdSqrt (psdSqrt H * S * psdSqrt H)).trace

noncomputable def a3V {d : ℕ} (D H : A3Mat d) (γ : ℝ) : EReal :=
  ⨆ (S : A3Mat d) (_ : S.PosSemidef), (a3J D H γ S : EReal)

noncomputable def a3Formula {d : ℕ} (D H : A3Mat d) (g : ℝ) : EReal :=
  (g ^ 2 * frob (g • (1 : A3Mat d) - D)⁻¹ H : ℝ)

theorem a3J_as_affine {d : ℕ} (D H S : A3Mat d) (γ : ℝ) :
    a3J D H γ S = frob D S + γ * (H.trace - gelbrichCost H S) := by
  simp only [a3J, gelbrichCost, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  ring

theorem a3V_as_affine {d : ℕ} (D H : A3Mat d) (γ : ℝ) :
    a3V D H γ =
      ⨆ S : {S : A3Mat d // S.PosSemidef},
        ((frob D S.val + γ * (H.trace - gelbrichCost H S.val) : ℝ) : EReal) := by
  unfold a3V
  simp only [a3J_as_affine]
  apply le_antisymm
  · exact iSup_le fun S => iSup_le fun hS => le_iSup
      (fun U : {U : A3Mat d // U.PosSemidef} =>
        ((frob D U.val + γ * (H.trace - gelbrichCost H U.val) : ℝ) : EReal)) ⟨S,hS⟩
  · exact iSup_le fun S => le_iSup_of_le S.val (le_iSup_of_le S.property le_rfl)

theorem a3_below_threshold {d : ℕ} {D H : A3Mat d} (hD : D.IsHermitian)
    (hH : H.PosSemidef) {γ : ℝ} (hγ : 0 ≤ γ) (hbad : γ < lamMax D) :
    a3V D H γ = ⊤ := by
  by_contra h
  have ht : a3V D H γ < ⊤ := lt_top_iff_ne_top.mpr h
  obtain ⟨v,hv,_⟩ := EReal.lt_iff_exists_real_btwn.mp ht
  have hbound (S : A3Mat d) (hS : S.PosSemidef) :
      frob D S + γ * (H.trace - gelbrichCost H S) ≤ v := by
    rw [← a3J_as_affine]
    apply EReal.coe_le_coe_iff.mp
    have hl : (a3J D H γ S : EReal) ≤ a3V D H γ :=
      le_iSup_of_le S (le_iSup_of_le hS le_rfl)
    exact hl.trans hv.le
  exact (not_le_of_gt hbad) (gelbrich_multiplier_ge_lamMax hD hH hγ hbound)

theorem a3_boundary {d : ℕ} {D H : A3Mat d} (hD : D.IsHermitian)
    (hH : H.PosSemidef) {γ : ℝ} (hγ : 0 ≤ γ) (heq : γ = lamMax D) :
    a3V D H γ = Filter.liminf (a3Formula D H) (𝓝[>] γ) := by
  have hright : Tendsto (a3V D H) (𝓝[>] γ) (𝓝 (a3V D H γ)) := by
    have hfun : a3V D H = fun t : ℝ =>
      ⨆ U : {U : A3Mat d // U.PosSemidef},
        ((frob D U.val + t * (H.trace - gelbrichCost H U.val) : ℝ) : EReal) :=
      funext (fun t => a3V_as_affine D H t)
    rw [hfun]
    exact tendsto_right_affine_sup_ereal
      (fun (S : {S : A3Mat d // S.PosSemidef}) => frob D S.val)
      (fun S => H.trace - gelbrichCost H S.val) H.trace γ
      (fun S => sub_le_self _ (gelbrich_cost_nonneg hH S.property))
  have hgt : ∀ᶠ g in 𝓝[>] γ, γ < g := self_mem_nhdsWithin
  have hcongr : a3V D H =ᶠ[𝓝[>] γ] a3Formula D H := hgt.mono fun g hg => by
    exact gelbrich_penalized_strict hD hH (hγ.trans hg.le) (heq ▸ hg)
  exact (hright.congr' hcongr).liminf_eq.symm

end CandidateA3




open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace ProveA3Gram

-- Candidate helper for Proposition A.3. Source-checked against pin 0df444a, not yet compiled.
theorem mul_eq_zero_of_weighted_compression_trace_eq_zero
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {T : Matrix m m ℝ} {Q : Matrix n n ℝ}
    (W : Matrix m n ℝ) (hT : T.PosSemidef) (hQ : Q.PosSemidef)
    (hQi : IsUnit Q.det) (h : (Q * (Wᴴ * T * W)).trace = 0) :
    T * W = 0 := by
  let A := CFC.sqrt T
  let R := CFC.sqrt Q
  have hA : A.PosSemidef := (CFC.sqrt_nonneg T).posSemidef
  have hR : R.PosSemidef := (CFC.sqrt_nonneg Q).posSemidef
  have hAA : A * A = T := CFC.sqrt_mul_sqrt_self T hT.nonneg
  have hRR : R * R = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have hL : (A * W * R)ᴴ * (A * W * R) = R * (Wᴴ * T * W) * R := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.isHermitian.eq,
      hR.isHermitian.eq, ← hAA]
    simp only [Matrix.mul_assoc]
  have hL0 : A * W * R = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by
    rw [hL, Matrix.trace_mul_cycle, hRR, h])
  have hAWQ : (A * W) * Q = 0 := calc
    (A * W) * Q = (A * W * R) * R := by rw [Matrix.mul_assoc (A * W) R R, hRR]
    _ = 0 := by rw [hL0, Matrix.zero_mul]
  have hAW : A * W = 0 := calc
    A * W = ((A * W) * Q) * Q⁻¹ := (Matrix.mul_nonsing_inv_cancel_right Q (A * W) hQi).symm
    _ = 0 := by rw [hAWQ, Matrix.zero_mul]
  calc
    T * W = A * (A * W) := by rw [← Matrix.mul_assoc, hAA]
    _ = 0 := by rw [hAW, Matrix.mul_zero]

end ProveA3Gram


-- Candidate A.3 equality case. Not yet Lean-compiled.
-- Append after A3GramKernel-draft and A3ThresholdGlue-draft.
open Matrix WassMMSE.Sandwich WassersteinDRO.Gelbrich
section CandidateA3Unique
private abbrev UMat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

theorem a3_eq_case {d : ℕ} {D S H K : UMat d} {γ : ℝ}
    (hD : D.IsHermitian) (hS : S.PosSemidef) (hH : H.PosSemidef)
    (hQ : (γ • (1 : UMat d) - D).PosSemidef)
    (hQi : IsUnit (γ • (1 : UMat d) - D).det) (hK : Kᵀ = K)
    (hKQ : K * (γ • (1 : UMat d) - D) = γ • 1)
    (hQK : (γ • (1 : UMat d) - D) * K = γ • 1)
    (hopt : a3J D H γ S = γ * (K * H).trace) : S = K * H * K := by
  obtain ⟨C,hC,hCt⟩ := (gelbrich_polar_cross_max hS hH).1
  let Q := γ • (1 : UMat d) - D
  let T := Matrix.fromBlocks S C Cᵀ H
  let W := Matrix.fromRows (1 : UMat d) (-K)
  have htD : Dᵀ = D := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.eq
  have htH : Hᵀ = H := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq
  have h1 : (Q * (C * K)).trace = γ * C.trace := by
    rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc, hKQ, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  have h2 : (Q * (Kᵀ * Cᵀ)).trace = γ * C.trace := by
    rw [hK, ← Matrix.mul_assoc, hQK, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      Matrix.trace_transpose, smul_eq_mul]
  have h3 : (Q * (Kᵀ * H * K)).trace = γ * (K * H).trace := by
    rw [hK, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, hQK, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
  have h4 : (Q * S).trace = γ * S.trace - frob D S := by
    simp [Q, frob, htD, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
  have hw : T * W = Matrix.fromRows (S - C * K) (Cᵀ - H * K) := by
    simp only [T, W, Matrix.fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_neg, sub_eq_add_neg]
  have hc : Wᴴ * T * W = S - C * K - Kᵀ * Cᵀ + Kᵀ * H * K := by
    rw [Matrix.mul_assoc, hw]
    simp only [W, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_fromRows,
      Matrix.transpose_one, Matrix.transpose_neg, Matrix.fromCols_mul_fromRows, Matrix.one_mul,
      Matrix.neg_mul, Matrix.mul_sub, neg_sub, Matrix.mul_assoc]
    abel
  have hz : (Q * (Wᴴ * T * W)).trace = 0 := by
    rw [hc]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, h1, h2, h3, h4]
    simp only [a3J, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, ← hCt] at hopt
    linarith
  have hw0 := ProveA3Gram.mul_eq_zero_of_weighted_compression_trace_eq_zero W hC hQ hQi hz
  rw [hw] at hw0
  have hup : S = C * K := by
    apply sub_eq_zero.mp
    ext i j
    simpa using congrArg (fun M : Matrix (Fin d ⊕ Fin d) (Fin d) ℝ => M (Sum.inl i) j) hw0
  have hlo : Cᵀ = H * K := by
    apply sub_eq_zero.mp
    ext i j
    simpa using congrArg (fun M : Matrix (Fin d ⊕ Fin d) (Fin d) ℝ => M (Sum.inr i) j) hw0
  have hCeq : C = K * H := by
    simpa only [Matrix.transpose_transpose, Matrix.transpose_mul, hK, htH] using congrArg Matrix.transpose hlo
  rw [hup, hCeq]

end CandidateA3Unique


-- Candidate glue for the strict attainment and uniqueness clause of A.3. Not yet compiled.
-- Append after A3RightAffineSup, ThresholdGlue, GramKernel, StrictUniquenessGlue.
open Matrix WassMMSE.Sandwich WassersteinDRO.Gelbrich
open ProveA4FeasibleGraph ProveA4Penalized
section CandidateA3Attainment
private abbrev AMat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

theorem a3_strict_attainment {d : ℕ} {D H : AMat d} (hD : D.IsHermitian)
    (hH : H.PosSemidef) {γ : ℝ} (hγ : 0 ≤ γ) (hg : lamMax D < γ) :
    let Q := γ • (1 : AMat d) - D
    let Sstar := γ ^ 2 • (Q⁻¹ * H * Q⁻¹)
    Sstar.PosSemidef ∧ (a3J D H γ Sstar : EReal) = a3V D H γ ∧
      ∀ S : AMat d, S.PosSemidef → (a3J D H γ S : EReal) = a3V D H γ → S = Sstar := by
  dsimp only
  let Q := γ • (1 : AMat d) - D
  let K := γ • Q⁻¹
  let Y := K * H * K
  have hQ : Q.PosDef := gelbrich_posdef_shift hD hg
  have hQi : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  have htQ : Qᵀ = Q := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  have hK : Kᵀ = K := by simp only [K, Matrix.transpose_smul, Matrix.transpose_nonsing_inv, htQ]
  have hKQ : K * Q = γ • 1 := by rw [show K = γ • Q⁻¹ from rfl, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hQi]
  have hQK : Q * K = γ • 1 := by rw [show K = γ • Q⁻¹ from rfl, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hQi]
  have htH : Hᵀ = H := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq
  have htD : Dᵀ = D := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.eq
  have hY : Y.PosSemidef := by
    simpa only [Y, Matrix.conjTranspose_eq_transpose_of_trivial, hK] using hH.conjTranspose_mul_mul_same K
  have hblock : (Matrix.fromBlocks Y (K * H) (K * H)ᵀ H).PosSemidef := by
    have h := hH.conjTranspose_mul_mul_same (Matrix.fromCols K (1 : AMat d))
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_fromCols,
      Matrix.transpose_one, Matrix.fromRows_mul, Matrix.mul_fromCols, Matrix.fromCols_fromRows_eq_fromBlocks,
      Matrix.transpose_mul, Matrix.one_mul, Matrix.mul_one, htH, hK, Y] using h
  have hcross := (gelbrich_polar_cross_max hY hH).2 _ hblock
  have htrace : (Q * Y).trace = γ * (K * H).trace := by
    dsimp only [Y]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQK, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
  have hlinear : (Q * Y).trace = γ * Y.trace - frob D Y := by
    simp [Q, frob, htD, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
  have hlow : γ * (K * H).trace ≤ a3J D H γ Y := by
    simp only [a3J, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hcross hγ]
  have hup : a3J D H γ Y ≤ γ * (K * H).trace :=
    gelbrich_penalized_upper hD hY hH hQ.posSemidef hK hKQ hQK
  have hval : a3V D H γ = ((γ * (K * H).trace : ℝ) : EReal) :=
    gelbrich_penalized_exact hD hH hγ hQ.posSemidef hK hKQ hQK
  have hYform : Y = γ ^ 2 • (Q⁻¹ * H * Q⁻¹) := by
    simp only [Y, K, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  change (γ ^ 2 • (Q⁻¹ * H * Q⁻¹)).PosSemidef ∧
    (a3J D H γ (γ ^ 2 • (Q⁻¹ * H * Q⁻¹)) : EReal) = a3V D H γ ∧
    ∀ S : AMat d, S.PosSemidef → (a3J D H γ S : EReal) = a3V D H γ →
      S = γ ^ 2 • (Q⁻¹ * H * Q⁻¹)
  rw [← hYform]
  refine ⟨hY, ?_, ?_⟩
  · rw [hval]
    exact congrArg (fun x : ℝ => (x : EReal)) (le_antisymm hup hlow)
  · intro S hS hopt
    rw [hval] at hopt
    exact a3_eq_case hD hS hH hQ.posSemidef hQi hK hKQ hQK (EReal.coe_eq_coe_iff.mp hopt)

-- Final exact four-clause theorem after introducing the let binders:
--   refine ⟨fun h => gelbrich_penalized_strict hD hH hγ h,
--     a3_boundary hD hH hγ, a3_below_threshold hD hH hγ, ?_⟩
--   intro h
--   obtain ⟨hS, hv, hu⟩ := a3_strict_attainment hD hH hγ h
--   exact ⟨hS, hv, fun _ => hu⟩
end CandidateA3Attainment


theorem solution {d : ℕ} (D Sh : Matrix (Fin d) (Fin d) ℝ) (hD : D.IsHermitian)
    (hSh : Sh.PosSemidef) (γ : ℝ) (hγ : 0 ≤ γ) :
    let J : Matrix (Fin d) (Fin d) ℝ → ℝ := fun S =>
      frob D S - γ * (S - (2 : ℝ) • psdSqrt (psdSqrt Sh * S * psdSqrt Sh)).trace
    let Jstar : EReal := ⨆ (S : Matrix (Fin d) (Fin d) ℝ) (_ : S.PosSemidef), (J S : EReal)
    let val : ℝ → ℝ := fun g => g ^ 2 * frob (g • (1 : Matrix (Fin d) (Fin d) ℝ) - D)⁻¹ Sh
    let Sstar : Matrix (Fin d) (Fin d) ℝ :=
      γ ^ 2 • ((γ • (1 : Matrix (Fin d) (Fin d) ℝ) - D)⁻¹ * Sh *
        (γ • (1 : Matrix (Fin d) (Fin d) ℝ) - D)⁻¹)
    (lamMax D < γ → Jstar = (val γ : EReal)) ∧
    (γ = lamMax D → Jstar = Filter.liminf (fun g : ℝ => (val g : EReal)) (𝓝[>] γ)) ∧
    (γ < lamMax D → Jstar = ⊤) ∧
    (lamMax D < γ →
      Sstar.PosSemidef ∧ (J Sstar : EReal) = Jstar ∧
      (Sh.PosDef → ∀ S : Matrix (Fin d) (Fin d) ℝ, S.PosSemidef → (J S : EReal) = Jstar →
        S = Sstar)) := by

  dsimp only
  refine ⟨fun h => gelbrich_penalized_strict hD hSh hγ h,
    a3_boundary hD hSh hγ, a3_below_threshold hD hSh hγ, ?_⟩
  intro h
  obtain ⟨hS, hv, hu⟩ := a3_strict_attainment hD hSh hγ h
  exact ⟨hS, hv, fun _ => hu⟩
