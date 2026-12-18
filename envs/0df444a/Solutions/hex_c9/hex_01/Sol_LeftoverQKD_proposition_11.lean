-- Prove2me | solution 1 for LeftoverQKD.proposition_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:57:54.301004+00:00
-- url     : https://prove2.me/submissions/1c977271-7544-47bb-8884-c489793e6494

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Definitions.hex_bc.hex_0e.Def_LeftoverQKD_Protocol
import Definitions.hex_25.hex_19.Def_LeftoverQKD_Sampling
import Theorems.hex_0e.hex_1e.Thm_LeftoverQKD_proposition_10

open Matrix
open scoped MatrixOrder ComplexOrder ENNReal Kronecker

set_option autoImplicit false

open LeftoverQKD

namespace P11

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Conjugating diagonals by a unitary multiplies them. -/
lemma conj_diag_mul (U : Matrix d d ℂ) (hU : star U * U = 1) (f g : d → ℂ) :
    (U * diagonal f * star U) * (U * diagonal g * star U) = U * diagonal (f * g) * star U := by
  have : U * diagonal f * star U * (U * diagonal g * star U)
      = U * diagonal f * (star U * U) * diagonal g * star U := by
    simp only [Matrix.mul_assoc]
  rw [this, hU, Matrix.mul_one, Matrix.mul_assoc U (diagonal f), diagonal_mul_diagonal]
  rfl

lemma conj_diag_herm (U : Matrix d d ℂ) (f : d → ℂ) (hf : ∀ i, star (f i) = f i) :
    (U * diagonal f * star U).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose]
  have : star f = f := funext hf
  rw [this, ← Matrix.star_eq_conjTranspose, star_star, Matrix.star_eq_conjTranspose,
    Matrix.mul_assoc]

/-- Moore–Penrose pseudo-inverse of a Hermitian matrix, with the support projection. -/
lemma pinv_exists {S : Matrix d d ℂ} (hS : S.IsHermitian) :
    ∃ Sp Pr : Matrix d d ℂ, Sp.IsHermitian ∧ Pr.IsHermitian ∧ Pr * Pr = Pr ∧ S * Sp = Pr ∧
      Sp * S = Pr ∧ Pr * S = S ∧ S * Pr = S ∧ Sp * Pr = Sp ∧ Pr * Sp = Sp := by
  set U : Matrix d d ℂ := (hS.eigenvectorUnitary : Matrix d d ℂ) with hUdef
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  set ev := hS.eigenvalues
  have hSd : S = U * diagonal (fun i => (ev i : ℂ)) * star U := by
    have := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  set dp : d → ℂ := fun i => if ev i = 0 then 0 else ((ev i : ℂ))⁻¹ with hdp
  set pr : d → ℂ := fun i => if ev i = 0 then 0 else 1 with hpr
  have e1 : (fun i => (ev i : ℂ)) * dp = pr := by
    funext i; simp only [Pi.mul_apply, hdp, hpr]
    split_ifs with h
    · simp
    · exact mul_inv_cancel₀ (by exact_mod_cast h)
  have e2 : dp * (fun i => (ev i : ℂ)) = pr := by rw [mul_comm]; exact e1
  have e3 : pr * pr = pr := by
    funext i; simp only [Pi.mul_apply, hpr]; split_ifs <;> simp
  have e4 : pr * (fun i => (ev i : ℂ)) = (fun i => (ev i : ℂ)) := by
    funext i; simp only [Pi.mul_apply, hpr]; split_ifs with h <;> simp [h]
  have e5 : (fun i => (ev i : ℂ)) * pr = (fun i => (ev i : ℂ)) := by rw [mul_comm]; exact e4
  have e6 : dp * pr = dp := by
    funext i; simp only [Pi.mul_apply, hpr, hdp]; split_ifs with h <;> simp
  have e7 : pr * dp = dp := by rw [mul_comm]; exact e6
  refine ⟨U * diagonal dp * star U, U * diagonal pr * star U, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply conj_diag_herm
    intro i; simp only [hdp]; split_ifs <;> simp [Complex.conj_ofReal]
  · apply conj_diag_herm
    intro i; simp only [hpr]; split_ifs <;> simp
  · rw [conj_diag_mul U hU1, e3]
  · rw [hSd, conj_diag_mul U hU1, e1]
  · rw [hSd, conj_diag_mul U hU1, e2]
  · rw [hSd, conj_diag_mul U hU1, e4]
  · rw [hSd, conj_diag_mul U hU1, e5]
  · rw [conj_diag_mul U hU1, e6]
  · rw [conj_diag_mul U hU1, e7]

/-- A Hermitian idempotent is below the identity. -/
lemma herm_idem_le_one {Q : Matrix d d ℂ} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) : Q ≤ 1 := by
  rw [Matrix.le_iff]
  have h : (1 - Q) = (1 - Q)ᴴ * (1 - Q) := by
    rw [conjTranspose_sub, conjTranspose_one, hQ.eq, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hQQ]
    abel
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- If `0 ≤ M ≤ N` and `P N P = 0` for a Hermitian `P`, then `M P = 0`. -/
lemma kill {M N P : Matrix d d ℂ} (hM : M.PosSemidef) (hMN : M ≤ N) (hP : P.IsHermitian)
    (hNP : P * N * P = 0) : M * P = 0 := by
  have h1 : (P * M * P).PosSemidef := by
    have := hM.conjTranspose_mul_mul_same P
    rwa [hP.eq] at this
  have h2 : (P * (N - M) * P).PosSemidef := by
    have := (Matrix.le_iff.mp hMN).conjTranspose_mul_mul_same P
    rwa [hP.eq] at this
  have h3 : P * M * P = 0 := by
    have e : P * (N - M) * P = P * N * P - P * M * P := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [e, hNP, zero_sub] at h2
    apply le_antisymm
    · rw [Matrix.le_iff]; simpa using h2
    · exact h1.nonneg
  set R := CFC.sqrt M with hR
  have hRp : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have h4 : (R * P)ᴴ * (R * P) = 0 := by
    rw [conjTranspose_mul, hP.eq, hRp.1.eq, Matrix.mul_assoc, ← Matrix.mul_assoc R R P, hRR,
      ← Matrix.mul_assoc]
    exact h3
  have h5 : R * P = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp h4
  rw [← hRR, Matrix.mul_assoc, h5, Matrix.mul_zero]

/-- `(1 - Π) X = 0` when `X Xᴴ = S S` and `S (1 - Π) = 0` (`Π` Hermitian). -/
lemma range_sub {X S Pr : Matrix d d ℂ} (hS : S.IsHermitian) (hPr : Pr.IsHermitian)
    (hX : X * Xᴴ = S * S) (hSP : S * Pr = S) : Pr * X = X := by
  have h1 : ((1 - Pr) * X) * ((1 - Pr) * X)ᴴ = 0 := by
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hPr.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc X, hX]
    have : S * (1 - Pr) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hSP, sub_self]
    rw [Matrix.mul_assoc, this, Matrix.mul_zero, Matrix.mul_zero]
  have h2 := Matrix.self_mul_conjTranspose_eq_zero.mp h1
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h2
  exact h2.symm

/-- `‖Tr(Xᴴ Y)‖ ≤ ‖√(X Xᴴ) √(Y Yᴴ)‖₁`. -/
lemma trace_le_fid (X Y : Matrix d d ℂ) :
    ‖(Xᴴ * Y).trace‖ ≤ WildeQIT.traceNorm (CFC.sqrt (X * Xᴴ) * CFC.sqrt (Y * Yᴴ)) := by
  set P := X * Xᴴ with hPdef
  set R := Y * Yᴴ with hRdef
  have hP : P.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose X
  have hR : R.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Y
  set SP := CFC.sqrt P
  set SR := CFC.sqrt R
  have hSP : SP.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hSR : SR.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)
  have hSPP : SP * SP = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have hSRR : SR * SR = R := CFC.sqrt_mul_sqrt_self R hR.nonneg
  obtain ⟨Pp, PiP, hPpH, hPiPH, hPiP2, hSPPp, hPpSP, hPiPSP, hSPPiP, hPpPiP, hPiPPp⟩ :=
    pinv_exists hSP.1
  obtain ⟨Rp, PiR, hRpH, hPiRH, hPiR2, hSRRp, hRpSR, hPiRSR, hSRPiR, hRpPiR, hPiRRp⟩ :=
    pinv_exists hSR.1
  have hXr : PiP * X = X := range_sub hSP.1 hPiPH (by rw [hSPP]) hSPPiP
  have hYr : PiR * Y = Y := range_sub hSR.1 hPiRH (by rw [hSRR]) hSRPiR
  set Cm := Rp * Y * Xᴴ * Pp with hCm
  -- trace identity
  have hXP : Xᴴ * PiP = Xᴴ := by
    have := congrArg conjTranspose hXr
    rwa [conjTranspose_mul, hPiPH.eq] at this
  have htr : (SP * SR * Cm).trace = (Xᴴ * Y).trace := by
    calc (SP * SR * Cm).trace = (SP * (SR * Rp) * Y * (Xᴴ * Pp)).trace := by
          simp only [hCm, Matrix.mul_assoc]
      _ = (SP * (PiR * Y) * (Xᴴ * Pp)).trace := by
          rw [hSRRp]; simp only [Matrix.mul_assoc]
      _ = (SP * Y * (Xᴴ * Pp)).trace := by rw [hYr]
      _ = ((Pp * SP) * (Y * Xᴴ)).trace := by
          rw [show SP * Y * (Xᴴ * Pp) = (SP * Y * Xᴴ) * Pp by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = (Y * (Xᴴ * PiP)).trace := by
          rw [hPpSP, Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (Xᴴ * Y).trace := by rw [hXP, Matrix.trace_mul_comm]
  -- contraction
  set G := Yᴴ * Rp * Rp * Y with hG
  have hGH : G.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hG]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, hRpH.eq, Matrix.mul_assoc]
  have hGG : G * G = G := by
    have : G * G = Yᴴ * Rp * Rp * (Y * Yᴴ) * Rp * Rp * Y := by
      simp only [hG, Matrix.mul_assoc]
    rw [this, show Y * Yᴴ = R from rfl, ← hSRR]
    have : Yᴴ * Rp * Rp * (SR * SR) * Rp * Rp * Y = Yᴴ * Rp * (Rp * SR) * (SR * Rp) * Rp * Y := by
      simp only [Matrix.mul_assoc]
    rw [this, hRpSR, hSRRp, Matrix.mul_assoc (Yᴴ * Rp) PiR PiR, hPiR2]
    rw [show Yᴴ * Rp * PiR * Rp * Y = Yᴴ * (Rp * PiR) * Rp * Y by simp only [Matrix.mul_assoc],
      hRpPiR]
  have hGle : G ≤ 1 := herm_idem_le_one hGH hGG
  have hCC : Cmᴴ * Cm ≤ 1 := by
    have e : Cmᴴ * Cm = (Xᴴ * Pp)ᴴ * G * (Xᴴ * Pp) := by
      simp only [hCm, hG, conjTranspose_mul, conjTranspose_conjTranspose, hRpH.eq, hPpH.eq,
        Matrix.mul_assoc]
    have h1 : (Xᴴ * Pp)ᴴ * G * (Xᴴ * Pp) ≤ (Xᴴ * Pp)ᴴ * 1 * (Xᴴ * Pp) := by
      rw [Matrix.le_iff]
      have := (Matrix.le_iff.mp hGle).conjTranspose_mul_mul_same (Xᴴ * Pp)
      rwa [Matrix.mul_sub, Matrix.sub_mul] at this
    have h2 : (Xᴴ * Pp)ᴴ * 1 * (Xᴴ * Pp) = PiP := by
      rw [Matrix.mul_one, conjTranspose_mul, conjTranspose_conjTranspose, hPpH.eq]
      rw [show Pp * X * (Xᴴ * Pp) = Pp * (X * Xᴴ) * Pp by simp only [Matrix.mul_assoc]]
      rw [show X * Xᴴ = P from rfl, ← hSPP,
        show Pp * (SP * SP) * Pp = (Pp * SP) * (SP * Pp) by simp only [Matrix.mul_assoc],
        hPpSP, hSPPp, hPiP2]
    rw [e]
    exact h1.trans (h2 ▸ herm_idem_le_one hPiPH hPiP2)
  have := (BenyOreshkov.AQEC.traceNorm_dual (SP * SR)).2 Cm hCC
  rw [htr] at this
  exact this

end P11

namespace P11

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Cauchy–Schwarz for the trace pairing. -/
lemma cs_trace (X Y : Matrix d d ℂ) :
    ‖(Xᴴ * Y).trace‖ ^ 2 ≤ (X * Xᴴ).trace.re * (Y * Yᴴ).trace.re := by
  have hx : (X * Xᴴ).trace.re = ∑ p : d × d, ‖X p.1 p.2‖ ^ 2 := by
    simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  have hy : (Y * Yᴴ).trace.re = ∑ p : d × d, ‖Y p.1 p.2‖ ^ 2 := by
    simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  have h1 : ‖(Xᴴ * Y).trace‖ ≤ ∑ p : d × d, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ := by
    have e : (Xᴴ * Y).trace = ∑ p : d × d, star (X p.1 p.2) * Y p.1 p.2 := by
      simp only [trace, diag, mul_apply, conjTranspose_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [e]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [norm_mul, norm_star]
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (d × d))
    (fun p => ‖X p.1 p.2‖) (fun p => ‖Y p.1 p.2‖)
  rw [hx, hy]
  have h3 : ‖(Xᴴ * Y).trace‖ ≤ Real.sqrt (∑ p : d × d, ‖X p.1 p.2‖ ^ 2) *
      Real.sqrt (∑ p : d × d, ‖Y p.1 p.2‖ ^ 2) := h1.trans h2
  have hA : 0 ≤ ∑ p : d × d, ‖X p.1 p.2‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB : 0 ≤ ∑ p : d × d, ‖Y p.1 p.2‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc ‖(Xᴴ * Y).trace‖ ^ 2 ≤ (Real.sqrt (∑ p : d × d, ‖X p.1 p.2‖ ^ 2) *
      Real.sqrt (∑ p : d × d, ‖Y p.1 p.2‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h3 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]

lemma unitary_le {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) : Uᴴ * U ≤ 1 := by
  have : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  rw [this]

lemma traceNorm_conjT_le (M : Matrix d d ℂ) :
    WildeQIT.traceNorm Mᴴ ≤ WildeQIT.traceNorm M := by
  obtain ⟨U, hU, hval⟩ := (BenyOreshkov.AQEC.traceNorm_dual Mᴴ).1.1
  have hU' : Uᴴ ∈ Matrix.unitaryGroup d ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU
  have h := (BenyOreshkov.AQEC.traceNorm_dual M).2 Uᴴ (unitary_le hU')
  rw [hval]
  have e : (Mᴴ * U).trace = star (M * Uᴴ).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.trace_mul_comm]
  rw [e, norm_star]
  exact h

lemma traceNorm_conjT (M : Matrix d d ℂ) : WildeQIT.traceNorm Mᴴ = WildeQIT.traceNorm M :=
  le_antisymm (traceNorm_conjT_le M) (by simpa using traceNorm_conjT_le Mᴴ)

/-- Polar unitary: `Tr(√ρ U √ρ') = ‖√ρ √ρ'‖₁`. -/
lemma polar (ρ ρ' : Matrix d d ℂ) : ∃ U : Matrix d d ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    (CFC.sqrt ρ * U * CFC.sqrt ρ').trace = (WildeQIT.traceNorm (CFC.sqrt ρ * CFC.sqrt ρ') : ℂ) := by
  set S := CFC.sqrt ρ
  set T := CFC.sqrt ρ'
  have hS : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).1
  have hT : T.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ')).1
  obtain ⟨U₀, hU₀, hf⟩ := (BenyOreshkov.AQEC.traceNorm_dual (S * T)).1.1
  set z := (S * T * U₀).trace with hz
  have hU1 : U₀ * U₀ᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hU₀
    simpa [Matrix.star_eq_conjTranspose] using this
  have hU2 : U₀ᴴ * U₀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU₀
    simpa [Matrix.star_eq_conjTranspose] using this
  have hconj : (S * U₀ᴴ * T).trace = star z := by
    calc (S * U₀ᴴ * T).trace = (U₀ᴴ * T * S).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = ((S * T * U₀)ᴴ).trace := by
          rw [conjTranspose_mul, conjTranspose_mul, hS.eq, hT.eq, Matrix.mul_assoc]
      _ = star z := by rw [trace_conjTranspose]
  have hzz : star z * z = ((‖z‖ : ℂ)) ^ 2 := by rw [Complex.star_def, Complex.conj_mul']
  by_cases hz0 : z = 0
  · refine ⟨U₀ᴴ, ?_, ?_, ?_⟩
    · rw [conjTranspose_conjTranspose]; exact hU1
    · rw [conjTranspose_conjTranspose]; exact hU2
    · rw [hconj, hf, hz0, star_zero, norm_zero]; simp
  · set c : ℂ := z / (‖z‖ : ℂ) with hc
    have hnz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz0)
    have hsc : star c = star z / (‖z‖ : ℂ) := by
      rw [hc, star_div₀]; simp
    have hcc : star c * c = 1 := by
      rw [hsc, hc, div_mul_div_comm, hzz]
      field_simp
    have hcc' : c * star c = 1 := by rw [mul_comm]; exact hcc
    refine ⟨c • U₀ᴴ, ?_, ?_, ?_⟩
    · rw [conjTranspose_smul, conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hU1, hcc, one_smul]
    · rw [conjTranspose_smul, conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hU2, hcc', one_smul]
    · rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, hconj, hf, smul_eq_mul, hc]
      rw [div_mul_eq_mul_div, mul_comm z (star z), hzz]
      field_simp

/-- The scalar Cauchy–Schwarz step. -/
lemma scalar_ineq (a a' b bc r rc : ℝ) (hbc : 0 ≤ bc) (hrc : 0 ≤ rc) (ha : a ≤ 1) (ha' : a' ≤ 1)
    (hab : b + bc = a) (hr : r + rc ≤ a') :
    Real.sqrt (bc * rc) + Real.sqrt ((1 - a) * (1 - a')) ≤ Real.sqrt ((1 - b) * (1 - r)) := by
  have h1a : 0 ≤ 1 - a := by linarith
  have h1a' : 0 ≤ 1 - a' := by linarith
  set p := Real.sqrt bc
  set q := Real.sqrt (1 - a)
  set p' := Real.sqrt rc
  set q' := Real.sqrt (1 - a')
  have hp : p ^ 2 = bc := Real.sq_sqrt hbc
  have hq : q ^ 2 = 1 - a := Real.sq_sqrt h1a
  have hp' : p' ^ 2 = rc := Real.sq_sqrt hrc
  have hq' : q' ^ 2 = 1 - a' := Real.sq_sqrt h1a'
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hp'0 : 0 ≤ p' := Real.sqrt_nonneg _
  have hq'0 : 0 ≤ q' := Real.sqrt_nonneg _
  rw [Real.sqrt_mul hbc, Real.sqrt_mul h1a]
  apply Real.le_sqrt_of_sq_le
  have e1 : 1 - b = p ^ 2 + q ^ 2 := by rw [hp, hq]; linarith
  have e2 : p' ^ 2 + q' ^ 2 ≤ 1 - r := by rw [hp', hq']; linarith
  rw [e1]
  calc (p * p' + q * q') ^ 2 ≤ (p ^ 2 + q ^ 2) * (p' ^ 2 + q' ^ 2) := by
        nlinarith [sq_nonneg (p * q' - q * p')]
    _ ≤ (p ^ 2 + q ^ 2) * (1 - r) := by
        apply mul_le_mul_of_nonneg_left e2; positivity

section Lift

variable {X E J : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype J]
  [DecidableEq J]

/-- `M ⊗ I_J`, on `X × (E × J)`. -/
def liftJ (M : Matrix (X × E) (X × E) ℂ) : Matrix (X × (E × J)) (X × (E × J)) ℂ :=
  Matrix.of fun p q => if p.2.2 = q.2.2 then M (p.1, p.2.1) (q.1, q.2.1) else 0

lemma liftJ_apply (M : Matrix (X × E) (X × E) ℂ) (p q : X × (E × J)) :
    liftJ M p q = if p.2.2 = q.2.2 then M (p.1, p.2.1) (q.1, q.2.1) else 0 := rfl

lemma liftJ_mul (M N : Matrix (X × E) (X × E) ℂ) :
    (liftJ M : Matrix (X × (E × J)) _ ℂ) * liftJ N = liftJ (M * N) := by
  ext p q
  simp only [mul_apply, liftJ_apply, Fintype.sum_prod_type]
  by_cases h : p.2.2 = q.2.2
  · rw [if_pos h]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun e _ => ?_))
    rw [Finset.sum_eq_single p.2.2]
    · simp [h]
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun e _ =>
      Finset.sum_eq_zero (fun j _ => ?_)))
    by_cases h1 : p.2.2 = j
    · have h2 : ¬ j = q.2.2 := by rw [← h1]; exact h
      simp [h2]
    · simp [h1]

lemma liftJ_conjT (M : Matrix (X × E) (X × E) ℂ) :
    (liftJ M : Matrix (X × (E × J)) _ ℂ)ᴴ = liftJ Mᴴ := by
  ext p q
  simp only [conjTranspose_apply, liftJ_apply]
  by_cases h : p.2.2 = q.2.2
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

lemma liftJ_one : (liftJ (1 : Matrix (X × E) (X × E) ℂ) : Matrix (X × (E × J)) _ ℂ) = 1 := by
  ext p q
  simp only [liftJ_apply, one_apply]
  obtain ⟨x, e, j⟩ := p
  obtain ⟨x', e', j'⟩ := q
  by_cases hj : j = j'
  · subst hj; simp
  · simp [hj]

lemma liftJ_add (M N : Matrix (X × E) (X × E) ℂ) :
    (liftJ (M + N) : Matrix (X × (E × J)) _ ℂ) = liftJ M + liftJ N := by
  ext p q; simp only [Matrix.add_apply, liftJ_apply]; split_ifs <;> simp

lemma liftJ_sub (M N : Matrix (X × E) (X × E) ℂ) :
    (liftJ (M - N) : Matrix (X × (E × J)) _ ℂ) = liftJ M - liftJ N := by
  ext p q; simp only [Matrix.sub_apply, liftJ_apply]; split_ifs <;> simp

lemma liftJ_smul (c : ℂ) (M : Matrix (X × E) (X × E) ℂ) :
    (liftJ (c • M) : Matrix (X × (E × J)) _ ℂ) = c • liftJ M := by
  ext p q; simp only [Matrix.smul_apply, liftJ_apply]; split_ifs <;> simp

lemma liftJ_herm {M : Matrix (X × E) (X × E) ℂ} (hM : M.IsHermitian) :
    (liftJ M : Matrix (X × (E × J)) _ ℂ).IsHermitian := by
  unfold Matrix.IsHermitian; rw [liftJ_conjT, hM.eq]

lemma liftJ_psd {M : Matrix (X × E) (X × E) ℂ} (hM : M.PosSemidef) :
    (liftJ M : Matrix (X × (E × J)) _ ℂ).PosSemidef := by
  set R := CFC.sqrt M
  have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have : (liftJ M : Matrix (X × (E × J)) _ ℂ) = (liftJ R)ᴴ * liftJ R := by
    rw [liftJ_conjT, hR.1.eq, liftJ_mul, hRR]
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma liftJ_mono {M N : Matrix (X × E) (X × E) ℂ} (h : M ≤ N) :
    (liftJ M : Matrix (X × (E × J)) _ ℂ) ≤ liftJ N := by
  rw [Matrix.le_iff] at h ⊢
  rw [← liftJ_sub]
  exact liftJ_psd h

end Lift

end P11

namespace P11

section Helpers

variable {d : Type} [Fintype d] [DecidableEq d]

lemma conj_psd {M : Matrix d d ℂ} (hM : M.PosSemidef) {L : Matrix d d ℂ} (hL : L.IsHermitian) :
    (L * M * L).PosSemidef := by
  have := hM.conjTranspose_mul_mul_same L
  rwa [hL.eq] at this

lemma conj_mono {M N : Matrix d d ℂ} (h : M ≤ N) (L : Matrix d d ℂ) :
    L * M * Lᴴ ≤ L * N * Lᴴ := by
  rw [Matrix.le_iff] at h ⊢
  have := h.mul_mul_conjTranspose_same L
  rwa [Matrix.mul_sub, Matrix.sub_mul] at this

lemma trace_re_nonneg {M : Matrix d d ℂ} (h : M.PosSemidef) : 0 ≤ M.trace.re :=
  (Complex.nonneg_iff.mp h.trace_nonneg).1

end Helpers

section Main

variable {X E J : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype J]
  [DecidableEq J]

lemma liftJ_zero : (liftJ (0 : Matrix (X × E) (X × E) ℂ) : Matrix (X × (E × J)) _ ℂ) = 0 := by
  ext p q; simp [liftJ_apply]

/-- The extension–restriction construction (chain rule for a classical register `J` followed by
restriction to a sub-branch `B ≤ S'`). -/
lemma main_construct (A : Matrix (X × E) (X × E) ℂ) (hA : A.PosSemidef) (hA1 : A.trace.re ≤ 1)
    (S' B : Matrix (X × (E × J)) (X × (E × J)) ℂ) (hB : B.PosSemidef) (hBS : B ≤ S')
    (hSA : S' ≤ liftJ A) (hptr : ∀ N, (S' * liftJ N).trace = (A * N).trace)
    (ρ' : Matrix (X × E) (X × E) ℂ) (hρ' : IsSubnorm ρ') :
    ∃ ρ'' : Matrix (X × (E × J)) (X × (E × J)) ℂ, IsSubnorm ρ'' ∧ ρ'' ≤ liftJ ρ' ∧
      genFidelity A ρ' ≤ genFidelity B ρ'' := by
  set S := CFC.sqrt A with hSdef
  have hSp : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  obtain ⟨Sp, Pr, hSpH, hPrH, hPr2, hSSp, hSpS, hPrS, hSPr, hSpPr, hPrSp⟩ := pinv_exists hSp.1
  set T := CFC.sqrt ρ' with hTdef
  have hTp : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ')
  have hTT : T * T = ρ' := CFC.sqrt_mul_sqrt_self ρ' hρ'.1.nonneg
  obtain ⟨U, hUU, hUU', htrU⟩ := polar ρ' A
  set f := WildeQIT.traceNorm (S * T) with hfdef
  have hf' : WildeQIT.traceNorm (T * S) = f := by
    rw [hfdef, ← traceNorm_conjT (S * T), conjTranspose_mul, hSp.1.eq, hTp.1.eq]
  have hf0 : 0 ≤ f := by
    unfold f WildeQIT.traceNorm
    exact trace_re_nonneg (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))
  set K := T * U with hKdef
  have hKK : K * Kᴴ = ρ' := by
    rw [hKdef, conjTranspose_mul, hTp.1.eq, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU',
      Matrix.one_mul, hTT]
  set G := S * K with hGdef
  have hG : G.trace = (f : ℂ) := by
    rw [hGdef, hKdef, Matrix.trace_mul_comm, htrU, hf']
  set L : Matrix (X × (E × J)) (X × (E × J)) ℂ := liftJ Sp with hLdef
  have hLH : L.IsHermitian := liftJ_herm hSpH
  set Bc := S' - B with hBcdef
  have hBc : Bc.PosSemidef := Matrix.le_iff.mp hBS
  have hBcA : Bc ≤ liftJ A := by
    have : Bc ≤ S' := by
      rw [hBcdef, Matrix.le_iff, sub_sub_cancel]; exact hB
    exact this.trans hSA
  set QB := L * B * L with hQBdef
  set Qc := L * Bc * L with hQcdef
  have hQB : QB.PosSemidef := conj_psd hB hLH
  have hQc : Qc.PosSemidef := conj_psd hBc hLH
  -- support
  have hker : (liftJ (1 - Pr) : Matrix (X × (E × J)) _ ℂ) * liftJ A * liftJ (1 - Pr) = 0 := by
    rw [liftJ_mul, liftJ_mul]
    have : (1 - Pr) * A * (1 - Pr) = 0 := by
      rw [← hSS, show (1 - Pr) * (S * S) * (1 - Pr) = (1 - Pr) * S * (S * (1 - Pr)) by
        simp only [Matrix.mul_assoc]]
      rw [Matrix.mul_sub, Matrix.mul_one, hSPr, sub_self, Matrix.mul_zero]
    rw [this, liftJ_zero]
  have hPH : (liftJ (1 - Pr) : Matrix (X × (E × J)) _ ℂ).IsHermitian := liftJ_herm (by
      unfold Matrix.IsHermitian; rw [conjTranspose_sub, conjTranspose_one, hPrH.eq])
  have hsupp : ∀ M : Matrix (X × (E × J)) (X × (E × J)) ℂ, M.PosSemidef → M ≤ liftJ A →
      liftJ Pr * M * liftJ Pr = M := by
    intro M hM hMA
    have h1 : M * liftJ (1 - Pr) = 0 := kill hM hMA hPH hker
    have h2 : M * liftJ Pr = M := by
      have : (liftJ Pr : Matrix (X × (E × J)) _ ℂ) = 1 - liftJ (1 - Pr) := by
        rw [liftJ_sub, liftJ_one]; abel
      rw [this, Matrix.mul_sub, Matrix.mul_one, h1, sub_zero]
    have h3 : liftJ Pr * M = M := by
      have := congrArg conjTranspose h2
      rwa [conjTranspose_mul, liftJ_conjT, hPrH.eq, hM.1.eq] at this
    rw [h3, h2]
  have hBeq : liftJ S * QB * liftJ S = B := by
    have : liftJ S * QB * liftJ S = liftJ (S * Sp) * B * liftJ (Sp * S) := by
      rw [← liftJ_mul, ← liftJ_mul]; simp only [hQBdef, hLdef, Matrix.mul_assoc]
    rw [this, hSSp, hSpS]; exact hsupp B hB (hBS.trans hSA)
  have hBceq : liftJ S * Qc * liftJ S = Bc := by
    have : liftJ S * Qc * liftJ S = liftJ (S * Sp) * Bc * liftJ (Sp * S) := by
      rw [← liftJ_mul, ← liftJ_mul]; simp only [hQcdef, hLdef, Matrix.mul_assoc]
    rw [this, hSSp, hSpS]; exact hsupp Bc hBc hBcA
  -- the accepted part
  set RB := CFC.sqrt QB with hRBdef
  have hRB : RB.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg QB)
  have hRBRB : RB * RB = QB := CFC.sqrt_mul_sqrt_self QB hQB.nonneg
  set Xm := liftJ S * RB with hXmdef
  set Ym := liftJ K * RB with hYmdef
  set ρ'' := liftJ K * QB * liftJ Kᴴ with hρ''def
  have hXX : Xm * Xmᴴ = B := by
    rw [hXmdef, conjTranspose_mul, hRB.1.eq, liftJ_conjT, hSp.1.eq,
      show liftJ S * RB * (RB * liftJ S) = liftJ S * (RB * RB) * liftJ S by
        simp only [Matrix.mul_assoc], hRBRB, hBeq]
  have hYY : Ym * Ymᴴ = ρ'' := by
    rw [hYmdef, conjTranspose_mul, hRB.1.eq, liftJ_conjT,
      show liftJ K * RB * (RB * liftJ Kᴴ) = liftJ K * (RB * RB) * liftJ Kᴴ by
        simp only [Matrix.mul_assoc], hRBRB]
  have hfidB := trace_le_fid Xm Ym
  rw [hXX, hYY] at hfidB
  have htrXY : (Xmᴴ * Ym).trace = (QB * liftJ G).trace := by
    rw [hXmdef, hYmdef, conjTranspose_mul, hRB.1.eq, liftJ_conjT, hSp.1.eq,
      show RB * liftJ S * (liftJ K * RB) = RB * ((liftJ S * liftJ K) * RB) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, Matrix.mul_assoc, hRBRB,
      Matrix.trace_mul_comm, liftJ_mul]
  -- the rejected part
  set RC := CFC.sqrt Qc with hRCdef
  have hRC : RC.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Qc)
  have hRCRC : RC * RC = Qc := CFC.sqrt_mul_sqrt_self Qc hQc.nonneg
  set Xc := liftJ S * RC with hXcdef
  set Yc := liftJ K * RC with hYcdef
  set ρc := liftJ K * Qc * liftJ Kᴴ with hρcdef
  have hXXc : Xc * Xcᴴ = Bc := by
    rw [hXcdef, conjTranspose_mul, hRC.1.eq, liftJ_conjT, hSp.1.eq,
      show liftJ S * RC * (RC * liftJ S) = liftJ S * (RC * RC) * liftJ S by
        simp only [Matrix.mul_assoc], hRCRC, hBceq]
  have hYYc : Yc * Ycᴴ = ρc := by
    rw [hYcdef, conjTranspose_mul, hRC.1.eq, liftJ_conjT,
      show liftJ K * RC * (RC * liftJ Kᴴ) = liftJ K * (RC * RC) * liftJ Kᴴ by
        simp only [Matrix.mul_assoc], hRCRC]
  have hcs := cs_trace Xc Yc
  rw [hXXc, hYYc] at hcs
  have htrXYc : (Xcᴴ * Yc).trace = (Qc * liftJ G).trace := by
    rw [hXcdef, hYcdef, conjTranspose_mul, hRC.1.eq, liftJ_conjT, hSp.1.eq,
      show RC * liftJ S * (liftJ K * RC) = RC * ((liftJ S * liftJ K) * RC) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, Matrix.mul_assoc, hRCRC,
      Matrix.trace_mul_comm, liftJ_mul]
  -- sum of the two parts
  have hQsum : QB + Qc = L * S' * L := by
    rw [hQBdef, hQcdef, ← Matrix.add_mul, ← Matrix.mul_add, hBcdef, add_sub_cancel]
  have hPrA : Sp * A * Sp = Pr := by
    rw [← hSS, show Sp * (S * S) * Sp = (Sp * S) * (S * Sp) by simp only [Matrix.mul_assoc],
      hSpS, hSSp, hPr2]
  have hcyc : ∀ N : Matrix (X × E) (X × E) ℂ,
      (L * S' * L * liftJ N).trace = (Pr * N).trace := by
    intro N
    have e1 : (L * S' * L * liftJ N).trace = (S' * liftJ (Sp * N * Sp)).trace := by
      rw [← liftJ_mul, ← liftJ_mul, hLdef,
        show liftJ Sp * S' * liftJ Sp * liftJ N = liftJ Sp * (S' * (liftJ Sp * liftJ N)) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e1, hptr,
      show A * (Sp * N * Sp) = (A * Sp * N) * Sp by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show Sp * (A * Sp * N) = (Sp * A * Sp) * N by simp only [Matrix.mul_assoc], hPrA]
  have hsum : (QB * liftJ G).trace + (Qc * liftJ G).trace = (f : ℂ) := by
    rw [← trace_add, ← Matrix.add_mul, hQsum, hcyc, hGdef, ← Matrix.mul_assoc, hPrS]
    exact hG
  -- traces
  have hρsum : (ρ'' + ρc).trace = (Pr * (Kᴴ * K)).trace := by
    have : ρ'' + ρc = liftJ K * (L * S' * L) * liftJ Kᴴ := by
      rw [hρ''def, hρcdef, ← Matrix.add_mul, ← Matrix.mul_add, hQsum]
    rw [this, Matrix.trace_mul_comm,
      show liftJ Kᴴ * (liftJ K * (L * S' * L)) = (liftJ Kᴴ * liftJ K) * (L * S' * L) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, liftJ_mul, hcyc]
  have hBsum : B.trace + Bc.trace = A.trace := by
    rw [← trace_add, hBcdef, add_sub_cancel]
    have := hptr 1
    rwa [liftJ_one, Matrix.mul_one, Matrix.mul_one] at this
  have hρ''psd : ρ''.PosSemidef := by
    have := hQB.mul_mul_conjTranspose_same (liftJ K : Matrix (X × (E × J)) _ ℂ)
    rwa [liftJ_conjT] at this
  have hρcpsd : ρc.PosSemidef := by
    have := hQc.mul_mul_conjTranspose_same (liftJ K : Matrix (X × (E × J)) _ ℂ)
    rwa [liftJ_conjT] at this
  have hPrle : Pr ≤ 1 := herm_idem_le_one hPrH hPr2
  have htrKK : (Pr * (Kᴴ * K)).trace.re ≤ ρ'.trace.re := by
    have h1 : (K * (1 - Pr) * Kᴴ).PosSemidef :=
      (Matrix.le_iff.mp hPrle).mul_mul_conjTranspose_same K
    have h2 := trace_re_nonneg h1
    have e2 : (K * Pr * Kᴴ).trace = (Pr * (Kᴴ * K)).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    have e : (K * (1 - Pr) * Kᴴ).trace = ρ'.trace - (Pr * (Kᴴ * K)).trace := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, trace_sub, hKK, e2]
    rw [e, Complex.sub_re] at h2
    linarith
  refine ⟨ρ'', ⟨hρ''psd, ?_⟩, ?_, ?_⟩
  · have h1 := trace_re_nonneg hρcpsd
    have h2 : (ρ'' + ρc).trace.re = ρ''.trace.re + ρc.trace.re := by rw [trace_add, Complex.add_re]
    rw [hρsum] at h2
    linarith [hρ'.2]
  · -- `ρ'' ≤ liftJ ρ'`
    have h1 : ρ'' ≤ ρ'' + ρc := by
      rw [Matrix.le_iff, add_sub_cancel_left]; exact hρcpsd
    have h2 : ρ'' + ρc = liftJ K * (L * S' * L) * (liftJ K)ᴴ := by
      rw [hρ''def, hρcdef, ← Matrix.add_mul, ← Matrix.mul_add, hQsum, liftJ_conjT]
    have h3 : L * S' * L ≤ L * liftJ A * L := by
      have := conj_mono hSA L
      rwa [hLH.eq] at this
    have h4 : L * liftJ A * L = liftJ Pr := by
      rw [hLdef, liftJ_mul, liftJ_mul, hPrA]
    have h5 : (liftJ (K * Pr * Kᴴ) : Matrix (X × (E × J)) _ ℂ) ≤ liftJ ρ' := by
      apply liftJ_mono
      have := conj_mono hPrle K
      rwa [Matrix.mul_one, hKK] at this
    calc ρ'' ≤ ρ'' + ρc := h1
      _ = liftJ K * (L * S' * L) * (liftJ K)ᴴ := h2
      _ ≤ liftJ K * (L * liftJ A * L) * (liftJ K)ᴴ := conj_mono h3 _
      _ = liftJ (K * Pr * Kᴴ) := by rw [h4, liftJ_conjT, liftJ_mul, liftJ_mul]
      _ ≤ liftJ ρ' := h5
  · -- fidelity
    set a := A.trace.re
    set a' := ρ'.trace.re
    set b := B.trace.re
    set bc := Bc.trace.re
    set r := ρ''.trace.re
    set rc := ρc.trace.re
    have hbc0 : 0 ≤ bc := trace_re_nonneg hBc
    have hrc0 : 0 ≤ rc := trace_re_nonneg hρcpsd
    have hab : b + bc = a := by
      have := congrArg Complex.re hBsum; rwa [Complex.add_re] at this
    have hr : r + rc ≤ a' := by
      have h2 : (ρ'' + ρc).trace.re = r + rc := by rw [trace_add, Complex.add_re]
      rw [hρsum] at h2
      linarith
    have hsc := scalar_ineq a a' b bc r rc hbc0 hrc0 hA1 hρ'.2 hab hr
    have hz2 : ‖(Qc * liftJ G).trace‖ ≤ Real.sqrt (bc * rc) := by
      rw [← htrXYc]
      apply Real.le_sqrt_of_sq_le
      exact hcs
    have hz1 : f - ‖(Qc * liftJ G).trace‖ ≤ ‖(QB * liftJ G).trace‖ := by
      have h := norm_sub_norm_le ((QB * liftJ G).trace + (Qc * liftJ G).trace)
        (Qc * liftJ G).trace
      rw [add_sub_cancel_right, hsum, Complex.norm_real, Real.norm_of_nonneg hf0] at h
      linarith
    rw [htrXY] at hfidB
    unfold genFidelity
    linarith [hfidB, hsc, hz1, hz2]

end Main

end P11

namespace P11

section App

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]

lemma cqOp_apply (A : X → Matrix E E ℂ) (p q : X × E) :
    cqOp A p q = if p.1 = q.1 then A p.1 p.2 q.2 else 0 := rfl

lemma cqOp_conjT (A : X → Matrix E E ℂ) : (cqOp A)ᴴ = cqOp (fun x => (A x)ᴴ) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [conjTranspose_apply, cqOp_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

lemma cqOp_psd {A : X → Matrix E E ℂ} (hA : ∀ x, (A x).PosSemidef) : (cqOp A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun v => ?_)
  · rw [Matrix.IsHermitian, cqOp_conjT]
    congr 1; funext x; exact (hA x).1.eq
  · have : star v ⬝ᵥ (cqOp A *ᵥ v) =
        ∑ x, star (fun e => v (x, e)) ⬝ᵥ (A x *ᵥ fun e => v (x, e)) := by
      simp only [dotProduct, mulVec, cqOp_apply, Fintype.sum_prod_type, Pi.star_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun i _ => ?_))
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'; simp [Ne.symm hx']
      · simp
    rw [this]
    exact Finset.sum_nonneg (fun x _ => (hA x).dotProduct_mulVec_nonneg _)

lemma cqOp_sub (A B : X → Matrix E E ℂ) : cqOp A - cqOp B = cqOp (fun x => A x - B x) := by
  ext p q; simp only [Matrix.sub_apply, cqOp_apply]; split_ifs <;> simp

end App

section EC

variable {X E C T : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C] [Fintype T] [DecidableEq T]

lemma ecBlocks_eq (σ' : X → C → T → Matrix E E ℂ) (x : X) :
    ecBlocks σ' x = (cqOp (fun j : C × T => σ' x j.1 j.2)).submatrix
      (fun p : E × C × T => (p.2, p.1)) (fun p => (p.2, p.1)) := by
  ext p q
  simp only [ecBlocks, Matrix.of_apply, submatrix_apply, cqOp_apply, Prod.ext_iff]

lemma ecBlocks_psd {σ' : X → C → T → Matrix E E ℂ} (h : ∀ x c τ, (σ' x c τ).PosSemidef)
    (x : X) : (ecBlocks σ' x).PosSemidef := by
  rw [ecBlocks_eq]
  exact (cqOp_psd (fun j : C × T => h x j.1 j.2)).submatrix _

lemma ecBlocks_sub (f g : X → C → T → Matrix E E ℂ) (x : X) :
    ecBlocks f x - ecBlocks g x = ecBlocks (fun x c τ => f x c τ - g x c τ) x := by
  ext p q; simp only [ecBlocks, Matrix.sub_apply, Matrix.of_apply]; split_ifs <;> simp

lemma liftJ_cqOp (σ : X → Matrix E E ℂ) :
    (liftJ (cqOp σ) : Matrix (X × (E × (C × T))) _ ℂ) = cqOp (ecBlocks (fun x _ _ => σ x)) := by
  ext p q
  simp only [liftJ_apply, cqOp_apply, ecBlocks, Matrix.of_apply]
  by_cases h1 : p.1 = q.1
  · by_cases h2 : p.2.2 = q.2.2
    · have h3 : p.2.2.1 = q.2.2.1 ∧ p.2.2.2 = q.2.2.2 := Prod.ext_iff.mp h2
      rw [if_pos h2, if_pos h1, if_pos h1, if_pos h3]
    · have h3 : ¬ (p.2.2.1 = q.2.2.1 ∧ p.2.2.2 = q.2.2.2) := fun h => h2 (Prod.ext h.1 h.2)
      rw [if_neg h2, if_pos h1, if_neg h3]
  · rw [if_neg h1]; split_ifs <;> rfl

lemma ec_le_lift (σ : X → Matrix E E ℂ) (σ' : X → C → T → Matrix E E ℂ)
    (hσ' : ∀ x c τ, (σ' x c τ).PosSemidef) (hsum : ∀ x, ∑ c, ∑ τ, σ' x c τ = σ x) :
    cqOp (ecBlocks σ') ≤ (liftJ (cqOp σ) : Matrix (X × (E × (C × T))) _ ℂ) := by
  rw [liftJ_cqOp, Matrix.le_iff, cqOp_sub]
  apply cqOp_psd
  intro x
  rw [ecBlocks_sub]
  apply ecBlocks_psd
  intro x' c τ
  have e : σ x' = ∑ j : C × T, σ' x' j.1 j.2 := by rw [← hsum x', Fintype.sum_prod_type]
  rw [e, ← Finset.add_sum_erase _ _ (Finset.mem_univ (c, τ)), add_sub_cancel_left]
  exact Matrix.posSemidef_sum _ (fun j _ => hσ' x' j.1 j.2)

lemma ptrace_eq (σ : X → Matrix E E ℂ) (σ' : X → C → T → Matrix E E ℂ)
    (hsum : ∀ x, ∑ c, ∑ τ, σ' x c τ = σ x) (N : Matrix (X × E) (X × E) ℂ) :
    (cqOp (ecBlocks σ') * (liftJ N : Matrix (X × (E × (C × T))) _ ℂ)).trace =
      (cqOp σ * N).trace := by
  have lhs : (cqOp (ecBlocks σ') * (liftJ N : Matrix (X × (E × (C × T))) _ ℂ)).trace =
      ∑ x, ∑ e, ∑ c, ∑ τ, ∑ e', σ' x c τ e e' * N (x, e') (x, e) := by
    simp only [trace, diag, mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun e _ =>
      Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun τ _ => ?_))))
    rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl (fun e' _ => ?_)
      rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single τ]
        · simp [cqOp_apply, ecBlocks, liftJ_apply]
        · intro τ' _ hτ; simp [cqOp_apply, ecBlocks, liftJ_apply, Ne.symm hτ]
        · simp
      · intro c' _ hc
        apply Finset.sum_eq_zero; intro τ' _
        simp [cqOp_apply, ecBlocks, liftJ_apply, Ne.symm hc]
      · simp
    · intro x' _ hx
      apply Finset.sum_eq_zero; intro e' _
      apply Finset.sum_eq_zero; intro c' _
      apply Finset.sum_eq_zero; intro τ' _
      simp [cqOp_apply, Ne.symm hx]
    · simp
  have rhs : (cqOp σ * N).trace = ∑ x, ∑ e, ∑ e', σ x e e' * N (x, e') (x, e) := by
    simp only [trace, diag, mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun e _ => ?_))
    rw [Finset.sum_eq_single x]
    · simp [cqOp_apply]
    · intro x' _ hx
      apply Finset.sum_eq_zero; intro e' _
      simp [cqOp_apply, Ne.symm hx]
    · simp
  rw [lhs, rhs]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun e _ => ?_))
  rw [← hsum x]
  simp only [Matrix.sum_apply, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_comm]

end EC

lemma pmf_le_one {α : Type} (p : PMF α) (s : Set α) : p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  calc ∑' x, s.indicator p x ≤ ∑' x, p x :=
        ENNReal.tsum_le_tsum (fun x => Set.indicator_le_self s (⇑p) x)
    _ = 1 := p.tsum_coe

lemma ereal_aux2 (a b : EReal) (n c : ℝ) (h1 : (n : EReal) ≤ a + b) (h2 : b ≤ (c : EReal)) :
    ((n - c : ℝ) : EReal) ≤ a := by
  have h3 : (n : EReal) ≤ a + c := h1.trans (add_le_add le_rfl h2)
  induction a using EReal.rec with
  | bot => simp at h3
  | top => exact le_top
  | coe a0 =>
    have : (n : EReal) ≤ ((a0 + c : ℝ) : EReal) := by rw [EReal.coe_add]; exact h3
    rw [EReal.coe_le_coe_iff] at this ⊢
    linarith

lemma ereal_aux3 (x L : ℝ) (s : EReal) (h : (x : EReal) ≤ s + L) : ((x - L : ℝ) : EReal) ≤ s := by
  induction s using EReal.rec with
  | bot => simp at h
  | top => exact le_top
  | coe s0 =>
    have : (x : EReal) ≤ ((s0 + L : ℝ) : EReal) := by rw [EReal.coe_add]; exact h
    rw [EReal.coe_le_coe_iff] at this ⊢
    linarith

lemma purifiedDist_le {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (ρ ρ' : Matrix d d ℂ) (τ τ' : Matrix d' d' ℂ)
    (h0 : 0 ≤ genFidelity ρ ρ') (h : genFidelity ρ ρ' ≤ genFidelity τ τ') :
    purifiedDist τ τ' ≤ purifiedDist ρ ρ' := by
  unfold purifiedDist
  apply Real.sqrt_le_sqrt
  nlinarith

lemma genFidelity_nonneg {d : Type} [Fintype d] [DecidableEq d] (ρ ρ' : Matrix d d ℂ) :
    0 ≤ genFidelity ρ ρ' := by
  unfold genFidelity WildeQIT.traceNorm
  have := trace_re_nonneg (Matrix.nonneg_iff_posSemidef.mp
    (CFC.sqrt_nonneg ((CFC.sqrt ρ * CFC.sqrt ρ')ᴴ * (CFC.sqrt ρ * CFC.sqrt ρ'))))
  positivity

end P11

namespace P11

variable {X E J : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype J]
  [DecidableEq J]

lemma liftJ_kron (ω : Matrix E E ℂ) :
    (liftJ ((1 : Matrix X X ℂ) ⊗ₖ ω) : Matrix (X × (E × J)) _ ℂ) =
      (1 : Matrix X X ℂ) ⊗ₖ (ω ⊗ₖ (1 : Matrix J J ℂ)) := by
  ext p q
  simp only [liftJ_apply, kroneckerMap_apply, one_apply]
  split_ifs <;> simp

end P11

open P11 in
theorem solution (k n t : ℕ) (Qtol leak : ℝ) {E C : Type} [Fintype E] [DecidableEq E]
    [Fintype C] [DecidableEq C]
    (P : PMF ((Fin (k + n) → Bool) × (Fin (k + n) → Bool)))
    (σ : (Fin n → Bool) → Matrix E E ℂ) (hσ : ∀ x, (σ x).PosSemidef)
    (hσtr : (cqOp σ).trace.re = (peProb Qtol P).toReal) (hEUR : EURHolds Qtol P σ)
    (hC : (Fintype.card C : ℝ) ≤ (2 : ℝ) ^ leak)
    (σ' : (Fin n → Bool) → C → Fin (2 ^ t) → Matrix E E ℂ)
    (σpass : (Fin n → Bool) → Matrix (E × C × Fin (2 ^ t)) (E × C × Fin (2 ^ t)) ℂ)
    (hEC : IsECVerification σ σ' σpass) (ν : ℝ) (hν0 : 0 < ν) (hν1 : ν < 1 / 2 - Qtol)
    (hpass : (epsPe k n Qtol ν).toReal < (cqOp σpass).trace.re) :
    ((hStar n Qtol leak ν t : ℝ) : EReal) ≤
      smoothHmin (Real.sqrt (epsPe k n Qtol ν).toReal) (cqOp σpass) := by
  obtain ⟨hσ'psd, hσsum, hpassPsd, hle⟩ := hEC
  set ε := Real.sqrt (epsPe k n Qtol ν).toReal with hεdef
  set A := cqOp σ with hAdef
  set S' := cqOp (ecBlocks σ') with hS'def
  set B := cqOp σpass with hBdef
  have hApsd : A.PosSemidef := P11.cqOp_psd hσ
  have hBpsd : B.PosSemidef := P11.cqOp_psd hpassPsd
  have hSA : S' ≤ (P11.liftJ A : Matrix ((Fin n → Bool) × (E × (C × Fin (2 ^ t)))) _ ℂ) :=
    P11.ec_le_lift σ σ' hσ'psd hσsum
  have hptr := P11.ptrace_eq σ σ' hσsum
  have hpe1 : peProb Qtol P ≤ 1 := P11.pmf_le_one _ _
  have hA1 : A.trace.re ≤ 1 := by
    rw [hσtr]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hpe1)
  have hS'A : S'.trace = A.trace := by
    have := hptr 1
    rwa [P11.liftJ_one, Matrix.mul_one, Matrix.mul_one] at this
  have htrBA : B.trace.re ≤ A.trace.re := by
    have h1 : (S' - B).PosSemidef := Matrix.le_iff.mp hle
    have h2 := P11.trace_re_nonneg h1
    rw [trace_sub, Complex.sub_re, hS'A] at h2
    linarith
  -- Step 1: the smooth min-entropy of `σ` (uncertainty relation + Proposition 10)
  have hepsfin : epsPe k n Qtol ν ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    exact iSup_le (fun z => P11.pmf_le_one _ _)
  have hpefin : peProb Qtol P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hpe1
  have hlt : (epsPe k n Qtol ν).toReal < (peProb Qtol P).toReal := by
    rw [← hσtr]; linarith
  have hlt' : epsPe k n Qtol ν < peProb Qtol P :=
    (ENNReal.toReal_lt_toReal hepsfin hpefin).mp hlt
  have h10 := LeftoverQKD.proposition_10 k n Qtol P ν hν0 hν1 hlt'
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have hεlt : ε < Real.sqrt (peProb Qtol P).toReal :=
    Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hlt
  have hE := hEUR ε hε0 hεlt
  have hstep1 := P11.ereal_aux2 _ _ _ _ hE h10
  -- the register `C` is nonempty
  have hCpos : 0 < Fintype.card C := by
    rcases Nat.eq_zero_or_pos (Fintype.card C) with h0 | h0
    · exfalso
      haveI : IsEmpty C := Fintype.card_eq_zero_iff.mp h0
      have : B.trace = 0 := by
        simp only [Matrix.trace]
        exact Finset.sum_of_isEmpty _
      rw [this, Complex.zero_re] at hpass
      linarith [ENNReal.toReal_nonneg (a := epsPe k n Qtol ν)]
    · exact h0
  set Jc : ℕ := Fintype.card (C × Fin (2 ^ t)) with hJcdef
  have hJc : (Jc : ℝ) = (Fintype.card C : ℝ) * 2 ^ t := by
    rw [hJcdef, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hJpos : (0 : ℝ) < Jc := by
    rw [hJc]; positivity
  set Lj : ℝ := Real.logb 2 Jc with hLjdef
  -- Step 2: chain rule for `C, T` and restriction to `pass`
  have hmain : ∀ ρ' : Matrix ((Fin n → Bool) × E) ((Fin n → Bool) × E) ℂ, IsSubnorm ρ' →
      purifiedDist A ρ' ≤ ε → minEntropy ρ' ≤ smoothHmin ε B + (Lj : EReal) := by
    intro ρ' hρ' hPd
    obtain ⟨ρ'', hsub, hle'', hfid⟩ :=
      P11.main_construct A hApsd hA1 S' B hBpsd hle hSA hptr ρ' hρ'
    have hP : purifiedDist B ρ'' ≤ ε :=
      (P11.purifiedDist_le A ρ' B ρ'' (P11.genFidelity_nonneg A ρ') hfid).trans hPd
    refine sSup_le (fun y hy => ?_)
    obtain ⟨l, ω, rfl, hω, hρl⟩ := hy
    set ω'' : Matrix (E × (C × Fin (2 ^ t))) (E × (C × Fin (2 ^ t))) ℂ :=
      (((Jc : ℝ)⁻¹ : ℝ) : ℂ) • (ω ⊗ₖ (1 : Matrix (C × Fin (2 ^ t)) (C × Fin (2 ^ t)) ℂ))
      with hω''def
    have hω'' : IsState ω'' := by
      refine ⟨?_, ?_⟩
      · apply Matrix.PosSemidef.smul (hω.1.kronecker Matrix.PosSemidef.one)
        exact Complex.zero_le_real.mpr (inv_nonneg.mpr hJpos.le)
      · rw [hω''def, trace_smul, trace_kronecker, hω.2, trace_one, one_mul, smul_eq_mul]
        rw [show (Fintype.card (C × Fin (2 ^ t)) : ℂ) = ((Jc : ℝ) : ℂ) by
          rw [hJcdef]; push_cast; rfl]
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hJpos.ne', Complex.ofReal_one]
    have hineq : ρ'' ≤ ((Real.rpow 2 (-(l - Lj)) : ℝ) : ℂ) •
        ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ ω'') := by
      have h1 : ρ'' ≤ P11.liftJ (((Real.rpow 2 (-l) : ℝ) : ℂ) •
          ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ ω)) :=
        hle''.trans (P11.liftJ_mono hρl)
      have h2 : (P11.liftJ (((Real.rpow 2 (-l) : ℝ) : ℂ) •
          ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ ω)) :
            Matrix ((Fin n → Bool) × (E × (C × Fin (2 ^ t)))) _ ℂ) =
          ((Real.rpow 2 (-(l - Lj)) : ℝ) : ℂ) •
            ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ ω'') := by
        rw [P11.liftJ_smul, P11.liftJ_kron, hω''def, kronecker_smul, smul_smul]
        congr 1
        have e1 : Real.rpow 2 (-(l - Lj)) = Real.rpow 2 (-l) * Jc := by
          rw [show -(l - Lj) = -l + Lj by ring, Real.rpow_eq_pow, Real.rpow_eq_pow,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2), hLjdef,
            Real.rpow_logb (by norm_num) (by norm_num) hJpos]
        rw [e1, ← Complex.ofReal_mul, mul_assoc, mul_inv_cancel₀ hJpos.ne', mul_one]
      rw [h2] at h1
      exact h1
    have hmin : ((l - Lj : ℝ) : EReal) ≤ minEntropy ρ'' :=
      le_sSup ⟨l - Lj, ω'', rfl, hω'', hineq⟩
    have hsm : minEntropy ρ'' ≤ smoothHmin ε B := le_sSup ⟨ρ'', hsub, hP, rfl⟩
    calc (l : EReal) = ((l - Lj : ℝ) : EReal) + (Lj : EReal) := by
          rw [← EReal.coe_add]; congr 1; ring
      _ ≤ smoothHmin ε B + (Lj : EReal) := add_le_add (hmin.trans hsm) le_rfl
  have hstep2 : smoothHmin ε A ≤ smoothHmin ε B + (Lj : EReal) := by
    refine sSup_le (fun y hy => ?_)
    obtain ⟨ρ', h1, h2, rfl⟩ := hy
    exact hmain ρ' h1 h2
  have hfin := P11.ereal_aux3 _ _ _ (hstep1.trans hstep2)
  refine le_trans ?_ hfin
  rw [EReal.coe_le_coe_iff]
  -- `H_* ≤ n(1 - h) − log₂ |C × T|`
  have hlogC : Real.logb 2 (Fintype.card C) ≤ leak := by
    have hc0 : (0 : ℝ) < Fintype.card C := by exact_mod_cast hCpos
    calc Real.logb 2 (Fintype.card C) ≤ Real.logb 2 ((2 : ℝ) ^ leak) :=
          Real.logb_le_logb_of_le (by norm_num) hc0 hC
      _ = leak := Real.logb_rpow (by norm_num) (by norm_num)
  have hLj : Lj = Real.logb 2 (Fintype.card C) + t := by
    rw [hLjdef, hJc, Real.logb_mul (by exact_mod_cast hCpos.ne') (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  unfold hStar
  rw [hLj]
  linarith
