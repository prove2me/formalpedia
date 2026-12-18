-- Prove2me | solution 1 for QChanStein.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:54:08.384372+00:00
-- url     : https://prove2.me/submissions/cb94dbfb-33a7-4c39-9049-6e6505ce977b

import Mathlib
import Definitions.hex_0d.hex_a6.Def_QChanStein_Smoothing

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

open QChanStein
open RegChannelRenyi

namespace L52

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma hc_mul {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g h : ℝ → ℝ) :
    hS.cfc g * hS.cfc h = hS.cfc (fun x => g x * h x) := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hU : star (hS.eigenvectorUnitary : Matrix ι ι ℂ) * (hS.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hS.eigenvectorUnitary.2
  calc (hS.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ g ∘ hS.eigenvalues) *
        star (hS.eigenvectorUnitary : Matrix ι ι ℂ) *
        ((hS.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ h ∘ hS.eigenvalues) *
        star (hS.eigenvectorUnitary : Matrix ι ι ℂ))
      = (hS.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ g ∘ hS.eigenvalues) *
        (star (hS.eigenvectorUnitary : Matrix ι ι ℂ) * (hS.eigenvectorUnitary : Matrix ι ι ℂ)) *
        diagonal (RCLike.ofReal ∘ h ∘ hS.eigenvalues) *
        star (hS.eigenvectorUnitary : Matrix ι ι ℂ) := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
        congr 3
        funext i
        simp

lemma hc_congr {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g h : ℝ → ℝ)
    (hgh : ∀ i, g (hS.eigenvalues i) = h (hS.eigenvalues i)) : hS.cfc g = hS.cfc h := by
  simp only [Matrix.IsHermitian.cfc]
  congr 2
  funext i
  simp [hgh i]

lemma hc_id {S : Matrix ι ι ℂ} (hS : S.IsHermitian) : hS.cfc (fun x => x) = S := by
  rw [← hS.cfc_eq]
  exact cfc_id' ℝ S hS

lemma hc_one {S : Matrix ι ι ℂ} (hS : S.IsHermitian) : hS.cfc (fun _ => 1) = 1 := by
  rw [← hS.cfc_eq]
  exact cfc_const_one ℝ S hS

lemma hc_zero {S : Matrix ι ι ℂ} (hS : S.IsHermitian) : hS.cfc (fun _ => 0) = 0 := by
  rw [← hS.cfc_eq]
  exact cfc_const_zero ℝ S

lemma hc_sub {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g h : ℝ → ℝ) :
    hS.cfc g - hS.cfc h = hS.cfc (fun x => g x - h x) := by
  rw [← hS.cfc_eq, ← hS.cfc_eq, ← hS.cfc_eq]
  exact (cfc_sub g h S).symm

lemma hc_herm {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g : ℝ → ℝ) : (hS.cfc g)ᴴ = hS.cfc g := by
  rw [← hS.cfc_eq]
  exact (cfc_predicate g S).star_eq

lemma hc_psd {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g : ℝ → ℝ)
    (hg : ∀ i, 0 ≤ g (hS.eigenvalues i)) : (hS.cfc g).PosSemidef := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hD : (diagonal (RCLike.ofReal ∘ g ∘ hS.eigenvalues) : Matrix ι ι ℂ).PosSemidef := by
    refine Matrix.PosSemidef.diagonal ?_
    intro i
    show (0 : ℂ) ≤ ((g (hS.eigenvalues i) : ℝ) : ℂ)
    exact Complex.zero_le_real.mpr (hg i)
  have := hD.mul_mul_conjTranspose_same (hS.eigenvectorUnitary : Matrix ι ι ℂ)
  rwa [← Matrix.star_eq_conjTranspose] at this

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma contr_swap (M : Matrix ι ι ℂ) (h : (1 - M * Mᴴ).PosSemidef) : (1 - Mᴴ * M).PosSemidef := by
  have h0 : (0 : Matrix ι ι ℂ) ≤ M * star M := by
    rw [Matrix.star_eq_conjTranspose]; exact (Matrix.posSemidef_self_mul_conjTranspose M).nonneg
  have h0' : (0 : Matrix ι ι ℂ) ≤ star M * M := by
    rw [Matrix.star_eq_conjTranspose]; exact (Matrix.posSemidef_conjTranspose_mul_self M).nonneg
  have h1 : M * star M ≤ 1 := by rw [Matrix.le_iff, Matrix.star_eq_conjTranspose]; exact h
  have hn := (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0).mpr h1
  rw [CStarRing.norm_self_mul_star] at hn
  have hn' : ‖star M * M‖ ≤ 1 := by rw [CStarRing.norm_star_mul_self]; exact hn
  have h2 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0').mp hn'
  rw [Matrix.le_iff, Matrix.star_eq_conjTranspose] at h2
  exact h2

lemma sqrt_facts {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    (hP.1.cfc Real.sqrt)ᴴ = hP.1.cfc Real.sqrt ∧ hP.1.cfc Real.sqrt * hP.1.cfc Real.sqrt = P := by
  refine ⟨hc_herm _ _, ?_⟩
  rw [hc_mul, hc_congr hP.1 _ (fun x => x) (fun i => Real.mul_self_sqrt (hP.eigenvalues_nonneg i)),
    hc_id]

end L52

open L52 in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (N B Z : Matrix ι ι ℂ)
    (hN : N.PosSemidef) (hB : B.PosSemidef) (hZ : Z.PosSemidef) (hle : (B + Z - N).PosSemidef) :
    ∃ X F : Matrix ι ι ℂ, msqrt N = X + F ∧ (B - X * Xᴴ).PosSemidef ∧ (Z - F * Fᴴ).PosSemidef := by
  set S := B + Z with hSdef
  have hSpsd : S.PosSemidef := hB.add hZ
  have hS := hSpsd.1
  have hev : ∀ i, 0 ≤ hS.eigenvalues i := hSpsd.eigenvalues_nonneg
  set fp : ℝ → ℝ := fun x => if x = 0 then 0 else x⁻¹ with hfp
  set Sp := hS.cfc fp with hSp
  set Ps := hS.cfc (fun x => if x = 0 then 0 else 1) with hPs
  set R := hS.cfc (fun x => Real.sqrt (fp x)) with hR
  have hSSp : S * Sp = Ps := by
    conv_lhs => rw [← hc_id hS]
    rw [hSp, hc_mul]
    apply hc_congr
    intro i
    by_cases h : hS.eigenvalues i = 0
    · simp [hfp, h]
    · simp [hfp, h]
  have hSpSSp : Sp * S * Sp = Sp := by
    conv_lhs => rw [← hc_id hS]
    rw [hSp, hc_mul, hc_mul]
    apply hc_congr
    intro i
    by_cases h : hS.eigenvalues i = 0
    · simp [hfp, h]
    · simp only [hfp, h, if_false]; field_simp
  have hRR : R * R = Sp := by
    rw [hR, hc_mul]
    apply hc_congr
    intro i
    apply Real.mul_self_sqrt
    simp only [hfp]
    split_ifs
    · exact le_refl _
    · exact inv_nonneg.mpr (hev i)
  have hRSR : R * S * R = Ps := by
    conv_lhs => rw [← hc_id hS]
    rw [hR, hc_mul, hc_mul]
    apply hc_congr
    intro i
    have hf0 : 0 ≤ fp (hS.eigenvalues i) := by
      simp only [hfp]; split_ifs
      · exact le_refl _
      · exact inv_nonneg.mpr (hev i)
    have e : Real.sqrt (fp (hS.eigenvalues i)) * hS.eigenvalues i * Real.sqrt (fp (hS.eigenvalues i))
        = fp (hS.eigenvalues i) * hS.eigenvalues i := by
      rw [mul_comm (Real.sqrt _ * _), ← mul_assoc, Real.mul_self_sqrt hf0, mul_comm]
    rw [e]
    by_cases h : hS.eigenvalues i = 0
    · simp [hfp, h]
    · simp only [hfp, h, if_false]; field_simp
  have hQS : (1 - Ps) * S = 0 := by
    conv_lhs => rw [← hc_id hS, ← hc_one hS]
    rw [hPs, hc_sub, hc_mul, ← hc_zero hS]
    apply hc_congr
    intro i
    by_cases h : hS.eigenvalues i = 0
    · simp [h]
    · simp [h]
  have hQpsd : (1 - Ps).PosSemidef := by
    rw [← hc_one hS, hPs, hc_sub]
    apply hc_psd
    intro i
    by_cases h : hS.eigenvalues i = 0
    · simp [h]
    · simp [h]
  have hSpH : Spᴴ = Sp := hc_herm _ _
  have hRH : Rᴴ = R := hc_herm _ _
  have hQH : (1 - Ps)ᴴ = 1 - Ps := hQpsd.1.eq
  have hNs : msqrt N = hN.1.cfc Real.sqrt := hN.1.cfc_eq _
  obtain ⟨hNhH, hNhNh⟩ := sqrt_facts hN
  set Nh := hN.1.cfc Real.sqrt with hNh
  have hle' : (S - N).PosSemidef := hle
  have hsupp : (1 - Ps) * Nh = 0 := by
    have h1 := hle'.mul_mul_conjTranspose_same (1 - Ps)
    have h2 : (1 - Ps) * S * (1 - Ps)ᴴ = 0 := by rw [hQS, Matrix.zero_mul]
    have h3 : ((1 - Ps) * N * (1 - Ps)ᴴ).PosSemidef := hN.mul_mul_conjTranspose_same _
    have h4 : (1 - Ps) * (S - N) * (1 - Ps)ᴴ = -((1 - Ps) * N * (1 - Ps)ᴴ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, h2, zero_sub]
    rw [h4] at h1
    have htr : ((1 - Ps) * N * (1 - Ps)ᴴ).trace = 0 := by
      have a := h3.trace_nonneg
      have b := h1.trace_nonneg
      rw [Matrix.trace_neg] at b
      exact le_antisymm (neg_nonneg.mp b) a
    have hA : (1 - Ps) * N * (1 - Ps)ᴴ = ((1 - Ps) * Nh) * ((1 - Ps) * Nh)ᴴ := by
      rw [Matrix.conjTranspose_mul, hNhH, ← hNhNh]
      simp only [Matrix.mul_assoc]
    rw [hA] at htr
    exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp htr
  have hNh_eq : Ps * Nh = Nh := by
    have h := hsupp
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h.symm
  have key : ∀ P : Matrix ι ι ℂ, P.PosSemidef → (S - P).PosSemidef →
      (P - (P * Sp * Nh) * (P * Sp * Nh)ᴴ).PosSemidef := by
    intro P hP hSP
    have hPH : Pᴴ = P := hP.1.eq
    obtain ⟨hPhH, hPhPh⟩ := sqrt_facts hP
    set Ph := hP.1.cfc Real.sqrt with hPh
    set M := R * Ph with hM
    have hMM : M * Mᴴ = R * P * R := by
      rw [hM, Matrix.conjTranspose_mul, hPhH, hRH, ← hPhPh]
      simp only [Matrix.mul_assoc]
    have h1 : (1 - M * Mᴴ).PosSemidef := by
      rw [hMM]
      have e : 1 - R * P * R = (1 - Ps) + R * (S - P) * Rᴴ := by
        rw [hRH, Matrix.mul_sub, Matrix.sub_mul, hRSR]
        abel
      rw [e]
      exact hQpsd.add (hSP.mul_mul_conjTranspose_same R)
    have h2 := contr_swap M h1
    have hMtM : Mᴴ * M = Ph * Sp * Ph := by
      rw [hM, Matrix.conjTranspose_mul, hPhH, hRH, ← hRR]
      simp only [Matrix.mul_assoc]
    rw [hMtM] at h2
    have h3 : (P - P * Sp * P).PosSemidef := by
      have h5 := h2.mul_mul_conjTranspose_same Ph
      have e : Ph * (1 - Ph * Sp * Ph) * Phᴴ = P - P * Sp * P := by
        rw [hPhH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPhPh, ← hPhPh]
        simp only [Matrix.mul_assoc]
      rwa [e] at h5
    have h4 : (P * Sp * S * Sp * P - P * Sp * N * Sp * P).PosSemidef := by
      have h5 := hle'.mul_mul_conjTranspose_same (P * Sp)
      have e : (P * Sp) * (S - N) * (P * Sp)ᴴ = P * Sp * S * Sp * P - P * Sp * N * Sp * P := by
        rw [Matrix.conjTranspose_mul, hSpH, hPH, Matrix.mul_sub, Matrix.sub_mul]
        simp only [Matrix.mul_assoc]
      rwa [e] at h5
    have e5 : P * Sp * S * Sp * P = P * Sp * P := by
      rw [show P * Sp * S * Sp * P = P * (Sp * S * Sp) * P by simp only [Matrix.mul_assoc], hSpSSp]
    have e6 : (P * Sp * Nh) * (P * Sp * Nh)ᴴ = P * Sp * N * Sp * P := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hNhH, hSpH, hPH, ← hNhNh]
      simp only [Matrix.mul_assoc]
    rw [e6]
    have e7 : P - P * Sp * N * Sp * P =
        (P - P * Sp * P) + (P * Sp * S * Sp * P - P * Sp * N * Sp * P) := by
      rw [e5]; abel
    rw [e7]
    exact h3.add h4
  refine ⟨B * Sp * Nh, Z * Sp * Nh, ?_, key B hB ?_, key Z hZ ?_⟩
  · rw [hNs, ← Matrix.add_mul, ← Matrix.add_mul, ← hSdef, hSSp, hNh_eq]
  · have : S - B = Z := by rw [hSdef]; abel
    rw [this]; exact hZ
  · have : S - Z = B := by rw [hSdef]; abel
    rw [this]; exact hB
