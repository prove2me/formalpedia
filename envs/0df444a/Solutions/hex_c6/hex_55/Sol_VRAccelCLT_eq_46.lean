-- Prove2me | solution 1 for VRAccelCLT.eq_46
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-05T15:36:06.228891+00:00
-- url     : https://prove2.me/submissions/f1396e40-ae69-412e-bd39-d864c29c6bd8

import Mathlib
import Definitions.hex_66.hex_6e.Def_VRAccelCLT_specRad
import Definitions.hex_e5.hex_28.Def_VRAccelCLT_accelBlock

open VRAccelCLT

private lemma complex_quad_norm_eq {b d : ℝ} {z : ℂ}
    (hdisc : b ^ 2 ≤ 4 * d) (hroot : z ^ 2 - (b : ℂ) * z + (d : ℂ) = 0) :
    ‖z‖ = Real.sqrt d := by
  have hd : 0 ≤ d := by nlinarith [sq_nonneg b]
  have hre : z.re ^ 2 - z.im ^ 2 - b * z.re + d = 0 := by
    have h := congr_arg Complex.re hroot
    simp [sq] at h
    linarith
  have him : 2 * z.re * z.im - b * z.im = 0 := by
    have h := congr_arg Complex.im hroot
    simp [sq] at h
    linarith
  have hnsq : z.re ^ 2 + z.im ^ 2 = d := by
    by_cases hy : z.im = 0
    · rw [hy] at hre ⊢
      have h1 : (2 * z.re - b) ^ 2 = b ^ 2 - 4 * d := by linarith
      have h2 : (2 * z.re - b) ^ 2 ≤ 0 := by linarith
      have h3 : 2 * z.re - b = 0 := sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _))
      have h4 : z.re = b / 2 := by linarith
      rw [h4] at hre ⊢
      linarith
    · have h1 : (2 * z.re - b) * z.im = 0 := by linarith
      have h2 : 2 * z.re - b = 0 := (mul_eq_zero.mp h1).resolve_right hy
      have h3 : z.re = b / 2 := by linarith
      rw [h3] at hre ⊢
      linarith
  have hnorm_sq : ‖z‖ ^ 2 = d := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    linarith
  calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
    _ = Real.sqrt d := by rw [hnorm_sq]

private lemma exists_complex_quad_root {b d : ℝ} (hdisc : b ^ 2 ≤ 4 * d) :
    ∃ z : ℂ, z ^ 2 - (b : ℂ) * z + (d : ℂ) = 0 := by
  let s : ℝ := Real.sqrt (d - b ^ 2 / 4)
  refine ⟨⟨b / 2, s⟩, ?_⟩
  have hs : s ^ 2 = d - b ^ 2 / 4 := Real.sq_sqrt (by linarith)
  apply Complex.ext
  · simp [sq]; linarith
  · simp [sq]; ring

private lemma mem_spectrum_matrix_iff_exists_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ ∃ v : n → ℂ, v ≠ 0 ∧ A.mulVec v = z • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.exists_mulVec_eq_zero_iff.symm]
  constructor
  · rintro ⟨v, hv, hmul⟩
    refine ⟨v, hv, ?_⟩
    have h1 : (algebraMap ℂ (Matrix n n ℂ) z - A).mulVec v = z • v - A.mulVec v := by
      rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1, sub_eq_zero] at hmul
    exact hmul.symm
  · rintro ⟨v, hv, hmul⟩
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      hmul, sub_self]

private lemma spectrum_accelBlock_diagonal {m : ℕ} (α β : ℝ) (lam : Fin m → ℝ) (z : ℂ) :
    z ∈ spectrum ℂ ((accelBlock α β (Matrix.diagonal lam)).map (algebraMap ℝ ℂ)) ↔
      ∃ i : Fin m, z ^ 2 - (((1 + β) * (1 - α * lam i) : ℝ) : ℂ) * z +
        ((β * (1 - α * lam i) : ℝ) : ℂ) = 0 := by
  rw [mem_spectrum_matrix_iff_exists_eigenvector]
  let M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
    (accelBlock α β (Matrix.diagonal lam)).map (algebraMap ℝ ℂ)
  have hM : M = Matrix.fromBlocks
      (Matrix.diagonal fun i => (((1 + β) * (1 - α * lam i) : ℝ) : ℂ))
      (Matrix.diagonal fun i => ((-(β * (1 - α * lam i)) : ℝ) : ℂ))
      1 0 := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        by_cases hij : i = j
        · subst hij
          simp [M, accelBlock, Matrix.fromBlocks, Matrix.diagonal]
        · simp [M, accelBlock, Matrix.fromBlocks, Matrix.diagonal, hij]
      | inr j =>
        by_cases hij : i = j
        · subst hij
          simp [M, accelBlock, Matrix.fromBlocks, Matrix.diagonal]
        · simp [M, accelBlock, Matrix.fromBlocks, Matrix.diagonal, hij]
    | inr i =>
      cases b with
      | inl j =>
        by_cases hij : i = j
        · subst hij; simp [M, accelBlock, Matrix.fromBlocks]
        · simp [M, accelBlock, Matrix.fromBlocks, hij]
      | inr j =>
        simp [M, accelBlock, Matrix.fromBlocks]
  constructor
  · rintro ⟨v, hv, hmul⟩
    change M.mulVec v = z • v at hmul
    rw [hM] at hmul
    let v1 : Fin m → ℂ := v ∘ Sum.inl
    let v2 : Fin m → ℂ := v ∘ Sum.inr
    have hmul_inl : ∀ i : Fin m,
        (((1 + β) * (1 - α * lam i) : ℝ) : ℂ) * v1 i +
        ((-(β * (1 - α * lam i)) : ℝ) : ℂ) * v2 i = z * v1 i := by
      intro i
      have h := congr_fun hmul (Sum.inl i)
      simpa [v1, v2, Matrix.fromBlocks_mulVec, Matrix.mulVec_diagonal] using h
    have hmul_inr : ∀ i : Fin m, v1 i = z * v2 i := by
      intro i
      have h := congr_fun hmul (Sum.inr i)
      simpa [v1, v2, Matrix.fromBlocks_mulVec] using h
    have hv2 : ∃ i : Fin m, v2 i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv
      ext x
      cases x with
      | inl i =>
        change v1 i = 0
        rw [hmul_inr i, hall i, mul_zero]
      | inr i => exact hall i
    obtain ⟨i, hi⟩ := hv2
    refine ⟨i, ?_⟩
    have h1 := hmul_inl i
    rw [hmul_inr i] at h1
    have h2 : (z ^ 2 - (((1 + β) * (1 - α * lam i) : ℝ) : ℂ) * z +
        ((β * (1 - α * lam i) : ℝ) : ℂ)) * v2 i = 0 := by
      push_cast at h1 ⊢
      linear_combination -h1
    exact (mul_eq_zero.mp h2).resolve_right hi
  · rintro ⟨i, hroot⟩
    let v : Fin m ⊕ Fin m → ℂ := Sum.elim (Pi.single i z) (Pi.single i 1)
    refine ⟨v, ?_, ?_⟩
    · intro h0
      have h := congr_fun h0 (Sum.inr i)
      simp [v] at h
    · change M.mulVec v = z • v
      rw [hM]
      ext x
      cases x with
      | inl j =>
        simp only [v, Matrix.fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply,
          Matrix.mulVec_diagonal, Function.comp_apply, Sum.elim_inr,
          Pi.smul_apply, smul_eq_mul]
        by_cases hij : j = i
        · subst hij
          simp only [Pi.single_eq_same]
          push_cast at hroot ⊢
          linear_combination -hroot
        · simp [Pi.single_eq_of_ne hij]
      | inr j =>
        simp only [v, Matrix.fromBlocks_mulVec, Sum.elim_inr, Matrix.one_mulVec,
          Matrix.zero_mulVec, add_zero, Function.comp_apply, Sum.elim_inl,
          Pi.smul_apply, smul_eq_mul]
        by_cases hij : j = i
        · subst hij; simp
        · simp [Pi.single_eq_of_ne hij]

theorem solution {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (hH : H.IsHermitian)
    (η L α γ β ρ₂ : ℝ) (hη : 0 < η) (hL : 0 < L) (hηL : η ≤ L)
    (hlam : ∀ i, η ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ L)
    (hα : 0 < α) (hαL : α ≤ 1 / L) (hγ : γ = Real.sqrt (α * η)) (hβ : β = (1 - γ) / (1 + γ))
    (hρ : 1 - γ < ρ₂) (hρ1 : ρ₂ < 1) :
    specRad (accelBlock α β H) =
        ⨆ i, ENNReal.ofReal (Real.sqrt (β * (1 - α * hH.eigenvalues i))) ∧
      (⨆ i, ENNReal.ofReal (Real.sqrt (β * (1 - α * hH.eigenvalues i))))
        ≤ ENNReal.ofReal (Real.sqrt (β * (1 - α * η))) ∧
      Real.sqrt (β * (1 - α * η)) = Real.sqrt ((1 - γ) * (1 - γ ^ 2) / (1 + γ)) ∧
      Real.sqrt ((1 - γ) * (1 - γ ^ 2) / (1 + γ)) = 1 - γ ∧
      1 - γ < ρ₂ ∧ ρ₂ < ρ₂ ^ (1 / 2 : ℝ) := by
  have hαη_pos : 0 < α * η := mul_pos hα hη
  have hαL_le : α * L ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hαL (le_of_lt hL)
    rwa [one_div_mul_cancel (ne_of_gt hL)] at this
  have hαη_le : α * η ≤ 1 := by nlinarith
  have hγ_pos : 0 < γ := by rw [hγ]; exact Real.sqrt_pos.mpr hαη_pos
  have hγ_sq : γ ^ 2 = α * η := by rw [hγ]; exact Real.sq_sqrt (le_of_lt hαη_pos)
  have hγ_le : γ ≤ 1 := by
    rw [hγ]
    calc Real.sqrt (α * η) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hαη_le
      _ = 1 := Real.sqrt_one
  have h1mγ : 0 ≤ 1 - γ := by linarith
  have h1pγ : 0 < 1 + γ := by linarith
  have hβ_nonneg : 0 ≤ β := by rw [hβ]; exact div_nonneg h1mγ (le_of_lt h1pγ)
  have hρ_pos : 0 < ρ₂ := by linarith
  -- Similarity of accelBlock α β H and accelBlock α β (diagonal hH.eigenvalues)
  have hspec_eq : spectrum ℂ ((accelBlock α β H).map (algebraMap ℝ ℂ)) =
      spectrum ℂ ((accelBlock α β (Matrix.diagonal hH.eigenvalues)).map (algebraMap ℝ ℂ)) := by
    let U : Matrix (Fin m) (Fin m) ℝ := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
    let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal hH.eigenvalues
    have hU_mul : U * star U = 1 :=
      Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
    have hU_mul' : star U * U = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
    have hUDU : U * D * star U = H := by
      have hst := hH.spectral_theorem
      simpa [U, D, Unitary.conjStarAlgAut_apply] using hst.symm
    let V : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := Matrix.fromBlocks U 0 0 U
    let Vinv : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
      Matrix.fromBlocks (star U) 0 0 (star U)
    have hVV : V * Vinv = 1 := by
      simp [V, Vinv, Matrix.fromBlocks_multiply, hU_mul, Matrix.fromBlocks_one]
    have hV'V : Vinv * V = 1 := by
      simp [V, Vinv, Matrix.fromBlocks_multiply, hU_mul', Matrix.fromBlocks_one]
    have hconj : V * accelBlock α β D * Vinv = accelBlock α β H := by
      have h1 : U * (1 - α • D) * star U = 1 - α • H := by
        rw [mul_sub, sub_mul, mul_one, hU_mul, Matrix.mul_smul, Matrix.smul_mul, hUDU]
      simp only [V, Vinv, accelBlock, Matrix.fromBlocks_multiply, mul_zero, zero_mul, add_zero,
        zero_add, mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg,
        Matrix.neg_mul]
      rw [h1, hU_mul]
    let VC : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := V.map (algebraMap ℝ ℂ)
    let VinvC : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Vinv.map (algebraMap ℝ ℂ)
    have hVC_mul : VC * VinvC = 1 := by
      change V.map (algebraMap ℝ ℂ) * Vinv.map (algebraMap ℝ ℂ) = 1
      rw [← Matrix.map_mul, hVV, Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
    have hVinvC_mul : VinvC * VC = 1 := by
      change Vinv.map (algebraMap ℝ ℂ) * V.map (algebraMap ℝ ℂ) = 1
      rw [← Matrix.map_mul, hV'V, Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
    have hVC_unit : IsUnit VC := ⟨⟨VC, VinvC, hVC_mul, hVinvC_mul⟩, rfl⟩
    have hVinvC_unit : IsUnit VinvC := ⟨⟨VinvC, VC, hVinvC_mul, hVC_mul⟩, rfl⟩
    have hconjC : (accelBlock α β H).map (algebraMap ℝ ℂ) =
        VC * (accelBlock α β D).map (algebraMap ℝ ℂ) * VinvC := by
      change (accelBlock α β H).map (algebraMap ℝ ℂ) =
        V.map (algebraMap ℝ ℂ) * (accelBlock α β D).map (algebraMap ℝ ℂ) * Vinv.map (algebraMap ℝ ℂ)
      rw [← hconj, Matrix.map_mul, Matrix.map_mul]
    rw [hconjC]
    ext z
    simp only [spectrum.mem_iff]
    constructor
    · intro h hu
      apply h
      have heq : algebraMap ℂ (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) z -
            VC * (accelBlock α β D).map (algebraMap ℝ ℂ) * VinvC =
          VC * (algebraMap ℂ (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) z -
            (accelBlock α β D).map (algebraMap ℝ ℂ)) * VinvC := by
        rw [mul_sub, sub_mul, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
          mul_one, hVC_mul]
      rw [heq]
      exact (hVC_unit.mul hu).mul hVinvC_unit
    · intro h hu
      apply h
      have heq : algebraMap ℂ (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) z -
            (accelBlock α β D).map (algebraMap ℝ ℂ) =
          VinvC * (algebraMap ℂ (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) z -
            VC * (accelBlock α β D).map (algebraMap ℝ ℂ) * VinvC) * VC := by
        rw [mul_sub, sub_mul, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
          mul_one, hVinvC_mul]
        congr 1
        calc (accelBlock α β D).map (algebraMap ℝ ℂ)
            = 1 * (accelBlock α β D).map (algebraMap ℝ ℂ) * 1 := by simp
          _ = (VinvC * VC) * (accelBlock α β D).map (algebraMap ℝ ℂ) * (VinvC * VC) := by
              rw [hVinvC_mul]
          _ = VinvC * (VC * (accelBlock α β D).map (algebraMap ℝ ℂ) * VinvC) * VC := by
              simp only [mul_assoc]
      rw [heq]
      exact (hVinvC_unit.mul hu).mul hVC_unit
  -- Discriminant is nonpositive for every i
  have hdisc : ∀ i : Fin m,
      ((1 + β) * (1 - α * hH.eigenvalues i)) ^ 2 ≤ 4 * (β * (1 - α * hH.eigenvalues i)) := by
    intro i
    have hli_lo : η ≤ hH.eigenvalues i := (hlam i).1
    have hli_hi : hH.eigenvalues i ≤ L := (hlam i).2
    have hci_nonneg : 0 ≤ 1 - α * hH.eigenvalues i := by nlinarith
    have hci_le : 1 - α * hH.eigenvalues i ≤ 1 - γ ^ 2 := by nlinarith
    have h1pβ : 1 + β = 2 / (1 + γ) := by
      rw [hβ]; field_simp [ne_of_gt h1pγ]; ring
    have hdiff : ((1 + β) * (1 - α * hH.eigenvalues i)) ^ 2 -
        4 * (β * (1 - α * hH.eigenvalues i)) =
        (1 - α * hH.eigenvalues i) * (4 / (1 + γ) ^ 2) *
          ((1 - α * hH.eigenvalues i) - (1 - γ ^ 2)) := by
      rw [h1pβ, hβ]
      field_simp [ne_of_gt h1pγ]
      ring
    have hnonpos : (1 - α * hH.eigenvalues i) * (4 / (1 + γ) ^ 2) *
        ((1 - α * hH.eigenvalues i) - (1 - γ ^ 2)) ≤ 0 := by
      have h1 : 0 ≤ (1 - α * hH.eigenvalues i) * (4 / (1 + γ) ^ 2) := by positivity
      have h2 : (1 - α * hH.eigenvalues i) - (1 - γ ^ 2) ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    linarith
  refine ⟨?_, ?_, ?_, ?_, hρ, ?_⟩
  · -- Conjunct 1: specRad (accelBlock α β H) = ⨆ i, ENNReal.ofReal (√(β * (1 - α * λ_i)))
    unfold specRad spectralRadius
    rw [hspec_eq]
    apply le_antisymm
    · refine iSup₂_le fun z hz => ?_
      rw [spectrum_accelBlock_diagonal] at hz
      obtain ⟨i, hroot⟩ := hz
      have hnorm : ‖z‖ = Real.sqrt (β * (1 - α * hH.eigenvalues i)) :=
        complex_quad_norm_eq (hdisc i) hroot
      have hcast : (‖z‖₊ : ENNReal) = ENNReal.ofReal (Real.sqrt (β * (1 - α * hH.eigenvalues i))) := by
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, hnorm]
      rw [hcast]
      exact le_iSup (fun j => ENNReal.ofReal (Real.sqrt (β * (1 - α * hH.eigenvalues j)))) i
    · refine iSup_le fun i => ?_
      obtain ⟨z, hroot⟩ := exists_complex_quad_root (hdisc i)
      have hz : z ∈ spectrum ℂ ((accelBlock α β (Matrix.diagonal hH.eigenvalues)).map (algebraMap ℝ ℂ)) :=
        (spectrum_accelBlock_diagonal α β hH.eigenvalues z).mpr ⟨i, hroot⟩
      have hnorm : ‖z‖ = Real.sqrt (β * (1 - α * hH.eigenvalues i)) :=
        complex_quad_norm_eq (hdisc i) hroot
      have hcast : ENNReal.ofReal (Real.sqrt (β * (1 - α * hH.eigenvalues i))) = (‖z‖₊ : ENNReal) := by
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, hnorm]
      rw [hcast]
      exact le_iSup₂_of_le z hz le_rfl
  · -- Conjunct 2: ⨆ i, ... ≤ ENNReal.ofReal (√(β * (1 - α * η)))
    refine iSup_le fun i => ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.sqrt_le_sqrt
    have hli : η ≤ hH.eigenvalues i := (hlam i).1
    have hsub : 1 - α * hH.eigenvalues i ≤ 1 - α * η := by nlinarith
    exact mul_le_mul_of_nonneg_left hsub hβ_nonneg
  · -- Conjunct 3: √(β * (1 - α * η)) = √((1 - γ) * (1 - γ^2) / (1 + γ))
    congr 1
    rw [hβ, ← hγ_sq]
    ring
  · -- Conjunct 4: √((1 - γ) * (1 - γ^2) / (1 + γ)) = 1 - γ
    have hsimp : (1 - γ) * (1 - γ ^ 2) / (1 + γ) = (1 - γ) ^ 2 := by
      field_simp [ne_of_gt h1pγ]
      ring
    rw [hsimp, Real.sqrt_sq h1mγ]
  · -- Conjunct 6: ρ₂ < ρ₂ ^ (1/2 : ℝ)
    have h1 : ρ₂ ^ (1 : ℝ) < ρ₂ ^ (1 / 2 : ℝ) := by
      exact Real.rpow_lt_rpow_of_exponent_gt hρ_pos hρ1 (by norm_num)
    simpa using h1
