-- Prove2me | solution 1 for ConstructiveMOE.proposition_B_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:47:41.113482+00:00
-- url     : https://prove2.me/submissions/b406efc3-974a-4f43-9e4c-d4a034e6c492

import Mathlib
import Definitions.hex_8f.hex_f7.Def_ConstructiveMOE_ConstructionB

open Matrix
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace ConstructiveMOE

noncomputable section

section GroupFacts

variable {Γ : Type*} [Group Γ] [DecidableEq Γ] [Fintype Γ]

private lemma lamG_mul (g h : Γ) : lamG g * lamG h = lamG (g * h) := by
  ext x y
  simp only [lamG, mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (h * y)]
  · by_cases hx : x = g * (h * y)
    · simp [hx, mul_assoc]
    · simp [hx, ← mul_assoc]
  · intro z _ hz
    rw [if_neg hz, mul_zero]
  · intro h'; exact absurd (Finset.mem_univ _) h'

private lemma lamG_one : lamG (1 : Γ) = 1 := by
  ext x y
  simp [lamG, one_apply]

private lemma lamG_apply (g x y : Γ) : lamG g x y = if x = g * y then 1 else 0 := rfl

private lemma lamG_conjTranspose (g : Γ) : (lamG g)ᴴ = lamG g⁻¹ := by
  ext x y
  simp only [conjTranspose_apply, lamG_apply]
  by_cases h : y = g * x
  · rw [if_pos h, if_pos (by rw [h, inv_mul_cancel_left])]; simp
  · rw [if_neg h, if_neg (fun h' => h (by rw [h', mul_inv_cancel_left])), star_zero]

private def lamHom : Γ →* Matrix Γ Γ ℂ where
  toFun := lamG
  map_one' := lamG_one
  map_mul' g h := (lamG_mul g h).symm

end GroupFacts

section General

variable {ι D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] [Nonempty D]

private lemma pow_even_psd {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ)
    (hX : X.IsHermitian) (m : ℕ) : (X ^ (2 * m)).PosSemidef := by
  rw [pow_mul', sq]
  have h := posSemidef_conjTranspose_mul_self (X ^ m)
  rwa [conjTranspose_pow, hX.eq] at h

variable (R : Matrix D D ℂ) (hR : R.PosSemidef)

include hR

private lemma oPR_posDef : (1 + R).PosDef := Matrix.PosDef.add_posSemidef Matrix.PosDef.one hR

private lemma gF_posDef : ((1 + R)⁻¹).PosDef := (oPR_posDef R hR).inv

private lemma gF_herm : ((1 + R)⁻¹).IsHermitian := (gF_posDef R hR).isHermitian

private lemma gF_mul : (1 + R)⁻¹ * (1 + R) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (oPR_posDef R hR).det_pos.ne')

private lemma mul_gF : (1 + R) * (1 + R)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (oPR_posDef R hR).det_pos.ne')

private lemma one_sub_gF_psd : (1 - (1 + R)⁻¹).PosSemidef := by
  set F := (1 + R)⁻¹
  have h1 := gF_mul R hR
  have h2 := mul_gF R hR
  have e : 1 - F = F * (R + R * R) * F := by
    have e1 : F * (R + R * R) * F = F * R * ((1 + R) * F) := by noncomm_ring
    rw [e1, h2, mul_one]
    have e2 : 1 - F = F * (1 + R) - F := by rw [h1]
    rw [e2]; noncomm_ring
  rw [e]
  have hRR : (R * R).PosSemidef := by
    have : R * R = Rᴴ * R := by rw [hR.1.eq]
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  have := (hR.add hRR).conjTranspose_mul_mul_same F
  rwa [(gF_herm R hR).eq] at this

private lemma one_sub_gFF_psd : (1 - (1 + R)⁻¹ * (1 + R)⁻¹).PosSemidef := by
  set F := (1 + R)⁻¹
  have h1 := gF_mul R hR
  have h2 := mul_gF R hR
  have e : 1 - F * F = F * (2 • R + R * R) * F := by
    have e1 : F * (2 • R + R * R) * F = F * (1 + R) * ((1 + R) * F) - F * F := by
      simp only [two_nsmul]; noncomm_ring
    rw [e1, h1, h2, one_mul]
  rw [e]
  have hRR : (R * R).PosSemidef := by
    have : R * R = Rᴴ * R := by rw [hR.1.eq]
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  have h2R : (2 • R).PosSemidef := by rw [two_nsmul]; exact hR.add hR
  have := (h2R.add hRR).conjTranspose_mul_mul_same F
  rwa [(gF_herm R hR).eq] at this

private lemma gF_le_one : (1 + R)⁻¹ ≤ 1 := by
  rw [Matrix.le_iff]; exact one_sub_gF_psd R hR

private lemma gF_nonneg : 0 ≤ (1 + R)⁻¹ := by
  rw [Matrix.nonneg_iff_posSemidef]; exact (gF_posDef R hR).posSemidef

private lemma gF_norm_le_one : ‖(1 + R)⁻¹‖ ≤ 1 := by
  have := CStarAlgebra.norm_le_norm_of_nonneg_of_le (gF_nonneg R hR) (gF_le_one R hR)
  rwa [norm_one] at this

end General

section Channel

variable {ι D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] [Nonempty D]

private lemma dc_apply (W : ι → Matrix D D ℂ) (F ρ : Matrix D D ℂ) (s t : ι) :
    dampedChannel W F ρ s t =
      (Fintype.card ι : ℂ)⁻¹ * (W s * F * ρ * F * (W t)ᴴ).trace +
        if s = t then (Fintype.card ι : ℂ)⁻¹ * ((1 - F * F) * ρ).trace else 0 := by
  simp [dampedChannel]

private lemma trace_WXW (W : Matrix D D ℂ) (hW : Wᴴ * W = 1) (X : Matrix D D ℂ) :
    (W * X * Wᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, hW, one_mul]

private lemma dc_diag (W : ι → Matrix D D ℂ) (hW : ∀ s, (W s)ᴴ * W s = 1) (F ρ : Matrix D D ℂ)
    (htr : ρ.trace = 1) (s : ι) : dampedChannel W F ρ s s = (Fintype.card ι : ℂ)⁻¹ := by
  rw [dc_apply, if_pos rfl]
  have h1 : (W s * F * ρ * F * (W s)ᴴ).trace = (F * F * ρ).trace := by
    rw [show W s * F * ρ * F * (W s)ᴴ = W s * (F * ρ * F) * (W s)ᴴ by
      simp only [mul_assoc], trace_WXW _ (hW s), Matrix.trace_mul_cycle]
  rw [h1, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htr]
  ring

private lemma psd_factor (ρ : Matrix D D ℂ) (hρ : ρ.PosSemidef) : ∃ B : Matrix D D ℂ, ρ = Bᴴ * B := by
  have h0 : 0 ≤ ρ := Matrix.nonneg_iff_posSemidef.mpr hρ
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h0
  exact ⟨b, hb⟩

private lemma trace_psd_mul_nonneg (ρ Y : Matrix D D ℂ) (hρ : ρ.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (ρ * Y).trace.re := by
  obtain ⟨B, rfl⟩ := psd_factor ρ hρ
  have h : (Bᴴ * B * Y).trace = (B * Y * Bᴴ).trace := by rw [Matrix.trace_mul_cycle B Y Bᴴ]
  rw [h]
  have hp : (B * Y * Bᴴ).PosSemidef := by
    have := hY.conjTranspose_mul_mul_same Bᴴ
    rwa [conjTranspose_conjTranspose] at this
  exact (Complex.nonneg_iff.mp hp.trace_nonneg).1

private lemma trace_le_norm (ρ X : Matrix D D ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hX : IsSelfAdjoint X) : (ρ * X).trace.re ≤ ‖X‖ := by
  have h1 : X ≤ algebraMap ℝ (Matrix D D ℂ) ‖X‖ := hX.le_algebraMap_norm_self
  rw [Matrix.le_iff] at h1
  have h2 := trace_psd_mul_nonneg ρ _ hρ h1
  rw [Matrix.mul_sub, Matrix.trace_sub, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, htr] at h2
  simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im] at h2
  linarith

private lemma dc_psd (W : ι → Matrix D D ℂ) (F ρ : Matrix D D ℂ) (hFh : F.IsHermitian)
    (h1FF : (1 - F * F).PosSemidef) (hρ : ρ.PosSemidef) : (dampedChannel W F ρ).PosSemidef := by
  obtain ⟨B, hB⟩ := psd_factor ρ hρ
  set Wv : ι → Matrix D D ℂ := fun s => W s * F * Bᴴ with hWv
  set M : Matrix (D × D) ι ℂ := fun z s => Wv s z.1 z.2 with hM
  set c : ℂ := (Fintype.card ι : ℂ)⁻¹ * ((1 - F * F) * ρ).trace with hc
  have hΛ : ∀ s t, (W s * F * ρ * F * (W t)ᴴ).trace = (Mᴴ * M) t s := by
    intro s t
    rw [hB]
    have e1 : (W s * F * (Bᴴ * B) * F * (W t)ᴴ).trace = ((Wv t)ᴴ * Wv s).trace := by
      rw [hWv]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hFh.eq]
      rw [show W s * F * (Bᴴ * B) * F * (W t)ᴴ = (W s * F * Bᴴ) * (B * F * (W t)ᴴ) by
        simp only [mul_assoc], Matrix.trace_mul_comm]
      simp only [mul_assoc]
    rw [e1, Matrix.trace, mul_apply]
    simp only [diag_apply, mul_apply, conjTranspose_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hdecomp : dampedChannel W F ρ = (Fintype.card ι : ℂ)⁻¹ • (Mᴴ * M)ᵀ + c • (1 : Matrix ι ι ℂ) := by
    ext s t
    rw [dc_apply, hΛ s t]
    simp only [Matrix.add_apply, Matrix.smul_apply, transpose_apply, smul_eq_mul, one_apply, hc]
    split_ifs <;> ring
  rw [hdecomp]
  have hk0 : (0 : ℂ) ≤ (Fintype.card ι : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (by positivity)
  have hc0 : (0 : ℂ) ≤ c := by
    rw [hc]
    have ht := trace_psd_mul_nonneg ρ (1 - F * F) hρ h1FF
    rw [Matrix.trace_mul_comm] at ht
    have him : ((1 - F * F) * ρ).trace.im = 0 := by
      have hH : ((1 - F * F) * ρ).trace = star ((1 - F * F) * ρ).trace := by
        rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hρ.1.eq, h1FF.1.eq, Matrix.trace_mul_comm]
      have := congrArg Complex.im hH
      simp at this
      linarith
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    apply mul_nonneg (Complex.zero_le_real.mpr (by positivity))
    rw [Complex.nonneg_iff]
    exact ⟨ht, him.symm⟩
  exact ((posSemidef_conjTranspose_mul_self M).transpose.smul hk0).add (PosSemidef.one.smul hc0)

/-- `T_A := Σ_{s,t} A_st W_s* W_t`. -/
private def TW (W : ι → Matrix D D ℂ) (A : Matrix ι ι ℂ) : Matrix D D ℂ :=
  ∑ s, ∑ t, A s t • ((W s)ᴴ * W t)

/-- `L_v := Σ_s v_s W_s`. -/
private def LW (W : ι → Matrix D D ℂ) (v : ι → ℂ) : Matrix D D ℂ := ∑ s, v s • W s

private lemma key_identity [Nonempty ι] (W : ι → Matrix D D ℂ) (hW : ∀ s, (W s)ᴴ * W s = 1)
    (F ρ : Matrix D D ℂ)
    (hFh : F.IsHermitian) (h1FF : (1 - F * F).PosSemidef) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (ρ * (F * TW W (dampedChannel W F ρ - (Fintype.card ι : ℂ)⁻¹ • 1) * F)).trace =
      (Fintype.card ι : ℂ) * ∑ a, ∑ b,
        (((‖(dampedChannel W F ρ - (Fintype.card ι : ℂ)⁻¹ • 1) a b‖ ^ 2 : ℝ)) : ℂ) := by
  set σ := dampedChannel W F ρ with hσdef
  set Dm : Matrix ι ι ℂ := σ - (Fintype.card ι : ℂ)⁻¹ • 1 with hDdef
  have hN0 : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hσH : σ.IsHermitian := (dc_psd W F ρ hFh h1FF hρ).1
  have hDH : ∀ a b, Dm b a = star (Dm a b) := by
    intro a b
    have := congrFun (congrFun hσH b) a
    simp only [conjTranspose_apply] at this
    simp only [hDdef, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
    rw [← this]
    by_cases h : a = b
    · subst h; simp [Complex.conj_ofReal]
    · simp [h, Ne.symm h]
  have hDoff : ∀ a b, a ≠ b → (W a * F * ρ * F * (W b)ᴴ).trace = (Fintype.card ι : ℂ) * Dm a b := by
    intro a b hab
    have hσab : σ a b = (Fintype.card ι : ℂ)⁻¹ * (W a * F * ρ * F * (W b)ᴴ).trace := by
      rw [hσdef, dc_apply, if_neg hab, add_zero]
    have hDab : Dm a b = σ a b := by simp [hDdef, hab]
    rw [hDab, hσab]
    field_simp
  have hDdiag : ∀ a, Dm a a = 0 := by
    intro a
    simp only [hDdef, Matrix.sub_apply, Matrix.smul_apply, one_apply, if_true, smul_eq_mul, mul_one,
      hσdef, dc_diag W hW F ρ htr a, sub_self]
  unfold TW
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hab : a = b
  · subst hab
    rw [hDdiag]
    simp
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have e : (ρ * (F * ((W a)ᴴ * W b) * F)).trace = (W b * F * ρ * F * (W a)ᴴ).trace := by
      rw [Matrix.trace_mul_comm ρ, Matrix.trace_mul_comm (W b * F * ρ * F) (W a)ᴴ]
      rw [show (W a)ᴴ * (W b * F * ρ * F) = ((W a)ᴴ * W b * F * ρ) * F by
        simp only [mul_assoc], Matrix.trace_mul_comm _ F]
      simp only [mul_assoc]
    rw [e, hDoff b a (Ne.symm hab), hDH a b]
    rw [show (((‖Dm a b‖ ^ 2 : ℝ)) : ℂ) = Dm a b * star (Dm a b) by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; try push_cast; try ring]
    ring

private lemma trace_LW (W : ι → Matrix D D ℂ) (a b : ι → ℂ) (M : Matrix D D ℂ) :
    (LW W a * M * (LW W b)ᴴ).trace = ∑ s, ∑ t, a s * star (b t) * (W s * M * (W t)ᴴ).trace := by
  unfold LW
  rw [conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  ring

private lemma quad_form (W : ι → Matrix D D ℂ) (F ρ : Matrix D D ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ (dampedChannel W F ρ *ᵥ x) =
      (Fintype.card ι : ℂ)⁻¹ * (LW W (star x) * (F * ρ * F) * (LW W (star x))ᴴ).trace +
        (Fintype.card ι : ℂ)⁻¹ * ((1 - F * F) * ρ).trace * ∑ s, star (x s) * x s := by
  rw [trace_LW]
  simp only [dotProduct, mulVec, dc_apply, Pi.star_apply, star_star]
  have e : ∀ s, star (x s) * ∑ t, ((Fintype.card ι : ℂ)⁻¹ * (W s * F * ρ * F * (W t)ᴴ).trace +
      (if s = t then (Fintype.card ι : ℂ)⁻¹ * ((1 - F * F) * ρ).trace else 0)) * x t =
      (Fintype.card ι : ℂ)⁻¹ * ∑ t, star (x s) * x t * (W s * (F * ρ * F) * (W t)ᴴ).trace +
        (Fintype.card ι : ℂ)⁻¹ * ((1 - F * F) * ρ).trace * (star (x s) * x s) := by
    intro s
    rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [add_mul, mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [show W s * F * ρ * F * (W t)ᴴ = W s * (F * ρ * F) * (W t)ᴴ by simp only [mul_assoc]]
      ring
    · rw [Finset.sum_eq_single s]
      · simp; ring
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma quad_bound [Nonempty ι] (W : ι → Matrix D D ℂ) (F ρ : Matrix D D ℂ)
    (hFh : F.IsHermitian) (h1FF : (1 - F * F).PosSemidef) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (c : ℝ) (hc : 0 ≤ c) (hLF : ∀ v : ι → ℂ, ‖LW W v * F‖ ≤ vecNorm v * c) (y : ι → ℂ) :
    (star y ⬝ᵥ (dampedChannel W F ρ *ᵥ y)).re ≤ (c ^ 2 + 1) / Fintype.card ι * ∑ s, ‖y s‖ ^ 2 := by
  rw [quad_form]
  set Lm := LW W (star y) with hLm
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hN0 : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  have hny : vecNorm (star y) ^ 2 = ∑ s, ‖y s‖ ^ 2 := by
    unfold vecNorm; rw [Real.sq_sqrt (by positivity)]; simp
  have hT1 : (Lm * (F * ρ * F) * Lmᴴ).trace.re ≤ c ^ 2 * ∑ s, ‖y s‖ ^ 2 := by
    have e : (Lm * (F * ρ * F) * Lmᴴ).trace = (ρ * (F * (Lmᴴ * Lm) * F)).trace := by
      rw [Matrix.trace_mul_cycle, ← Matrix.trace_mul_comm]
      simp only [mul_assoc]
      rw [Matrix.trace_mul_comm]
      simp only [mul_assoc]
    rw [e]
    have hSA2 : IsSelfAdjoint (F * (Lmᴴ * Lm) * F) := by
      have h0 : IsSelfAdjoint (Lmᴴ * Lm) := by
        show star (Lmᴴ * Lm) = Lmᴴ * Lm
        rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
      have := IsSelfAdjoint.conjugate h0 F
      rw [show star F = F from hFh.eq] at this
      simpa [mul_assoc] using this
    refine (trace_le_norm ρ _ hρ htr hSA2).trans ?_
    have hC : ‖F * (Lmᴴ * Lm) * F‖ = ‖Lm * F‖ * ‖Lm * F‖ := by
      rw [← CStarRing.norm_star_mul_self, star_eq_conjTranspose, conjTranspose_mul, hFh.eq]
      simp only [mul_assoc]
    rw [hC]
    have hLF2 := hLF (star y)
    rw [← hLm] at hLF2
    have hnn : 0 ≤ ‖Lm * F‖ := norm_nonneg _
    calc ‖Lm * F‖ * ‖Lm * F‖ ≤ (vecNorm (star y) * c) * (vecNorm (star y) * c) :=
          mul_le_mul hLF2 hLF2 hnn (mul_nonneg (Real.sqrt_nonneg _) hc)
      _ = c ^ 2 * ∑ s, ‖y s‖ ^ 2 := by rw [← hny]; ring
  have hT2 : ((1 - F * F) * ρ).trace.re ≤ 1 := by
    have hFF : (F * F).PosSemidef := by
      have : F * F = Fᴴ * F := by rw [hFh.eq]
      rw [this]; exact posSemidef_conjTranspose_mul_self _
    have := trace_psd_mul_nonneg ρ (F * F) hρ hFF
    rw [Matrix.trace_mul_comm] at this
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htr, Complex.sub_re, Complex.one_re]
    linarith
  have hsy : ∑ s, star (y s) * y s = ((∑ s, ‖y s‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Complex.star_def, Complex.conj_mul']
  rw [hsy]
  set T1 := (Lm * (F * ρ * F) * Lmᴴ).trace with hT1def
  set T2 := ((1 - F * F) * ρ).trace with hT2def
  set sy := ∑ s, ‖y s‖ ^ 2 with hsydef
  have hNinv : ((Fintype.card ι : ℂ))⁻¹ = ((N⁻¹ : ℝ) : ℂ) := by rw [hNdef]; push_cast; rfl
  rw [hNinv, Complex.add_re, Complex.re_ofReal_mul, mul_assoc, Complex.re_ofReal_mul,
    Complex.re_mul_ofReal]
  have hsum0 : 0 ≤ sy := by positivity
  have hNi : 0 < N⁻¹ := inv_pos.mpr hN0
  have h1 : N⁻¹ * T1.re ≤ N⁻¹ * (c ^ 2 * sy) := mul_le_mul_of_nonneg_left hT1 hNi.le
  have h2 : N⁻¹ * (T2.re * sy) ≤ N⁻¹ * (1 * sy) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT2 hsum0) hNi.le
  have e2 : (c ^ 2 + 1) / N * sy = N⁻¹ * (c ^ 2 * sy) + N⁻¹ * (1 * sy) := by
    field_simp
    try ring
  rw [e2]
  linarith

private lemma eig_bound (σ : Matrix ι ι ℂ) (hσ : σ.PosSemidef) (c : ℝ) (hc : 0 ≤ c)
    (hq : ∀ y : ι → ℂ, (star y ⬝ᵥ (σ *ᵥ y)).re ≤ c * ∑ s, ‖y s‖ ^ 2) :
    (∀ i, hσ.1.eigenvalues i ≤ c) ∧ opNorm σ ≤ c := by
  have hlam : ∀ i, hσ.1.eigenvalues i ≤ c := by
    intro i
    rw [hσ.1.eigenvalues_eq]
    have hqi := hq (⇑(hσ.1.eigenvectorBasis i))
    have hn : ∑ s, ‖(⇑(hσ.1.eigenvectorBasis i)) s‖ ^ 2 = 1 := by
      have h1 := (hσ.1.eigenvectorBasis.orthonormal).1 i
      rw [EuclideanSpace.norm_eq] at h1
      have h2 := Real.sq_sqrt (show 0 ≤ ∑ s, ‖(hσ.1.eigenvectorBasis i) s‖ ^ 2 by positivity)
      rw [h1] at h2
      linarith
    rw [hn, mul_one] at hqi
    exact hqi
  refine ⟨hlam, ?_⟩
  unfold opNorm
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  have h0 : 0 ≤ σ := Matrix.nonneg_iff_posSemidef.mpr hσ
  rw [CStarAlgebra.norm_le_iff_le_algebraMap σ hc h0,
    le_algebraMap_iff_spectrum_le (ha := hσ.1), hσ.1.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact hlam i

end Channel

section Words

variable (k γ ℓ m : ℕ) [NeZero k]

/-- The per-copy group element `a_{j,α}^{ξ}` placed in coordinate `α`. -/
private def gP (p : Fin k × Fin γ × Bool) : Fin γ → SLmod k m :=
  Pi.mulSingle p.2.1 (aMod k m p.1 ^ sgn p.2.2)

/-- The group element `w_s ∈ G` of a tuple. -/
private def wT (s : Tup k γ ℓ) : GB k γ ℓ m := fun β => gP k γ m (s β)

private lemma list_prod_ofFn_single {M : Type*} [Monoid M] :
    ∀ {n : ℕ} (f : Fin n → M) (j : Fin n), (∀ i, i ≠ j → f i = 1) → (List.ofFn f).prod = f j
  | 0, _, j, _ => Fin.elim0 j
  | n + 1, f, j, h => by
    rw [List.ofFn_succ, List.prod_cons]
    induction j using Fin.cases with
    | zero =>
      have : (List.ofFn fun i : Fin n => f i.succ).prod = 1 := by
        apply List.prod_eq_one
        intro x hx
        rw [List.mem_ofFn] at hx
        obtain ⟨i, rfl⟩ := hx
        exact h i.succ (Fin.succ_ne_zero i)
      rw [this, mul_one]
    | succ j' =>
      rw [h 0 (Fin.succ_ne_zero j').symm, one_mul]
      exact list_prod_ofFn_single (fun i => f i.succ) j' (fun i hi => h i.succ (by
        intro he; exact hi (Fin.succ_injective _ he)))

private lemma wT_spec (s : Tup k γ ℓ) :
    (List.ofFn fun β : Fin ℓ => aB (m := m) (s β).1 (s β).2.1 β ^ sgn (s β).2.2).prod =
      wT k γ ℓ m s := by
  funext β'
  rw [Pi.list_prod_apply, List.map_ofFn]
  rw [list_prod_ofFn_single _ β' (fun i hi => by
    simp only [Function.comp, aB]
    rw [← Pi.mulSingle_zpow, Pi.mulSingle_eq_of_ne' hi])]
  simp only [Function.comp, aB, wT, gP]
  rw [← Pi.mulSingle_zpow, Pi.mulSingle_eq_same, ← Pi.mulSingle_zpow]

private lemma Wtup_eq (s : Tup k γ ℓ) : Wtup k γ ℓ m s = lamG (wT k γ ℓ m s) := by
  unfold Wtup
  rw [← wT_spec]
  have := map_list_prod (lamHom (Γ := GB k γ ℓ m))
    (List.ofFn fun β : Fin ℓ => aB (m := m) (s β).1 (s β).2.1 β ^ sgn (s β).2.2)
  rw [List.map_ofFn] at this
  exact this.symm

private lemma Wtup_unitary (s : Tup k γ ℓ) : (Wtup k γ ℓ m s)ᴴ * Wtup k γ ℓ m s = 1 := by
  rw [Wtup_eq, lamG_conjTranspose, lamG_mul, inv_mul_cancel, lamG_one]

private lemma Wtup_unitary' (s : Tup k γ ℓ) : Wtup k γ ℓ m s * (Wtup k γ ℓ m s)ᴴ = 1 := by
  rw [Wtup_eq, lamG_conjTranspose, lamG_mul, mul_inv_cancel, lamG_one]

private lemma Wtup_mem_unitary (s : Tup k γ ℓ) :
    Wtup k γ ℓ m s ∈ unitary (Matrix (GB k γ ℓ m) (GB k γ ℓ m) ℂ) :=
  Unitary.mem_iff.mpr ⟨Wtup_unitary k γ ℓ m s, Wtup_unitary' k γ ℓ m s⟩

private lemma Wtup_norm (s : Tup k γ ℓ) : ‖Wtup k γ ℓ m s‖ = 1 :=
  CStarRing.norm_of_mem_unitary (Wtup_mem_unitary k γ ℓ m s)

private lemma WW_norm_le (s t : Tup k γ ℓ) : ‖(Wtup k γ ℓ m s)ᴴ * Wtup k γ ℓ m t‖ ≤ 1 := by
  have h1 : (Wtup k γ ℓ m s)ᴴ * Wtup k γ ℓ m t ∈ unitary (Matrix (GB k γ ℓ m) (GB k γ ℓ m) ℂ) :=
    Submonoid.mul_mem _ (Unitary.star_mem (Wtup_mem_unitary k γ ℓ m s)) (Wtup_mem_unitary k γ ℓ m t)
  rw [CStarRing.norm_of_mem_unitary h1]

end Words

section NetFacts

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

private lemma ER_hermitian (a b : ι) : (ER a b).IsHermitian := by
  unfold ER IsHermitian
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_single, conjTranspose_single]
  simp only [star_one, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [add_comm]

private lemma EI_hermitian (a b : ι) : (EI a b).IsHermitian := by
  unfold EI IsHermitian
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_single, conjTranspose_single]
  simp only [star_one, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  rw [← neg_sub, smul_neg, ← neg_smul, neg_div, neg_neg]

private lemma Aq_hermitian (q : Pairs ι → ℤ × ℤ) : (Aq q).IsHermitian := by
  unfold Aq IsHermitian
  rw [conjTranspose_smul, conjTranspose_sum]
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, (ER_hermitian _ _).eq,
    (EI_hermitian _ _).eq]
  simp [star_intCast]

private lemma Aq_diag (q : Pairs ι → ℤ × ℤ) (i : ι) : Aq q i i = 0 := by
  unfold Aq
  rw [Matrix.smul_apply]
  convert smul_zero _
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero (fun p _ => ?_)
  have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, ER, EI, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
  by_cases h1 : p.1.1 = i
  · have h2 : ¬ p.1.2 = i := fun h => hne (h1.trans h.symm)
    simp [h1, h2]
  · simp [h1]

end NetFacts

section CStar

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

private lemma real_ineq (t : ℝ) (m : ℕ) (hm : 1 ≤ m) : |t| ≤ 1 + t ^ (2 * m) := by
  have h2 : 0 ≤ t ^ (2 * m) := by rw [pow_mul]; positivity
  by_cases ht : |t| ≤ 1
  · linarith
  · push Not at ht
    have h3 : t ^ 2 ≤ t ^ (2 * m) := by
      rw [pow_mul]
      have : 1 ≤ t ^ 2 := by nlinarith [abs_mul_abs_self t, sq_abs t]
      exact le_self_pow₀ this (by omega)
    have h4 : |t| ≤ t ^ 2 := by
      rw [← sq_abs]; nlinarith
    linarith

private lemma self_le_one_add_pow (S : Matrix n n ℂ) (hS : IsSelfAdjoint S) (m : ℕ) (hm : 1 ≤ m) :
    S ≤ 1 + S ^ (2 * m) ∧ -S ≤ 1 + S ^ (2 * m) := by
  have e1 : cfc (fun t : ℝ => (1 + t ^ (2 * m)) - t) S = 1 + S ^ (2 * m) - S := by
    rw [cfc_sub (fun t : ℝ => 1 + t ^ (2 * m)) (fun t : ℝ => t) S,
      cfc_add S (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t ^ (2 * m)), cfc_const_one ℝ S,
      cfc_pow (fun t : ℝ => t) (2 * m) S, cfc_id' ℝ S]
  have e2 : cfc (fun t : ℝ => (1 + t ^ (2 * m)) + t) S = 1 + S ^ (2 * m) + S := by
    rw [cfc_add S (fun t : ℝ => 1 + t ^ (2 * m)) (fun t : ℝ => t),
      cfc_add S (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t ^ (2 * m)), cfc_const_one ℝ S,
      cfc_pow (fun t : ℝ => t) (2 * m) S, cfc_id' ℝ S]
  have h1 : 0 ≤ cfc (fun t : ℝ => (1 + t ^ (2 * m)) - t) S :=
    cfc_nonneg (fun t _ => by have := real_ineq t m hm; have := le_abs_self t; linarith)
  have h2 : 0 ≤ cfc (fun t : ℝ => (1 + t ^ (2 * m)) + t) S :=
    cfc_nonneg (fun t _ => by have := real_ineq t m hm; have := neg_abs_le t; linarith)
  rw [e1] at h1
  rw [e2] at h2
  constructor
  · exact sub_nonneg.mp h1
  · rw [← sub_nonneg, sub_neg_eq_add]; exact h2

private lemma norm_le_of_bounds (X : Matrix n n ℂ) (hX : IsSelfAdjoint X) (c : ℝ)
    (h1 : X ≤ (c : ℂ) • 1) (h2 : -X ≤ (c : ℂ) • 1) : ‖X‖ ≤ c := by
  have e : ∀ r : ℝ, algebraMap ℝ (Matrix n n ℂ) r = (r : ℂ) • 1 := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one]
    rw [← Complex.coe_smul]
  have h1' : X ≤ algebraMap ℝ (Matrix n n ℂ) c := by rw [e]; exact h1
  have h2' : algebraMap ℝ (Matrix n n ℂ) (-c) ≤ X := by
    rw [e]; push_cast
    rw [neg_smul]; exact neg_le.mp h2
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum (a := X) hX with h | h
  · exact (le_algebraMap_iff_spectrum_le (ha := hX)).mp h1' _ h
  · have := (algebraMap_le_iff_le_spectrum (ha := hX)).mp h2' _ h
    linarith

/-- If `S` is self-adjoint and `S^{2m} ≤ R`, then `‖F S F‖ ≤ 1` for `F = (1 + R)⁻¹`. -/
private lemma FSF_le (R : Matrix n n ℂ) (hR : R.PosSemidef) (S : Matrix n n ℂ) (hS : IsSelfAdjoint S)
    (m : ℕ) (hm : 1 ≤ m) (hSR : S ^ (2 * m) ≤ R) : ‖(1 + R)⁻¹ * S * (1 + R)⁻¹‖ ≤ 1 := by
  set F := (1 + R)⁻¹ with hFdef
  obtain ⟨hS1, hS2⟩ := self_le_one_add_pow S hS m hm
  have hS1' : S ≤ 1 + R := hS1.trans (add_le_add le_rfl hSR)
  have hS2' : -S ≤ 1 + R := hS2.trans (add_le_add le_rfl hSR)
  have hFstar : star F = F := (gF_herm R hR).eq
  have hFRF : F * (1 + R) * F = F := by rw [hFdef, gF_mul R hR, one_mul]
  have hc1 := star_left_conjugate_le_conjugate hS1' F
  have hc2 := star_left_conjugate_le_conjugate hS2' F
  rw [hFstar, hFRF] at hc1 hc2
  have hF1 := gF_le_one R hR
  have hX : IsSelfAdjoint (F * S * F) := by
    have := IsSelfAdjoint.conjugate hS F
    rw [hFstar] at this
    simpa [mul_assoc] using this
  apply norm_le_of_bounds _ hX 1
  · simpa using hc1.trans hF1
  · have : -(F * S * F) = F * -S * F := by noncomm_ring
    rw [this]; simpa using hc2.trans hF1

end CStar

section FC

variable (k γ ℓ m h : ℕ) [NeZero k] (L B : ℝ)

private lemma TAB_herm (A : Matrix (Tup k γ ℓ) (Tup k γ ℓ) ℂ) (hA : A.IsHermitian) :
    (TAB k γ ℓ m A).IsHermitian := by
  unfold TAB IsHermitian
  rw [conjTranspose_sum]
  simp_rw [conjTranspose_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]
  congr 1
  have := congrFun (congrFun hA i) j
  simp only [conjTranspose_apply] at this
  rw [← this]

private lemma XA_herm (A : Matrix (Tup k γ ℓ) (Tup k γ ℓ) ℂ) (hA : A ∈ netSet (Tup k γ ℓ) h) :
    ((L : ℂ)⁻¹ • TAB k γ ℓ m A).IsHermitian := by
  unfold netSet at hA
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hA
  unfold IsHermitian
  rw [conjTranspose_smul, (TAB_herm k γ ℓ m _ (Aq_hermitian q)).eq]
  simp [Complex.conj_ofReal]

private lemma XV_herm (v : Tup k γ ℓ → ℂ) :
    ((B : ℂ)⁻¹ • ((LvB k γ ℓ m v)ᴴ * LvB k γ ℓ m v)).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp [Complex.conj_ofReal]

private lemma RB_psd : (RB k γ ℓ m h L B).PosSemidef := by
  unfold RB
  exact (Matrix.posSemidef_sum _ (fun A hA => pow_even_psd _ (XA_herm k γ ℓ m h L A hA) m)).add
    (Matrix.posSemidef_sum _ (fun v _ => pow_even_psd _ (XV_herm k γ ℓ m B v) m))

private lemma FTF_net (hL : 0 < L) (hm : 1 ≤ m) (A : Matrix (Tup k γ ℓ) (Tup k γ ℓ) ℂ)
    (hA : A ∈ netSet (Tup k γ ℓ) h) :
    ‖FB k γ ℓ m h L B * TAB k γ ℓ m A * FB k γ ℓ m h L B‖ ≤ L := by
  set S := (L : ℂ)⁻¹ • TAB k γ ℓ m A with hSdef
  have hSR : S ^ (2 * m) ≤ RB k γ ℓ m h L B := by
    rw [Matrix.le_iff, RB, ← Finset.add_sum_erase _ _ hA]
    rw [show S ^ (2 * m) + ∑ x ∈ (netSet (Tup k γ ℓ) h).erase A, ((L : ℂ)⁻¹ • TAB k γ ℓ m x) ^ (2 * m) +
      ∑ v ∈ Mnet (Tup k γ ℓ) h, ((B : ℂ)⁻¹ • ((LvB k γ ℓ m v)ᴴ * LvB k γ ℓ m v)) ^ (2 * m) - S ^ (2 * m) =
      ∑ x ∈ (netSet (Tup k γ ℓ) h).erase A, ((L : ℂ)⁻¹ • TAB k γ ℓ m x) ^ (2 * m) +
      ∑ v ∈ Mnet (Tup k γ ℓ) h, ((B : ℂ)⁻¹ • ((LvB k γ ℓ m v)ᴴ * LvB k γ ℓ m v)) ^ (2 * m) by abel]
    exact (Matrix.posSemidef_sum _ (fun x hx => pow_even_psd _
      (XA_herm k γ ℓ m h L x (Finset.mem_of_mem_erase hx)) m)).add
      (Matrix.posSemidef_sum _ (fun v _ => pow_even_psd _ (XV_herm k γ ℓ m B v) m))
  have hb := FSF_le _ (RB_psd k γ ℓ m h L B) S (XA_herm k γ ℓ m h L A hA) m hm hSR
  have hT : TAB k γ ℓ m A = (L : ℂ) • S := by
    rw [hSdef, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hL.ne'), one_smul]
  unfold FB
  rw [hT, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hL.le]
  calc L * ‖(1 + RB k γ ℓ m h L B)⁻¹ * S * (1 + RB k γ ℓ m h L B)⁻¹‖ ≤ L * 1 :=
        mul_le_mul_of_nonneg_left hb hL.le
    _ = L := mul_one L

private lemma FLLF_net (hB : 0 < B) (hm : 1 ≤ m) (v : Tup k γ ℓ → ℂ) (hv : v ∈ Mnet (Tup k γ ℓ) h) :
    ‖FB k γ ℓ m h L B * ((LvB k γ ℓ m v)ᴴ * LvB k γ ℓ m v) * FB k γ ℓ m h L B‖ ≤ B := by
  set S := (B : ℂ)⁻¹ • ((LvB k γ ℓ m v)ᴴ * LvB k γ ℓ m v) with hSdef
  have hSR : S ^ (2 * m) ≤ RB k γ ℓ m h L B := by
    rw [Matrix.le_iff, RB, ← Finset.add_sum_erase _ _ hv]
    rw [show ∑ A ∈ netSet (Tup k γ ℓ) h, ((L : ℂ)⁻¹ • TAB k γ ℓ m A) ^ (2 * m) + (S ^ (2 * m) +
      ∑ x ∈ (Mnet (Tup k γ ℓ) h).erase v, ((B : ℂ)⁻¹ • ((LvB k γ ℓ m x)ᴴ * LvB k γ ℓ m x)) ^ (2 * m)) -
      S ^ (2 * m) = ∑ A ∈ netSet (Tup k γ ℓ) h, ((L : ℂ)⁻¹ • TAB k γ ℓ m A) ^ (2 * m) +
      ∑ x ∈ (Mnet (Tup k γ ℓ) h).erase v, ((B : ℂ)⁻¹ • ((LvB k γ ℓ m x)ᴴ * LvB k γ ℓ m x)) ^ (2 * m) by abel]
    exact (Matrix.posSemidef_sum _ (fun A hA => pow_even_psd _ (XA_herm k γ ℓ m h L A hA) m)).add
      (Matrix.posSemidef_sum _ (fun x _ => pow_even_psd _ (XV_herm k γ ℓ m B x) m))
  have hb := FSF_le _ (RB_psd k γ ℓ m h L B) S (XV_herm k γ ℓ m B v) m hm hSR
  have hT : (LvB k γ ℓ m v)ᴴ * LvB k γ ℓ m v = (B : ℂ) • S := by
    rw [hSdef, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hB.ne'), one_smul]
  unfold FB
  rw [hT, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB.le]
  calc B * ‖(1 + RB k γ ℓ m h L B)⁻¹ * S * (1 + RB k γ ℓ m h L B)⁻¹‖ ≤ B * 1 :=
        mul_le_mul_of_nonneg_left hb hB.le
    _ = B := mul_one B

end FC

section Normalize

/-- Normalization is Lipschitz: `‖u/‖u‖ − w/‖w‖‖² ≤ 4‖u − w‖²/(‖u‖ + ‖w‖)²`. -/
private lemma normalize_bound {κ : Type*} [Fintype κ] (u w : κ → ℝ) (hu : 0 < ∑ i, u i ^ 2)
    (hw : 0 < ∑ i, w i ^ 2) :
    ∑ i, (u i / Real.sqrt (∑ j, u j ^ 2) - w i / Real.sqrt (∑ j, w j ^ 2)) ^ 2 ≤
      4 * (∑ i, (u i - w i) ^ 2) / (Real.sqrt (∑ j, u j ^ 2) + Real.sqrt (∑ j, w j ^ 2)) ^ 2 := by
  set a := Real.sqrt (∑ j, u j ^ 2) with ha
  set b := Real.sqrt (∑ j, w j ^ 2) with hb
  have ha0 : 0 < a := Real.sqrt_pos.mpr hu
  have hb0 : 0 < b := Real.sqrt_pos.mpr hw
  have ha2 : ∑ j, u j ^ 2 = a ^ 2 := (Real.sq_sqrt hu.le).symm
  have hb2 : ∑ j, w j ^ 2 = b ^ 2 := (Real.sq_sqrt hw.le).symm
  set c := ∑ j, u j * w j with hc
  have hcs : |c| ≤ a * b := by
    have hsq : c ^ 2 ≤ (∑ j, u j ^ 2) * (∑ j, w j ^ 2) := by
      rw [hc]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    rw [ha2, hb2] at hsq
    have hab0 : 0 ≤ a * b := by positivity
    apply abs_le_of_sq_le_sq' _ hab0 |>.elim (fun h1 h2 => abs_le.mpr ⟨h1, h2⟩)
    nlinarith
  have hL : ∑ i, (u i / a - w i / b) ^ 2 = 2 - 2 * c / (a * b) := by
    have e : ∀ i, (u i / a - w i / b) ^ 2 = u i ^ 2 / a ^ 2 + w i ^ 2 / b ^ 2 - 2 * (u i * w i) / (a * b) := by
      intro i; field_simp; ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
      ← Finset.sum_div, ← Finset.mul_sum, ha2, hb2, ← hc]
    field_simp
    ring
  have hd : ∑ i, (u i - w i) ^ 2 = a ^ 2 + b ^ 2 - 2 * c := by
    have e : ∀ i, (u i - w i) ^ 2 = u i ^ 2 + w i ^ 2 - 2 * (u i * w i) := by intro i; ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ha2, hb2, ← hc]
  rw [hL, hd]
  have hab : 0 < a + b := by linarith
  rw [le_div_iff₀ (by positivity)]
  have hc1 : -(a * b) ≤ c := by have := neg_abs_le c; linarith
  have hc2 : c ≤ a * b := le_trans (le_abs_self c) hcs
  have key : (2 - 2 * c / (a * b)) * (a + b) ^ 2 = 2 * ((a * b - c) * (a + b) ^ 2) / (a * b) := by
    field_simp
  rw [key, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hc2) (sq_nonneg (a - b)), mul_nonneg (sub_nonneg.mpr hc1) (sq_nonneg (a - b))]

private lemma round_bound (t : ℝ) (hh : ℕ) (ht : |t| ≤ hh) :
    -(hh : ℤ) ≤ round t ∧ round t ≤ hh := by
  have h1 := abs_sub_round t
  rw [abs_le] at ht h1
  constructor
  · have : (-(hh : ℝ)) - 1 / 2 ≤ (round t : ℝ) := by linarith
    have h2 : (-(hh : ℤ) : ℝ) - 1 < (round t : ℝ) := by push_cast; linarith
    have h3 : -(hh : ℤ) - 1 < round t := by exact_mod_cast h2
    omega
  · have h2 : (round t : ℝ) < (hh : ℝ) + 1 := by linarith
    have h3 : round t < (hh : ℤ) + 1 := by exact_mod_cast h2
    omega

private lemma round_err_sq (t : ℝ) : (t - round t) ^ 2 ≤ 1 / 4 := by
  have h1 := abs_sub_round t
  have : |t - round t| ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at this
  linarith

end Normalize

section Nets

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

private lemma card_pairs : 2 * Fintype.card (Pairs ι) + Fintype.card ι = Fintype.card ι ^ 2 := by
  classical
  have h1 : Fintype.card (Pairs ι) = (Finset.univ.filter (fun p : ι × ι => p.1 < p.2)).card := by
    rw [Fintype.card_subtype]
  have h2 : (Finset.univ.filter (fun p : ι × ι => p.2 < p.1)).card =
      (Finset.univ.filter (fun p : ι × ι => p.1 < p.2)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) (fun p hp => by simpa using hp)
      (fun p _ q _ h => by simpa [Prod.ext_iff, and_comm] using h) (fun p hp => ⟨(p.2, p.1), by simpa using hp, rfl⟩)
  have h3 : (Finset.univ.filter (fun p : ι × ι => p.1 = p.2)).card = Fintype.card ι := by
    rw [show (Finset.univ.filter (fun p : ι × ι => p.1 = p.2)) = Finset.univ.image (fun a => (a, a)) by
      ext p; simp [Prod.ext_iff, eq_comm]]
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.fst h), Finset.card_univ]
  have h4 : (Finset.univ : Finset (ι × ι)).card =
      (Finset.univ.filter (fun p : ι × ι => p.1 < p.2)).card +
        (Finset.univ.filter (fun p : ι × ι => p.2 < p.1)).card +
          (Finset.univ.filter (fun p : ι × ι => p.1 = p.2)).card := by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_trichotomy p.1 p.2 with h | h | h <;> simp [h]
    · rw [Finset.disjoint_left]; intro p hp hq
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      rcases hp with hp | hp <;> [exact absurd hq (ne_of_lt hp); exact absurd hq.symm (ne_of_lt hp)]
    · rw [Finset.disjoint_left]; intro p hp hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      exact absurd hq (lt_asymm hp)
  rw [Finset.card_univ, Fintype.card_prod] at h4
  rw [h1, sq, h4, h2, h3]
  ring

private lemma hs_sq_herm (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (hd : ∀ i, M i i = 0) :
    ∑ a, ∑ b, ‖M a b‖ ^ 2 = 2 * ∑ p : Pairs ι, ‖M p.1.1 p.1.2‖ ^ 2 := by
  classical
  rw [← Fintype.sum_prod_type' (fun a b => ‖M a b‖ ^ 2)]
  have hsplit : ∑ x : ι × ι, ‖M x.1 x.2‖ ^ 2 =
      ∑ x ∈ Finset.univ.filter (fun p : ι × ι => p.1 < p.2), ‖M x.1 x.2‖ ^ 2 +
      ∑ x ∈ Finset.univ.filter (fun p : ι × ι => ¬ p.1 < p.2), ‖M x.1 x.2‖ ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hlow : ∑ x ∈ Finset.univ.filter (fun p : ι × ι => ¬ p.1 < p.2), ‖M x.1 x.2‖ ^ 2 =
      ∑ x ∈ Finset.univ.filter (fun p : ι × ι => p.1 < p.2), ‖M x.1 x.2‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun p : ι × ι => ¬ p.1 < p.2))
      (fun p => p.1 = p.2)]
    have hz : ∑ x ∈ (Finset.univ.filter (fun p : ι × ι => ¬ p.1 < p.2)).filter (fun p => p.1 = p.2),
        ‖M x.1 x.2‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      simp only [Finset.mem_filter] at hx
      rw [hx.2, hd]; simp
    rw [hz, zero_add]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp ⊢
      exact lt_of_le_of_ne hp.1 (Ne.symm hp.2)
    · intro p _ q _ h; simpa [Prod.ext_iff, and_comm] using h
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp ⊢
      exact ⟨hp.le, ne_of_gt hp⟩
    · intro p _
      have := congrFun (congrFun hM p.2) p.1
      simp only [conjTranspose_apply] at this
      simp only
      rw [← this, norm_star]
  rw [hsplit, hlow, ← two_mul]
  congr 1
  rw [Finset.sum_subtype (Finset.univ.filter (fun p : ι × ι => p.1 < p.2)) (p := fun p => p.1 < p.2)
    (fun p => by simp)]

private lemma Aq_entry (q : Pairs ι → ℤ × ℤ) (p : Pairs ι) :
    Aq q p.1.1 p.1.2 = (((Real.sqrt (∑ p', (((q p').1 : ℝ) ^ 2 + ((q p').2 : ℝ) ^ 2)) : ℝ) : ℂ))⁻¹ *
      ((((q p).1 : ℂ) + ((q p).2 : ℂ) * Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)) := by
  unfold Aq
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  congr 1
  rw [Finset.sum_eq_single p]
  · have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    simp only [Matrix.add_apply, Matrix.smul_apply, ER, EI, Matrix.sub_apply, Matrix.single_apply,
      smul_eq_mul]
    simp [hne, Ne.symm hne]
    ring
  · intro p' _ hp'
    have hp'ne : ¬ (p'.1.1 = p.1.1 ∧ p'.1.2 = p.1.2) := by
      intro h; exact hp' (Subtype.ext (Prod.ext h.1 h.2))
    have hp'ne2 : ¬ (p'.1.2 = p.1.1 ∧ p'.1.1 = p.1.2) := by
      intro h
      have h1 := p'.2
      have h2 := p.2
      rw [h.1, h.2] at h1
      exact lt_asymm h1 h2
    simp only [Matrix.add_apply, Matrix.smul_apply, ER, EI, Matrix.sub_apply, Matrix.single_apply,
      smul_eq_mul]
    rw [if_neg hp'ne, if_neg hp'ne2]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma net_SF (h : ℕ)
    (hh : Real.sqrt ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) : ℝ) < (h : ℝ))
    (A : Matrix ι ι ℂ) (hA : InSF A) :
    ∃ q ∈ qBox ι h, hsNorm (A - Aq q) ≤
      Real.sqrt ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) : ℝ) / h := by
  classical
  obtain ⟨hAH, hAn, hAd⟩ := hA
  set r : ℝ := ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hh0 : (0 : ℝ) < h := lt_of_le_of_lt (Real.sqrt_nonneg _) hh
  have hrh : r < (h : ℝ) ^ 2 := by
    have := Real.sq_sqrt hr0
    nlinarith [Real.sqrt_nonneg r]
  set x : Pairs ι → ℝ := fun p => Real.sqrt 2 * (A p.1.1 p.1.2).re with hx
  set y : Pairs ι → ℝ := fun p => Real.sqrt 2 * (A p.1.1 p.1.2).im with hy
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2pos : 0 < Real.sqrt 2 := by positivity
  have hxy : ∀ p, x p ^ 2 + y p ^ 2 = 2 * ‖A p.1.1 p.1.2‖ ^ 2 := by
    intro p
    simp only [hx, hy, mul_pow, hs2, norm_sq_re_im]
    ring
  have hsum : ∑ p, (x p ^ 2 + y p ^ 2) = 1 := by
    simp_rw [hxy]
    rw [← Finset.mul_sum, ← hs_sq_herm A hAH hAd]
    have := hAn
    unfold hsNorm at this
    have h1 : ∑ i, ∑ j, ‖A i j‖ ^ 2 = 1 := by
      have h2 := Real.sq_sqrt (show 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 by positivity)
      rw [this] at h2; linarith
    exact h1
  have hxle : ∀ p, |x p| ≤ 1 := by
    intro p
    have : x p ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun p => x p ^ 2 + y p ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ p)
      rw [hsum] at this; nlinarith [sq_nonneg (y p)]
    rw [← sq_le_one_iff_abs_le_one]; exact this
  have hyle : ∀ p, |y p| ≤ 1 := by
    intro p
    have : y p ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun p => x p ^ 2 + y p ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ p)
      rw [hsum] at this; nlinarith [sq_nonneg (x p)]
    rw [← sq_le_one_iff_abs_le_one]; exact this
  set q : Pairs ι → ℤ × ℤ := fun p => (round ((h : ℝ) * x p), round ((h : ℝ) * y p)) with hq
  have hbx : ∀ p, |(h : ℝ) * x p| ≤ h := by
    intro p; rw [abs_mul, abs_of_pos hh0]; nlinarith [hxle p, abs_nonneg (x p)]
  have hby : ∀ p, |(h : ℝ) * y p| ≤ h := by
    intro p; rw [abs_mul, abs_of_pos hh0]; nlinarith [hyle p, abs_nonneg (y p)]
  -- coordinates
  set u : Pairs ι × Bool → ℝ := fun c => if c.2 then (h : ℝ) * x c.1 else (h : ℝ) * y c.1 with hu
  set w : Pairs ι × Bool → ℝ := fun c => if c.2 then ((q c.1).1 : ℝ) else ((q c.1).2 : ℝ) with hw
  have hsplit : ∀ f : Pairs ι × Bool → ℝ, ∑ c, f c = ∑ p, (f (p, true) + f (p, false)) := by
    intro f
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Fintype.sum_bool]
  have hu2 : ∑ c, u c ^ 2 = (h : ℝ) ^ 2 := by
    rw [hsplit]
    simp only [hu, if_true, Bool.false_eq_true, if_false, mul_pow]
    calc ∑ p, ((h : ℝ) ^ 2 * x p ^ 2 + (h : ℝ) ^ 2 * y p ^ 2) = (h : ℝ) ^ 2 * ∑ p, (x p ^ 2 + y p ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun p _ => ?_); ring
      _ = (h : ℝ) ^ 2 := by rw [hsum, mul_one]
  have hcard : (Fintype.card (Pairs ι × Bool) : ℝ) = r := by
    rw [Fintype.card_prod, Fintype.card_bool, hr]
    have := card_pairs (ι := ι)
    have h2 : Fintype.card (Pairs ι) * 2 = Fintype.card ι * (Fintype.card ι - 1) := by
      rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
      · rw [h0] at this ⊢; simp at this ⊢; omega
      · have : Fintype.card ι * (Fintype.card ι - 1) = Fintype.card ι ^ 2 - Fintype.card ι := by
          rw [Nat.mul_sub, mul_one, sq]
        omega
    exact_mod_cast h2
  have hdist : ∑ c, (u c - w c) ^ 2 ≤ r / 4 := by
    calc ∑ c, (u c - w c) ^ 2 ≤ ∑ _c : Pairs ι × Bool, (1 / 4 : ℝ) := by
          refine Finset.sum_le_sum (fun c _ => ?_)
          simp only [hu, hw, hq]
          split_ifs
          · exact round_err_sq _
          · exact round_err_sq _
      _ = r / 4 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
  have hq0 : q ≠ 0 := by
    intro hq0
    have hw0 : ∀ c, w c = 0 := by
      intro c
      have := congrFun hq0 c.1
      simp only [hw]
      split_ifs <;> simp [this]
    have : ∑ c, (u c - w c) ^ 2 = (h : ℝ) ^ 2 := by simp_rw [hw0, sub_zero]; exact hu2
    linarith
  have hqbox : q ∈ qBox ι h := by
    unfold qBox
    rw [Finset.mem_erase]
    refine ⟨hq0, ?_⟩
    rw [Fintype.mem_piFinset]
    intro p
    simp only [Finset.mem_product, Finset.mem_Icc, hq]
    exact ⟨round_bound _ h (hbx p), round_bound _ h (hby p)⟩
  have hw2pos : 0 < ∑ c, w c ^ 2 := by
    obtain ⟨p, hp⟩ : ∃ p, q p ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hq0 (funext hcon)
    have hpos : 0 < w (p, true) ^ 2 + w (p, false) ^ 2 := by
      simp only [hw, if_true, Bool.false_eq_true, if_false]
      by_contra hle
      push Not at hle
      have h1 : ((q p).1 : ℝ) = 0 := by nlinarith [sq_nonneg ((q p).1 : ℝ), sq_nonneg ((q p).2 : ℝ)]
      have h2 : ((q p).2 : ℝ) = 0 := by nlinarith [sq_nonneg ((q p).1 : ℝ), sq_nonneg ((q p).2 : ℝ)]
      exact hp (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))
    rw [hsplit]
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun p => w (p, true) ^ 2 + w (p, false) ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ p))
  have hnb := normalize_bound u w (by rw [hu2]; positivity) hw2pos
  rw [hu2, Real.sqrt_sq hh0.le] at hnb
  set Q := Real.sqrt (∑ j, w j ^ 2) with hQ
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  have hbound : ∑ c, (u c / h - w c / Q) ^ 2 ≤ r / (h : ℝ) ^ 2 := by
    refine hnb.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (h : ℝ) ^ 2 ≤ ((h : ℝ) + Q) ^ 2 := by nlinarith
    nlinarith
  refine ⟨q, hqbox, ?_⟩
  -- compute hsNorm (A - Aq q)
  have hQeq : Q = Real.sqrt (∑ p', (((q p').1 : ℝ) ^ 2 + ((q p').2 : ℝ) ^ 2)) := by
    rw [hQ, hsplit]
    simp only [hw, if_true, Bool.false_eq_true, if_false]
  have hBH : (A - Aq q).IsHermitian := hAH.sub (Aq_hermitian q)
  have hBd : ∀ i, (A - Aq q) i i = 0 := by intro i; rw [Matrix.sub_apply, hAd i, Aq_diag q i, sub_zero]
  have hQne : Q ≠ 0 := by
    intro h0
    rw [hQ, Real.sqrt_eq_zero (by positivity)] at h0
    linarith
  have hentry : ∀ p : Pairs ι, ‖(A - Aq q) p.1.1 p.1.2‖ ^ 2 =
      ((u (p, true) / h - w (p, true) / Q) ^ 2 + (u (p, false) / h - w (p, false) / Q) ^ 2) / 2 := by
    intro p
    have hcz : ((Q : ℂ))⁻¹ * ((((q p).1 : ℂ) + ((q p).2 : ℂ) * Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)) =
        ((((q p).1 : ℝ) / (Q * Real.sqrt 2) : ℝ) : ℂ) + ((((q p).2 : ℝ) / (Q * Real.sqrt 2) : ℝ) : ℂ) * Complex.I := by
      have h1 : ((Q : ℂ)) ≠ 0 := by exact_mod_cast hQne
      have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs2pos.ne'
      push_cast
      field_simp
    rw [Matrix.sub_apply, Aq_entry, ← hQeq, hcz, norm_sq_re_im]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, sub_zero, zero_add, add_zero]
    simp only [hu, hw, if_true, Bool.false_eq_true, if_false, hx, hy]
    have hh0' : (h : ℝ) ≠ 0 := hh0.ne'
    have hs2' : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    rw [hs2]
    ring
  have hHS : hsNorm (A - Aq q) ^ 2 = ∑ c, (u c / h - w c / Q) ^ 2 := by
    unfold hsNorm
    rw [Real.sq_sqrt (by positivity), hs_sq_herm _ hBH hBd, hsplit]
    simp_rw [hentry]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    ring
  have hfin : hsNorm (A - Aq q) ^ 2 ≤ (Real.sqrt r / h) ^ 2 := by
    rw [hHS, div_pow, Real.sq_sqrt hr0]; exact hbound
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) (by norm_num)).mp hfin

private lemma net_M [DecidableEq ι] (h : ℕ) (hN2 : 2 ≤ Fintype.card ι)
    (hh : Real.sqrt ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) : ℝ) < (h : ℝ))
    (v : ι → ℂ) (hv : vecNorm v = 1) :
    ∃ w ∈ Mnet ι h, vecNorm (v - w) ≤
      Real.sqrt ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) : ℝ) / h := by
  classical
  set N := Fintype.card ι with hNdef
  set r : ℝ := ((N * (N - 1) : ℕ) : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hh0 : (0 : ℝ) < h := lt_of_le_of_lt (Real.sqrt_nonneg _) hh
  have hrh : r < (h : ℝ) ^ 2 := by
    have := Real.sq_sqrt hr0
    nlinarith [Real.sqrt_nonneg r]
  have hNr : (N : ℝ) ≤ r := by
    rw [hr]; push_cast [Nat.cast_sub (show 1 ≤ N by omega)]
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    nlinarith
  have hv1 : ∑ s, ‖v s‖ ^ 2 = 1 := by
    have := hv; unfold vecNorm at this
    have h2 := Real.sq_sqrt (show 0 ≤ ∑ s, ‖v s‖ ^ 2 by positivity)
    rw [this] at h2; linarith
  have hvle : ∀ s, ‖v s‖ ≤ 1 := by
    intro s
    have : ‖v s‖ ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun s => ‖v s‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ s)
      rw [hv1] at this; exact this
    nlinarith [norm_nonneg (v s)]
  set z : ι → ℤ × ℤ := fun s => (round ((h : ℝ) * (v s).re), round ((h : ℝ) * (v s).im)) with hz
  have hbx : ∀ s, |(h : ℝ) * (v s).re| ≤ h := by
    intro s; rw [abs_mul, abs_of_pos hh0]
    have := Complex.abs_re_le_norm (v s); nlinarith [hvle s, abs_nonneg (v s).re]
  have hby : ∀ s, |(h : ℝ) * (v s).im| ≤ h := by
    intro s; rw [abs_mul, abs_of_pos hh0]
    have := Complex.abs_im_le_norm (v s); nlinarith [hvle s, abs_nonneg (v s).im]
  set u : ι × Bool → ℝ := fun c => if c.2 then (h : ℝ) * (v c.1).re else (h : ℝ) * (v c.1).im with hu
  set w : ι × Bool → ℝ := fun c => if c.2 then ((z c.1).1 : ℝ) else ((z c.1).2 : ℝ) with hw
  have hsplit : ∀ f : ι × Bool → ℝ, ∑ c, f c = ∑ s, (f (s, true) + f (s, false)) := by
    intro f
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Fintype.sum_bool]
  have hu2 : ∑ c, u c ^ 2 = (h : ℝ) ^ 2 := by
    rw [hsplit]
    simp only [hu, if_true, Bool.false_eq_true, if_false, mul_pow]
    calc ∑ s, ((h : ℝ) ^ 2 * (v s).re ^ 2 + (h : ℝ) ^ 2 * (v s).im ^ 2) = (h : ℝ) ^ 2 * ∑ s, ‖v s‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun s _ => ?_); rw [norm_sq_re_im]; ring
      _ = (h : ℝ) ^ 2 := by rw [hv1, mul_one]
  have hdist : ∑ c, (u c - w c) ^ 2 ≤ N / 2 := by
    calc ∑ c, (u c - w c) ^ 2 ≤ ∑ _c : ι × Bool, (1 / 4 : ℝ) := by
          refine Finset.sum_le_sum (fun c _ => ?_)
          simp only [hu, hw, hz]
          split_ifs
          · exact round_err_sq _
          · exact round_err_sq _
      _ = N / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
          push_cast; ring
  have hz0 : z ≠ 0 := by
    intro hz0
    have hw0 : ∀ c, w c = 0 := by
      intro c
      have := congrFun hz0 c.1
      simp only [hw]
      split_ifs <;> simp [this]
    have : ∑ c, (u c - w c) ^ 2 = (h : ℝ) ^ 2 := by simp_rw [hw0, sub_zero]; exact hu2
    have : (N : ℝ) / 2 < (h : ℝ) ^ 2 := by linarith
    linarith
  have hzbox : z ∈ zBox ι h := by
    unfold zBox
    rw [Finset.mem_erase]
    refine ⟨hz0, ?_⟩
    rw [Fintype.mem_piFinset]
    intro s
    simp only [Finset.mem_product, Finset.mem_Icc, hz]
    exact ⟨round_bound _ h (hbx s), round_bound _ h (hby s)⟩
  have hw2pos : 0 < ∑ c, w c ^ 2 := by
    obtain ⟨s, hs⟩ : ∃ s, z s ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hz0 (funext hcon)
    have hpos : 0 < w (s, true) ^ 2 + w (s, false) ^ 2 := by
      simp only [hw, if_true, Bool.false_eq_true, if_false]
      by_contra hle
      push Not at hle
      have h1 : ((z s).1 : ℝ) = 0 := by nlinarith [sq_nonneg ((z s).1 : ℝ), sq_nonneg ((z s).2 : ℝ)]
      have h2 : ((z s).2 : ℝ) = 0 := by nlinarith [sq_nonneg ((z s).1 : ℝ), sq_nonneg ((z s).2 : ℝ)]
      exact hs (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))
    rw [hsplit]
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun s => w (s, true) ^ 2 + w (s, false) ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ s))
  have hnb := normalize_bound u w (by rw [hu2]; positivity) hw2pos
  rw [hu2, Real.sqrt_sq hh0.le] at hnb
  set Q := Real.sqrt (∑ j, w j ^ 2) with hQ
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  have hQne : Q ≠ 0 := by
    intro h0
    rw [hQ, Real.sqrt_eq_zero (by positivity)] at h0
    linarith
  have hQ2 : Q ^ 2 = ∑ j, w j ^ 2 := Real.sq_sqrt (by positivity)
  -- Q ≥ h - d
  set d2 := ∑ c, (u c - w c) ^ 2 with hd2
  have hQlow : ((h : ℝ) - Q) ^ 2 ≤ d2 := by
    have hcs : (∑ c, u c * w c) ^ 2 ≤ (∑ c, u c ^ 2) * (∑ c, w c ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    rw [hu2, ← hQ2] at hcs
    have hcs' : ∑ c, u c * w c ≤ (h : ℝ) * Q := by
      have := abs_le_of_sq_le_sq' (show (∑ c, u c * w c) ^ 2 ≤ ((h : ℝ) * Q) ^ 2 by rw [mul_pow]; exact hcs)
        (by positivity)
      exact this.2
    have e : d2 = ∑ c, u c ^ 2 + ∑ c, w c ^ 2 - 2 * ∑ c, u c * w c := by
      rw [hd2]
      have : ∀ c, (u c - w c) ^ 2 = u c ^ 2 + w c ^ 2 - 2 * (u c * w c) := by intro c; ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [e, hu2, ← hQ2]
    nlinarith
  have hbound : ∑ c, (u c / h - w c / Q) ^ 2 ≤ r / (h : ℝ) ^ 2 := by
    refine hnb.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rcases Nat.lt_or_ge N 3 with hN3 | hN3
    · -- N = 2
      have hN : N = 2 := by omega
      have hr2 : r = 2 := by rw [hr, hN]; norm_num
      have hd1 : d2 ≤ 1 := by
        have : (N : ℝ) = 2 := by exact_mod_cast hN
        rw [this] at hdist; linarith
      have hh2 : (2 : ℝ) ≤ h := by
        have : (1 : ℝ) < h := by nlinarith
        have : 1 < h := by exact_mod_cast this
        exact_mod_cast this
      have hQ' : (h : ℝ) - 1 ≤ Q := by
        have hd2nn : 0 ≤ d2 := by positivity
        nlinarith [sq_nonneg ((h : ℝ) - Q - 1)]
      rw [hr2]
      nlinarith
    · have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      have h4 : 4 * d2 ≤ r := by
        have : (2 : ℝ) * N ≤ r := by
          rw [hr]; push_cast [Nat.cast_sub (show 1 ≤ N by omega)]; nlinarith
        linarith
      have : (h : ℝ) ^ 2 ≤ ((h : ℝ) + Q) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (h : ℝ)]
  -- the net point
  set wv : ι → ℂ := ((vecNorm (zVec z) : ℝ) : ℂ)⁻¹ • zVec z with hwv
  have hmem : wv ∈ Mnet ι h := by
    unfold Mnet
    exact Finset.mem_image.mpr ⟨z, hzbox, rfl⟩
  refine ⟨wv, hmem, ?_⟩
  have hQeq : vecNorm (zVec z) = Q := by
    unfold vecNorm
    rw [hQ, hsplit]
    congr 1
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [hw, if_true, Bool.false_eq_true, if_false, zVec, norm_sq_re_im, Complex.add_re,
      Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    ring
  have hentry : ∀ s, ‖(v - wv) s‖ ^ 2 = (u (s, true) / h - w (s, true) / Q) ^ 2 +
      (u (s, false) / h - w (s, false) / Q) ^ 2 := by
    intro s
    rw [Pi.sub_apply, hwv, Pi.smul_apply, hQeq, norm_sq_re_im]
    simp only [hu, hw, if_true, Bool.false_eq_true, if_false, zVec, smul_eq_mul, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
      Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.normSq_ofReal]
    have hh0' : (h : ℝ) ≠ 0 := hh0.ne'
    field_simp
    ring
  have hfin : vecNorm (v - wv) ^ 2 ≤ (Real.sqrt r / h) ^ 2 := by
    unfold vecNorm
    rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt hr0]
    simp_rw [hentry]
    rw [← hsplit (fun c => (u c / h - w c / Q) ^ 2)]
    exact hbound
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) (by norm_num)).mp hfin

end Nets

section Sup

variable (k γ ℓ m h : ℕ) [NeZero k] (L B : ℝ)

private lemma hsNorm_smul' {ι : Type*} [Fintype ι] (c : ℝ) (hc : 0 ≤ c) (A : Matrix ι ι ℂ) :
    hsNorm ((c : ℂ) • A) = c * hsNorm A := by
  unfold hsNorm
  have : ∀ i j, ‖((c : ℂ) • A) i j‖ ^ 2 = c ^ 2 * ‖A i j‖ ^ 2 := by
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, mul_pow]
  simp_rw [this, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma hsNorm_eq_zero' {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (h0 : hsNorm A = 0) : A = 0 := by
  unfold hsNorm at h0
  have h1 : ∑ i, ∑ j, ‖A i j‖ ^ 2 = 0 := by
    have hnn : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by positivity
    rwa [Real.sqrt_eq_zero hnn] at h0
  ext i j
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h1 i (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp h2 j (Finset.mem_univ _)
  simpa using h3

private lemma entry_le_hs' {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ hsNorm A := by
  unfold hsNorm
  apply Real.le_sqrt_of_sq_le
  calc ‖A i j‖ ^ 2 ≤ ∑ j', ‖A i j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun j' => ‖A i j'‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', ‖A i' j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun i' => ∑ j', ‖A i' j'‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ i)

private lemma TAB_sub (A A' : Matrix (Tup k γ ℓ) (Tup k γ ℓ) ℂ) :
    TAB k γ ℓ m (A - A') = TAB k γ ℓ m A - TAB k γ ℓ m A' := by
  unfold TAB
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.sub_apply, sub_smul]

private lemma TAB_smul (c : ℂ) (A : Matrix (Tup k γ ℓ) (Tup k γ ℓ) ℂ) :
    TAB k γ ℓ m (c • A) = c • TAB k γ ℓ m A := by
  unfold TAB
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, mul_smul]

private lemma TAB_norm_le (A : Matrix (Tup k γ ℓ) (Tup k γ ℓ) ℂ) :
    ‖TAB k γ ℓ m A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  unfold TAB
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  rw [norm_smul]
  calc ‖A i j‖ * ‖(Wtup k γ ℓ m i)ᴴ * Wtup k γ ℓ m j‖ ≤ ‖A i j‖ * 1 :=
        mul_le_mul_of_nonneg_left (WW_norm_le k γ ℓ m i j) (norm_nonneg _)
    _ = ‖A i j‖ := mul_one _

private lemma LvB_sub (v v' : Tup k γ ℓ → ℂ) : LvB k γ ℓ m (v - v') = LvB k γ ℓ m v - LvB k γ ℓ m v' := by
  unfold LvB
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Pi.sub_apply, sub_smul]

private lemma LvB_smul (c : ℂ) (v : Tup k γ ℓ → ℂ) : LvB k γ ℓ m (c • v) = c • LvB k γ ℓ m v := by
  unfold LvB
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, mul_smul]

private lemma LvB_norm_le (v : Tup k γ ℓ → ℂ) : ‖LvB k γ ℓ m v‖ ≤ ∑ s, ‖v s‖ := by
  unfold LvB
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
  rw [norm_smul, Wtup_norm, mul_one]

private lemma card_Tup : Fintype.card (Tup k γ ℓ) = Npar k γ ℓ := by
  show Fintype.card (Fin ℓ → Fin k × Fin γ × Bool) = _
  rw [Fintype.card_fun]
  simp [Npar, Kpar, Fintype.card_prod]
  ring

private lemma eps_nonneg : 0 ≤ epsB k γ ℓ h := by unfold epsB; positivity

private lemma eps_lt (hh : Real.sqrt (rB k γ ℓ : ℝ) < (h : ℝ)) : epsB k γ ℓ h < 1 := by
  unfold epsB
  have hh0 : (0 : ℝ) < h := lt_of_le_of_lt (Real.sqrt_nonneg _) hh
  rw [div_lt_one hh0]; exact hh

private lemma rB_eq : ((Fintype.card (Tup k γ ℓ) * (Fintype.card (Tup k γ ℓ) - 1) : ℕ) : ℝ) = (rB k γ ℓ : ℝ) := by
  rw [card_Tup]; rfl

private def Sset1 : Set ℝ :=
  {x | ∃ A : Matrix (Tup k γ ℓ) (Tup k γ ℓ) ℂ, InSF A ∧
    x = ‖FB k γ ℓ m h L B * TAB k γ ℓ m A * FB k γ ℓ m h L B‖}

private def Sset2 : Set ℝ :=
  {x | ∃ v : Tup k γ ℓ → ℂ, vecNorm v = 1 ∧ x = ‖LvB k γ ℓ m v * FB k γ ℓ m h L B‖}

private lemma FB_norm : ‖FB k γ ℓ m h L B‖ ≤ 1 := by
  unfold FB; exact gF_norm_le_one _ (RB_psd k γ ℓ m h L B)

private lemma Sset1_bdd : BddAbove (Sset1 k γ ℓ m h L B) := by
  refine ⟨(Fintype.card (Tup k γ ℓ) : ℝ) ^ 2, ?_⟩
  rintro x ⟨A, hA, rfl⟩
  have hF := FB_norm k γ ℓ m h L B
  calc ‖FB k γ ℓ m h L B * TAB k γ ℓ m A * FB k γ ℓ m h L B‖
      ≤ ‖FB k γ ℓ m h L B‖ * ‖TAB k γ ℓ m A‖ * ‖FB k γ ℓ m h L B‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ ≤ 1 * ‖TAB k γ ℓ m A‖ * 1 := by gcongr
    _ ≤ ∑ i, ∑ j, ‖A i j‖ := by rw [one_mul, mul_one]; exact TAB_norm_le k γ ℓ m A
    _ ≤ ∑ _i : Tup k γ ℓ, ∑ _j : Tup k γ ℓ, (1 : ℝ) := by
        gcongr with i _ j _
        exact (entry_le_hs' A i j).trans hA.2.1.le
    _ = _ := by simp; ring

private lemma Sset2_bdd : BddAbove (Sset2 k γ ℓ m h L B) := by
  refine ⟨(Fintype.card (Tup k γ ℓ) : ℝ), ?_⟩
  rintro x ⟨v, hv, rfl⟩
  have hF := FB_norm k γ ℓ m h L B
  have hvs : ∀ s, ‖v s‖ ≤ 1 := by
    intro s
    have hv1 : ∑ s, ‖v s‖ ^ 2 = 1 := by
      have := hv; unfold vecNorm at this
      have h2 := Real.sq_sqrt (show 0 ≤ ∑ s, ‖v s‖ ^ 2 by positivity)
      rw [this] at h2; linarith
    have : ‖v s‖ ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun s => ‖v s‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ s)
      rw [hv1] at this; exact this
    nlinarith [norm_nonneg (v s)]
  calc ‖LvB k γ ℓ m v * FB k γ ℓ m h L B‖ ≤ ‖LvB k γ ℓ m v‖ * ‖FB k γ ℓ m h L B‖ := norm_mul_le _ _
    _ ≤ ‖LvB k γ ℓ m v‖ * 1 := by gcongr
    _ ≤ ∑ s, ‖v s‖ := by rw [mul_one]; exact LvB_norm_le k γ ℓ m v
    _ ≤ ∑ _s : Tup k γ ℓ, (1 : ℝ) := Finset.sum_le_sum (fun s _ => hvs s)
    _ = _ := by simp

private lemma Sset1_nonneg : 0 ≤ sSup (Sset1 k γ ℓ m h L B) :=
  Real.sSup_nonneg (fun x ⟨A, _, hx⟩ => hx ▸ norm_nonneg _)

private lemma Sset2_nonneg : 0 ≤ sSup (Sset2 k γ ℓ m h L B) :=
  Real.sSup_nonneg (fun x ⟨v, _, hx⟩ => hx ▸ norm_nonneg _)

private lemma FTF_HZ_le (A : Matrix (Tup k γ ℓ) (Tup k γ ℓ) ℂ) (hA : A.IsHermitian) (hd : ∀ i, A i i = 0) :
    ‖FB k γ ℓ m h L B * TAB k γ ℓ m A * FB k γ ℓ m h L B‖ ≤ hsNorm A * sSup (Sset1 k γ ℓ m h L B) := by
  by_cases h0 : hsNorm A = 0
  · have hA0 := hsNorm_eq_zero' A h0
    subst hA0
    have : TAB k γ ℓ m (0 : Matrix (Tup k γ ℓ) (Tup k γ ℓ) ℂ) = 0 := by
      have := TAB_smul k γ ℓ m 0 (0 : Matrix (Tup k γ ℓ) (Tup k γ ℓ) ℂ)
      simpa using this
    rw [this, h0]; simp
  · have hc : 0 < hsNorm A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    set c := hsNorm A with hcdef
    set A' := ((c⁻¹ : ℝ) : ℂ) • A with hA'
    have hA'SF : InSF A' := by
      refine ⟨?_, ?_, ?_⟩
      · unfold IsHermitian
        rw [hA', conjTranspose_smul, hA.eq]
        simp [Complex.conj_ofReal]
      · rw [hA', hsNorm_smul' (c⁻¹) (inv_nonneg.mpr hc.le), ← hcdef, inv_mul_cancel₀ hc.ne']
      · intro i; rw [hA', Matrix.smul_apply, hd i, smul_zero]
    have hle : ‖FB k γ ℓ m h L B * TAB k γ ℓ m A' * FB k γ ℓ m h L B‖ ≤ sSup (Sset1 k γ ℓ m h L B) :=
      le_csSup (Sset1_bdd k γ ℓ m h L B) ⟨A', hA'SF, rfl⟩
    have hAA : A = ((c : ℝ) : ℂ) • A' := by
      rw [hA', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
    rw [hAA, TAB_smul, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left hle hc.le

private lemma LF_le (u : Tup k γ ℓ → ℂ) :
    ‖LvB k γ ℓ m u * FB k γ ℓ m h L B‖ ≤ vecNorm u * sSup (Sset2 k γ ℓ m h L B) := by
  by_cases h0 : vecNorm u = 0
  · have hu0 : u = 0 := by
      unfold vecNorm at h0
      have h1 : ∑ s, ‖u s‖ ^ 2 = 0 := by
        have hnn : 0 ≤ ∑ s, ‖u s‖ ^ 2 := by positivity
        rwa [Real.sqrt_eq_zero hnn] at h0
      funext s
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => by positivity)).mp h1 s (Finset.mem_univ _)
      simpa using this
    subst hu0
    have : LvB k γ ℓ m (0 : Tup k γ ℓ → ℂ) = 0 := by
      have := LvB_smul k γ ℓ m 0 (0 : Tup k γ ℓ → ℂ)
      simpa using this
    rw [this, h0]; simp
  · have hc : 0 < vecNorm u := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    set c := vecNorm u with hcdef
    set u' := ((c⁻¹ : ℝ) : ℂ) • u with hu'
    have hu'1 : vecNorm u' = 1 := by
      unfold vecNorm
      rw [hu']
      have : ∀ s, ‖(((c⁻¹ : ℝ) : ℂ) • u) s‖ ^ 2 = c⁻¹ ^ 2 * ‖u s‖ ^ 2 := by
        intro s
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hc.le), mul_pow]
      simp_rw [this, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hc.le)]
      change c⁻¹ * vecNorm u = 1
      rw [← hcdef, inv_mul_cancel₀ hc.ne']
    have hle : ‖LvB k γ ℓ m u' * FB k γ ℓ m h L B‖ ≤ sSup (Sset2 k γ ℓ m h L B) :=
      le_csSup (Sset2_bdd k γ ℓ m h L B) ⟨u', hu'1, rfl⟩
    have huu : u = ((c : ℝ) : ℂ) • u' := by
      rw [hu', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
    rw [huu, LvB_smul, Matrix.smul_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left hle hc.le

private lemma Sset1_le (hL : 0 < L) (hm : 1 ≤ m) (hh : Real.sqrt (rB k γ ℓ : ℝ) < (h : ℝ)) :
    sSup (Sset1 k γ ℓ m h L B) ≤ L / (1 - epsB k γ ℓ h) := by
  have hε1 := eps_lt k γ ℓ h hh
  have hε0 := eps_nonneg k γ ℓ h
  have h1ε : 0 < 1 - epsB k γ ℓ h := by linarith
  set s := sSup (Sset1 k γ ℓ m h L B) with hs
  have hs0 := Sset1_nonneg k γ ℓ m h L B
  have key : s ≤ L + epsB k γ ℓ h * s := by
    apply Real.sSup_le _ (by positivity)
    rintro x ⟨A, hA, rfl⟩
    have hh' : Real.sqrt ((Fintype.card (Tup k γ ℓ) * (Fintype.card (Tup k γ ℓ) - 1) : ℕ) : ℝ) < (h : ℝ) := by
      rw [rB_eq]; exact hh
    obtain ⟨q, hq, hdist⟩ := net_SF h hh' A hA
    rw [rB_eq] at hdist
    have hBh : (A - Aq q).IsHermitian := hA.1.sub (Aq_hermitian q)
    have hBd : ∀ i, (A - Aq q) i i = 0 := by
      intro i; rw [Matrix.sub_apply, hA.2.2 i, Aq_diag q i, sub_zero]
    have hsplit : TAB k γ ℓ m A = TAB k γ ℓ m (Aq q) + TAB k γ ℓ m (A - Aq q) := by
      rw [TAB_sub]; abel
    rw [hsplit, Matrix.mul_add, Matrix.add_mul]
    refine (norm_add_le _ _).trans ?_
    have hqnet : Aq q ∈ netSet (Tup k γ ℓ) h := by
      unfold netSet; exact Finset.mem_image_of_mem _ hq
    have h1 := FTF_net k γ ℓ m h L B hL hm (Aq q) hqnet
    have h2 := FTF_HZ_le k γ ℓ m h L B (A - Aq q) hBh hBd
    have h3 : hsNorm (A - Aq q) * s ≤ epsB k γ ℓ h * s := mul_le_mul_of_nonneg_right hdist hs0
    linarith
  rw [le_div_iff₀ h1ε]
  linarith

private lemma Lw_net (hB : 0 < B) (hm : 1 ≤ m) (w : Tup k γ ℓ → ℂ) (hw : w ∈ Mnet (Tup k γ ℓ) h) :
    ‖LvB k γ ℓ m w * FB k γ ℓ m h L B‖ ≤ Real.sqrt B := by
  have h1 := FLLF_net k γ ℓ m h L B hB hm w hw
  have hFh : (FB k γ ℓ m h L B)ᴴ = FB k γ ℓ m h L B := by
    unfold FB; exact (gF_herm _ (RB_psd k γ ℓ m h L B)).eq
  have e : ‖LvB k γ ℓ m w * FB k γ ℓ m h L B‖ * ‖LvB k γ ℓ m w * FB k γ ℓ m h L B‖ =
      ‖FB k γ ℓ m h L B * ((LvB k γ ℓ m w)ᴴ * LvB k γ ℓ m w) * FB k γ ℓ m h L B‖ := by
    rw [← CStarRing.norm_star_mul_self]
    congr 1
    rw [star_eq_conjTranspose, conjTranspose_mul, hFh]
    simp only [mul_assoc]
  rw [← Real.sqrt_mul_self (norm_nonneg _), e]
  exact Real.sqrt_le_sqrt h1

private lemma Sset2_le (hγ : 1 ≤ γ) (hℓ : 1 ≤ ℓ) (hB : 0 < B) (hm : 1 ≤ m)
    (hh : Real.sqrt (rB k γ ℓ : ℝ) < (h : ℝ)) :
    sSup (Sset2 k γ ℓ m h L B) ≤ Real.sqrt B / (1 - epsB k γ ℓ h) := by
  have hε1 := eps_lt k γ ℓ h hh
  have hε0 := eps_nonneg k γ ℓ h
  have h1ε : 0 < 1 - epsB k γ ℓ h := by linarith
  set s := sSup (Sset2 k γ ℓ m h L B) with hs
  have hs0 := Sset2_nonneg k γ ℓ m h L B
  have hN2 : 2 ≤ Fintype.card (Tup k γ ℓ) := by
    rw [card_Tup]
    unfold Npar Kpar
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
    have h2 : 2 ≤ 2 * γ * k := by nlinarith
    calc 2 ≤ 2 * γ * k := h2
      _ ≤ (2 * γ * k) ^ ℓ := Nat.le_self_pow (by omega) _
  have key : s ≤ Real.sqrt B + epsB k γ ℓ h * s := by
    apply Real.sSup_le _ (by positivity)
    rintro x ⟨v, hv, rfl⟩
    have hh' : Real.sqrt ((Fintype.card (Tup k γ ℓ) * (Fintype.card (Tup k γ ℓ) - 1) : ℕ) : ℝ) < (h : ℝ) := by
      rw [rB_eq]; exact hh
    obtain ⟨w, hw, hdist⟩ := net_M h hN2 hh' v hv
    rw [rB_eq] at hdist
    have hsplit : LvB k γ ℓ m v = LvB k γ ℓ m w + LvB k γ ℓ m (v - w) := by
      rw [LvB_sub]; abel
    rw [hsplit, Matrix.add_mul]
    refine (norm_add_le _ _).trans ?_
    have h1 := Lw_net k γ ℓ m h L B hB hm w hw
    have h2 := LF_le k γ ℓ m h L B (v - w)
    have h3 : vecNorm (v - w) * s ≤ epsB k γ ℓ h * s := mul_le_mul_of_nonneg_right hdist hs0
    linarith
  rw [le_div_iff₀ h1ε]
  linarith

end Sup

section Renyi

private lemma log_rpow_self (x : ℝ) (hx : 0 ≤ x) : Real.log (x ^ x) = x * Real.log x := by
  rcases hx.lt_or_eq with h | h
  · exact Real.log_rpow h x
  · subst h; simp

private lemma rpow_self_pos (x : ℝ) (hx : 0 ≤ x) : 0 < x ^ x := by
  rcases hx.lt_or_eq with h | h
  · exact Real.rpow_pos_of_pos h x
  · subst h; simp

private lemma renyi_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι ℂ)
    (hσ : σ.PosSemidef) (htr : σ.trace = 1) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hS2 : ∑ s, ∑ t, ‖σ s t‖ ^ 2 ≤ a) (hlam : ∀ i, hσ.1.eigenvalues i ≤ c) (hop : opNorm σ ≤ c) :
    (∀ p : ℝ, 0 < p → p ≤ 2 → -Real.log a ≤ renyi (ENNReal.ofReal p) σ) ∧
    (∀ p : ℝ, 2 ≤ p → -(1 / (p - 1)) * Real.log a - (p - 2) / (p - 1) * Real.log c ≤
      renyi (ENNReal.ofReal p) σ) ∧
    -Real.log c ≤ renyi ⊤ σ := by
  have hH := hσ.1
  set lam := hH.eigenvalues with hlamdef
  have hspec : spec σ = (Finset.univ : Finset ι).val.map lam := by
    unfold spec
    rw [hH.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    refine Multiset.map_congr rfl (fun i _ => ?_)
    simp [hlamdef]
  have h0 : ∀ i, 0 ≤ lam i := fun i => hσ.eigenvalues_nonneg i
  have h1 : ∑ i, lam i = 1 := by
    have := hH.trace_eq_sum_eigenvalues
    rw [htr] at this
    have h' : ((∑ i, lam i : ℝ) : ℂ) = 1 := by rw [this, hlamdef]; try push_cast; try rfl
    exact_mod_cast h'
  have h2 : ∑ i, lam i * lam i = ∑ i, ∑ j, ‖σ i j‖ ^ 2 := by
    have hA : (σ * σ).trace = ∑ i, ∑ j, (((‖σ i j‖ ^ 2 : ℝ)) : ℂ) := by
      rw [Matrix.trace]
      simp only [diag_apply, mul_apply]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      have := congrFun (congrFun hH j) i
      simp only [conjTranspose_apply] at this
      rw [← this, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      try push_cast
      try ring
    have hB : (σ * σ).trace = ∑ i, ((lam i * lam i : ℝ) : ℂ) := by
      have hst := hH.spectral_theorem
      rw [hst, ← map_mul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, ← mul_assoc,
        Unitary.coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
      simp [hlamdef]
    have := hA.symm.trans hB
    have h' : ((∑ i, ∑ j, ‖σ i j‖ ^ 2 : ℝ) : ℂ) = ((∑ i, lam i * lam i : ℝ) : ℂ) := by
      exact_mod_cast this
    exact_mod_cast h'.symm
  set S := ∑ i, lam i * lam i with hS
  have hSa : S ≤ a := h2.trans_le hS2
  set T := Finset.univ.filter (fun i => 0 < lam i) with hT
  have hT1 : ∑ i ∈ T, lam i = 1 := by
    rw [hT, Finset.sum_filter, ← h1]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with hi
    · rfl
    · have := h0 i; push Not at hi; linarith
  have hTS : ∑ i ∈ T, lam i * lam i = S := by
    rw [hT, Finset.sum_filter, hS]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with hi
    · rfl
    · have := h0 i; push Not at hi; have : lam i = 0 := by linarith
      rw [this]; ring
  have hTne : T.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hT1
    norm_num at hT1
  have hSpos : 0 < S := by
    rw [← hTS]
    obtain ⟨i, hi⟩ := hTne
    have hi' : 0 < lam i := (Finset.mem_filter.mp hi).2
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => lam i * lam i)
      (fun j _ => mul_nonneg (h0 j) (h0 j)) hi)
  have hsum_p : ∀ p : ℝ, (((spec σ).filter (fun x => 0 < x)).map (fun x => x ^ p)).sum =
      ∑ i ∈ T, lam i ^ p := by
    intro p
    rw [hspec, Multiset.filter_map, Multiset.map_map, hT, Finset.sum_eq_multiset_sum]
    rfl
  -- entropy bound (p = 1)
  have hvN : -Real.log S ≤ vonNeumann σ := by
    have hvN' : vonNeumann σ = ∑ i, Real.negMulLog (lam i) := by
      unfold vonNeumann
      rw [hspec, Multiset.map_map, Finset.sum_eq_multiset_sum]
      rfl
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ lam lam (fun i _ => h0 i) h1
      (fun i _ => h0 i)
    have hpos : 0 < ∏ i, lam i ^ lam i := Finset.prod_pos (fun i _ => rpow_self_pos _ (h0 i))
    have hlog := Real.log_le_log hpos hamgm
    rw [Real.log_prod (fun i _ => (rpow_self_pos _ (h0 i)).ne')] at hlog
    simp_rw [log_rpow_self _ (h0 _)] at hlog
    rw [hvN']
    simp only [Real.negMulLog]
    have : ∑ i, -lam i * Real.log (lam i) = - ∑ i, lam i * Real.log (lam i) := by
      rw [← Finset.sum_neg_distrib]; congr 1; ext i; ring
    rw [this]
    linarith
  have hlogS : -Real.log a ≤ -Real.log S := neg_le_neg (Real.log_le_log hSpos hSa)
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hp2
    have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
    have hpT : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    unfold renyi
    rw [if_neg hp0]
    by_cases hp1 : p = 1
    · subst hp1
      rw [ENNReal.ofReal_one, if_pos rfl]
      linarith
    · have hp1' : ENNReal.ofReal p ≠ 1 := by
        intro h; apply hp1
        have := congrArg ENNReal.toReal h
        rw [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_one] at this; exact this
      rw [if_neg hp1', if_neg hpT, ENNReal.toReal_ofReal hp.le, hsum_p]
      rcases lt_or_gt_of_ne hp1 with hlt | hgt
      · -- p < 1: Σ λ^p ≥ S^(p-1)
        have hG := Real.geom_mean_le_arith_mean_weighted T lam lam (fun i _ => h0 i) hT1 (fun i _ => h0 i)
        have hG2 := Real.geom_mean_le_arith_mean_weighted T lam (fun i => lam i ^ (p - 1))
          (fun i _ => h0 i) hT1 (fun i _ => Real.rpow_nonneg (h0 i) _)
        have hprodpos : 0 < ∏ i ∈ T, lam i ^ lam i := Finset.prod_pos (fun i _ => rpow_self_pos _ (h0 i))
        have e1 : ∏ i ∈ T, (lam i ^ (p - 1)) ^ lam i = (∏ i ∈ T, lam i ^ lam i) ^ (p - 1) := by
          rw [← Real.finsetProd_rpow _ _ (fun i _ => (rpow_self_pos _ (h0 i)).le)]
          refine Finset.prod_congr rfl (fun i hi => ?_)
          have hi' : 0 < lam i := (Finset.mem_filter.mp hi).2
          rw [← Real.rpow_mul hi'.le, ← Real.rpow_mul hi'.le, mul_comm]
        have e2 : ∑ i ∈ T, lam i * lam i ^ (p - 1) = ∑ i ∈ T, lam i ^ p := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hi' : 0 < lam i := (Finset.mem_filter.mp hi).2
          rw [Real.rpow_sub_one hi'.ne']; field_simp
        rw [e1, e2] at hG2
        rw [hTS] at hG
        have hG3 : S ^ (p - 1) ≤ (∏ i ∈ T, lam i ^ lam i) ^ (p - 1) :=
          Real.rpow_le_rpow_of_nonpos hprodpos hG (by linarith)
        have hP : S ^ (p - 1) ≤ ∑ i ∈ T, lam i ^ p := hG3.trans hG2
        have hPpos : 0 < ∑ i ∈ T, lam i ^ p := lt_of_lt_of_le (Real.rpow_pos_of_pos hSpos _) hP
        have hlog := Real.log_le_log (Real.rpow_pos_of_pos hSpos _) hP
        rw [Real.log_rpow hSpos] at hlog
        have hc1 : 0 < (1 - p)⁻¹ := inv_pos.mpr (by linarith)
        have : (1 - p)⁻¹ * ((p - 1) * Real.log S) = -Real.log S := by field_simp; ring
        calc -Real.log a ≤ -Real.log S := hlogS
          _ = (1 - p)⁻¹ * ((p - 1) * Real.log S) := this.symm
          _ ≤ (1 - p)⁻¹ * Real.log (∑ i ∈ T, lam i ^ p) := mul_le_mul_of_nonneg_left hlog hc1.le
      · -- 1 < p ≤ 2: Σ λ^p ≤ S^(p-1)
        have hq : 1 ≤ 1 / (p - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
        have hJ := Real.rpow_arith_mean_le_arith_mean_rpow T lam (fun i => lam i ^ (p - 1))
          (fun i _ => h0 i) hT1 (fun i _ => Real.rpow_nonneg (h0 i) _) hq
        have e1 : ∑ i ∈ T, lam i * (lam i ^ (p - 1)) ^ (1 / (p - 1)) = S := by
          rw [← hTS]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hi' : 0 < lam i := (Finset.mem_filter.mp hi).2
          rw [← Real.rpow_mul hi'.le, mul_one_div_cancel (by linarith), Real.rpow_one]
        have e2 : ∑ i ∈ T, lam i * lam i ^ (p - 1) = ∑ i ∈ T, lam i ^ p := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hi' : 0 < lam i := (Finset.mem_filter.mp hi).2
          rw [Real.rpow_sub_one hi'.ne']; field_simp
        rw [e1, e2] at hJ
        have hPpos : 0 < ∑ i ∈ T, lam i ^ p := by
          obtain ⟨i, hi⟩ := hTne
          have hi' : 0 < lam i := (Finset.mem_filter.mp hi).2
          exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi' p) (Finset.single_le_sum
            (f := fun i => lam i ^ p) (fun j hj => Real.rpow_nonneg (h0 j) _) hi)
        have hP : ∑ i ∈ T, lam i ^ p ≤ S ^ (p - 1) := by
          have := Real.rpow_le_rpow (by positivity) hJ (show 0 ≤ p - 1 by linarith)
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one] at this
          exact this
        have hlog := Real.log_le_log hPpos hP
        rw [Real.log_rpow hSpos] at hlog
        have hc1 : (1 - p)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
        have : (1 - p)⁻¹ * ((p - 1) * Real.log S) = -Real.log S := by field_simp; ring
        calc -Real.log a ≤ -Real.log S := hlogS
          _ = (1 - p)⁻¹ * ((p - 1) * Real.log S) := this.symm
          _ ≤ (1 - p)⁻¹ * Real.log (∑ i ∈ T, lam i ^ p) := mul_le_mul_of_nonpos_left hlog hc1.le
  · intro p hp2
    have hp : 0 < p := by linarith
    have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
    have hpT : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have hp1' : ENNReal.ofReal p ≠ 1 := by
      intro h
      have := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_one] at this; linarith
    unfold renyi
    rw [if_neg hp0, if_neg hp1', if_neg hpT, ENNReal.toReal_ofReal hp.le, hsum_p]
    have hP : ∑ i ∈ T, lam i ^ p ≤ c ^ (p - 2) * S := by
      rw [← hTS, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hi' : 0 < lam i := (Finset.mem_filter.mp hi).2
      have e : lam i ^ p = lam i ^ (p - 2) * (lam i * lam i) := by
        rw [Real.rpow_sub hi', Real.rpow_two]; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (h0 i) (hlam i) (by linarith))
        (mul_nonneg (h0 i) (h0 i))
    have hPpos : 0 < ∑ i ∈ T, lam i ^ p := by
      obtain ⟨i, hi⟩ := hTne
      have hi' : 0 < lam i := (Finset.mem_filter.mp hi).2
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi' p) (Finset.single_le_sum
        (f := fun i => lam i ^ p) (fun j hj => Real.rpow_nonneg (h0 j) _) hi)
    have hP' : ∑ i ∈ T, lam i ^ p ≤ c ^ (p - 2) * a :=
      hP.trans (mul_le_mul_of_nonneg_left hSa (Real.rpow_nonneg hc.le _))
    have hlog := Real.log_le_log hPpos hP'
    rw [Real.log_mul (Real.rpow_pos_of_pos hc _).ne' ha.ne', Real.log_rpow hc] at hlog
    have hc1 : (1 - p)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    have e : (1 - p)⁻¹ * ((p - 2) * Real.log c + Real.log a) =
        -(1 / (p - 1)) * Real.log a - (p - 2) / (p - 1) * Real.log c := by
      have : (p - 1) ≠ 0 := by linarith
      have : (1 - p) ≠ 0 := by linarith
      field_simp; ring
    rw [← e]
    exact mul_le_mul_of_nonpos_left hlog hc1.le
  · unfold renyi
    rw [if_neg ENNReal.top_ne_zero, if_neg ENNReal.top_ne_one, if_pos rfl]
    have hpos : 0 < opNorm σ := by
      unfold opNorm
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      apply norm_pos_iff.mpr
      intro h0
      rw [h0, Matrix.trace_zero] at htr
      exact zero_ne_one htr
    exact neg_le_neg (Real.log_le_log hpos hop)

end Renyi

end

end ConstructiveMOE

set_option maxHeartbeats 1000000 in
open ConstructiveMOE in
theorem solution (k γ ℓ m h : ℕ) [NeZero k] (L B : ℝ) (hγ : 1 ≤ γ) (hℓ : 1 ≤ ℓ)
    (hm : 1 ≤ m) (hh : Real.sqrt (rB k γ ℓ : ℝ) < (h : ℝ)) (hL : Jconst k γ ℓ < L)
    (hB : (4 * (γ : ℝ)) ^ ℓ < B)
    (ρ : Matrix (GB k γ ℓ m) (GB k γ ℓ m) ℂ) (hρ : IsDensity ρ) :
    (∀ p : ℝ, 0 < p → p ≤ 2 →
      Real.log (Npar k γ ℓ) - Real.log (Aell k γ ℓ h L) ≤
        renyi (ENNReal.ofReal p) (Psi k γ ℓ m h L B ρ)) ∧
    (∀ p : ℝ, 2 ≤ p →
      Real.log (Npar k γ ℓ) - 1 / (p - 1) * Real.log (Aell k γ ℓ h L) -
          (p - 2) / (p - 1) * Real.log (Bell k γ ℓ h B) ≤
        renyi (ENNReal.ofReal p) (Psi k γ ℓ m h L B ρ)) ∧
    Real.log (Npar k γ ℓ) - Real.log (Bell k γ ℓ h B) ≤ renyi ⊤ (Psi k γ ℓ m h L B ρ) := by
  obtain ⟨hρpsd, hρtr⟩ := hρ
  haveI : Nonempty (Tup k γ ℓ) := ⟨fun _ => (⟨0, NeZero.pos k⟩, ⟨0, hγ⟩, true)⟩
  have hL0 : 0 < L := lt_of_le_of_lt (Real.sqrt_nonneg _) hL
  have hB0 : 0 < B := lt_of_le_of_lt (by positivity) hB
  have hε0 := eps_nonneg k γ ℓ h
  have hε1 := eps_lt k γ ℓ h hh
  set ε := epsB k γ ℓ h with hεdef
  have h1ε : 0 < 1 - ε := by linarith
  have hNcard := card_Tup k γ ℓ
  set N : ℝ := (Fintype.card (Tup k γ ℓ) : ℝ) with hNdef
  have hN0 : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  have hNC : (Fintype.card (Tup k γ ℓ) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hNpar : (Npar k γ ℓ : ℝ) = N := by rw [hNdef, hNcard]
  set F := FB k γ ℓ m h L B with hFdef
  have hRpsd := RB_psd k γ ℓ m h L B
  have hFh : F.IsHermitian := gF_herm _ hRpsd
  have h1FF : (1 - F * F).PosSemidef := one_sub_gFF_psd _ hRpsd
  have hW := Wtup_unitary k γ ℓ m
  set σ := Psi k γ ℓ m h L B ρ with hσdef
  have hσeq : σ = dampedChannel (Wtup k γ ℓ m) F ρ := rfl
  have hσpsd : σ.PosSemidef := dc_psd _ F ρ hFh h1FF hρpsd
  have hσdiag : ∀ i, σ i i = (Fintype.card (Tup k γ ℓ) : ℂ)⁻¹ := fun i => dc_diag _ hW F ρ hρtr i
  have hσtr : σ.trace = 1 := by
    rw [Matrix.trace]
    simp only [diag_apply, hσdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  set D : Matrix (Tup k γ ℓ) (Tup k γ ℓ) ℂ := σ - (Fintype.card (Tup k γ ℓ) : ℂ)⁻¹ • 1 with hDdef
  have hDH : D.IsHermitian := by
    refine hσpsd.1.sub ?_
    unfold IsHermitian
    rw [conjTranspose_smul, conjTranspose_one]
    congr 1
    rw [show ((Fintype.card (Tup k γ ℓ) : ℂ))⁻¹ = (((Fintype.card (Tup k γ ℓ) : ℝ)⁻¹ : ℝ) : ℂ) by
      push_cast; rfl]
    exact Complex.conj_ofReal _
  have hDd : ∀ i, D i i = 0 := by intro i; simp [hDdef, hσdiag]
  set x := ∑ i, ∑ j, ‖D i j‖ ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hkey := key_identity (Wtup k γ ℓ m) hW F ρ hFh h1FF hρpsd hρtr
  rw [← hσeq, ← hDdef] at hkey
  have hre : (ρ * (F * TAB k γ ℓ m D * F)).trace.re = N * x := by
    have : TAB k γ ℓ m D = TW (Wtup k γ ℓ m) D := rfl
    rw [this, hkey, hx]
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    rw [Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact Complex.ofReal_re _
  have hSA : IsSelfAdjoint (F * TAB k γ ℓ m D * F) := by
    have hT : IsSelfAdjoint (TAB k γ ℓ m D) := TAB_herm k γ ℓ m D hDH
    have := IsSelfAdjoint.conjugate hT F
    rw [show star F = F from hFh.eq] at this
    simpa [mul_assoc] using this
  have htr_le := trace_le_norm ρ _ hρpsd hρtr hSA
  have hFTF := FTF_HZ_le k γ ℓ m h L B D hDH hDd
  have hs1 := Sset1_le k γ ℓ m h L B hL0 hm hh
  have hhs : hsNorm D = Real.sqrt x := rfl
  have hbound : N * x ≤ Real.sqrt x * (L / (1 - ε)) := by
    calc N * x ≤ ‖F * TAB k γ ℓ m D * F‖ := by rw [← hre]; exact htr_le
      _ ≤ hsNorm D * sSup (Sset1 k γ ℓ m h L B) := hFTF
      _ ≤ Real.sqrt x * (L / (1 - ε)) := by
          rw [hhs]; exact mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _)
  have hxb : x ≤ (L / (1 - ε) / N) ^ 2 := by
    by_cases hxz : x = 0
    · rw [hxz]; positivity
    · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxz)
      have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
      have h2 : N * Real.sqrt x ≤ L / (1 - ε) := by
        have : Real.sqrt x * (N * Real.sqrt x) ≤ Real.sqrt x * (L / (1 - ε)) := by
          calc Real.sqrt x * (N * Real.sqrt x) = N * x := by
                rw [show Real.sqrt x * (N * Real.sqrt x) = N * (Real.sqrt x * Real.sqrt x) by ring,
                  Real.mul_self_sqrt hx0]
            _ ≤ _ := hbound
        exact le_of_mul_le_mul_left this hsq
      have h3 : Real.sqrt x ≤ L / (1 - ε) / N := by rw [le_div_iff₀ hN0]; linarith
      calc x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx0).symm
        _ ≤ (L / (1 - ε) / N) ^ 2 := pow_le_pow_left₀ hsq.le h3 2
  have hσsq : ∑ i, ∑ j, ‖σ i j‖ ^ 2 = x + 1 / N := by
    have e : ∀ i j, ‖σ i j‖ ^ 2 = ‖D i j‖ ^ 2 + (if i = j then (N⁻¹) ^ 2 else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [hDd, hσdiag, if_pos rfl, hNdef]
        simp
      · rw [if_neg hij, add_zero]
        simp [hDdef, hij]
    simp_rw [e, Finset.sum_add_distrib]
    rw [hx]
    congr 1
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [hNdef]
    field_simp
  set Aℓ := Aell k γ ℓ h L with hAdef
  set Bℓ := Bell k γ ℓ h B with hBdef
  have hAeq : Aℓ = 1 + L ^ 2 / (N * (1 - ε) ^ 2) := by rw [hAdef, Aell, hNpar]
  have hBeq : Bℓ = 1 + B / (1 - ε) ^ 2 := by rw [hBdef, Bell]
  have hApos : 0 < Aℓ := by rw [hAeq]; positivity
  have hBpos : 0 < Bℓ := by rw [hBeq]; positivity
  have hS2 : ∑ i, ∑ j, ‖σ i j‖ ^ 2 ≤ Aℓ / N := by
    rw [hσsq, hAeq]
    have : (L / (1 - ε) / N) ^ 2 = L ^ 2 / (N * (1 - ε) ^ 2) / N := by field_simp
    rw [this] at hxb
    have e : (1 + L ^ 2 / (N * (1 - ε) ^ 2)) / N = 1 / N + L ^ 2 / (N * (1 - ε) ^ 2) / N := by ring
    rw [e]; linarith
  -- quadratic form bound
  have hs2 := Sset2_le k γ ℓ m h L B hγ hℓ hB0 hm hh
  have hcB : 0 ≤ Real.sqrt B / (1 - ε) := by positivity
  have hLF : ∀ v : Tup k γ ℓ → ℂ, ‖LW (Wtup k γ ℓ m) v * F‖ ≤ vecNorm v * (Real.sqrt B / (1 - ε)) := by
    intro v
    exact (LF_le k γ ℓ m h L B v).trans (mul_le_mul_of_nonneg_left hs2 (Real.sqrt_nonneg _))
  have hc2 : (Real.sqrt B / (1 - ε)) ^ 2 + 1 = Bℓ := by
    rw [hBeq, div_pow, Real.sq_sqrt hB0.le]; ring
  have hquad : ∀ y : Tup k γ ℓ → ℂ, (star y ⬝ᵥ (σ *ᵥ y)).re ≤ Bℓ / N * ∑ s, ‖y s‖ ^ 2 := by
    intro y
    have := quad_bound (Wtup k γ ℓ m) F ρ hFh h1FF hρpsd hρtr _ hcB hLF y
    rw [hc2] at this
    exact this
  obtain ⟨hlam, hop⟩ := eig_bound σ hσpsd (Bℓ / N) (by positivity) hquad
  obtain ⟨r1, r2, r3⟩ := renyi_bounds σ hσpsd hσtr (Aℓ / N) (Bℓ / N) (by positivity) (by positivity)
    hS2 hlam hop
  have hlogA : Real.log (Aℓ / N) = Real.log Aℓ - Real.log N := Real.log_div hApos.ne' hN0.ne'
  have hlogB : Real.log (Bℓ / N) = Real.log Bℓ - Real.log N := Real.log_div hBpos.ne' hN0.ne'
  rw [hNpar]
  refine ⟨fun p hp hp2 => ?_, fun p hp2 => ?_, ?_⟩
  · have := r1 p hp hp2
    rw [hlogA] at this; linarith
  · have := r2 p hp2
    rw [hlogA, hlogB] at this
    have hp1 : p - 1 ≠ 0 := by linarith
    have e : -(1 / (p - 1)) * (Real.log Aℓ - Real.log N) - (p - 2) / (p - 1) * (Real.log Bℓ - Real.log N) =
        Real.log N - 1 / (p - 1) * Real.log Aℓ - (p - 2) / (p - 1) * Real.log Bℓ := by
      field_simp; ring
    rw [e] at this; exact this
  · have := r3
    rw [hlogB] at this; linarith
