-- Prove2me | solution 1 for DynPricingCov.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T18:23:04.908255+00:00
-- url     : https://prove2.me/submissions/5c0492c8-cefe-4961-b020-74be21264f86

import Mathlib
import Definitions.hex_e4.hex_b5.Def_SelfNormalizedProcess
import Definitions.hex_96.hex_87.Def_DynPricingCov_Model
import Definitions.hex_4c.hex_56.Def_DynPricingCov_UCBPricing
import Theorems.hex_fa.hex_14.Thm_BanditAlgorithm_self_normalized_martingale_bound
import Theorems.hex_90.hex_0f.Thm_BanditAlgorithm_elliptical_potential_lemma
import Theorems.hex_66.hex_a4.Thm_DynPricingCov_lemma_3

open MeasureTheory ProbabilityTheory Matrix DynPricingCov

section Helpers

private lemma dotProduct_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma abs_dotProduct_le_sqrt_mul_sqrt {n : ℕ} (u v : Fin n → ℝ) :
    |u ⬝ᵥ v| ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
  have hcs : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) u v
  have h1 : 0 ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by positivity
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (dotProduct_self_nonneg u)]
  exact Real.sqrt_le_sqrt hcs

private lemma mem_Theta_convex {d : ℕ} {θbar : ℝ} {θ₁ θ₂ : Fin (d + d) → ℝ}
    (h1 : θ₁ ∈ Theta d θbar) (h2 : θ₂ ∈ Theta d θbar) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 - α) • θ₁ + α • θ₂ ∈ Theta d θbar := by
  show Real.sqrt (((1 - α) • θ₁ + α • θ₂) ⬝ᵥ ((1 - α) • θ₁ + α • θ₂)) ≤ θbar
  have h1' : Real.sqrt (θ₁ ⬝ᵥ θ₁) ≤ θbar := h1
  have h2' : Real.sqrt (θ₂ ⬝ᵥ θ₂) ≤ θbar := h2
  have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hdot :
      ((1 - α) • θ₁ + α • θ₂) ⬝ᵥ ((1 - α) • θ₁ + α • θ₂) =
        (1 - α) ^ 2 * (θ₁ ⬝ᵥ θ₁) + 2 * (1 - α) * α * (θ₁ ⬝ᵥ θ₂) + α ^ 2 * (θ₂ ⬝ᵥ θ₂) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm θ₂ θ₁]
    ring
  have hcs : θ₁ ⬝ᵥ θ₂ ≤ Real.sqrt (θ₁ ⬝ᵥ θ₁) * Real.sqrt (θ₂ ⬝ᵥ θ₂) :=
    (le_abs_self _).trans (abs_dotProduct_le_sqrt_mul_sqrt θ₁ θ₂)
  have hsq :
      ((1 - α) • θ₁ + α • θ₂) ⬝ᵥ ((1 - α) • θ₁ + α • θ₂) ≤
        ((1 - α) * Real.sqrt (θ₁ ⬝ᵥ θ₁) + α * Real.sqrt (θ₂ ⬝ᵥ θ₂)) ^ 2 := by
    rw [hdot]
    have hsq1 : Real.sqrt (θ₁ ⬝ᵥ θ₁) ^ 2 = θ₁ ⬝ᵥ θ₁ := Real.sq_sqrt (dotProduct_self_nonneg θ₁)
    have hsq2 : Real.sqrt (θ₂ ⬝ᵥ θ₂) ^ 2 = θ₂ ⬝ᵥ θ₂ := Real.sq_sqrt (dotProduct_self_nonneg θ₂)
    have hmul : 2 * (1 - α) * α * (θ₁ ⬝ᵥ θ₂) ≤
        2 * (1 - α) * α * (Real.sqrt (θ₁ ⬝ᵥ θ₁) * Real.sqrt (θ₂ ⬝ᵥ θ₂)) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    nlinarith
  calc Real.sqrt (((1 - α) • θ₁ + α • θ₂) ⬝ᵥ ((1 - α) • θ₁ + α • θ₂))
      ≤ Real.sqrt (((1 - α) * Real.sqrt (θ₁ ⬝ᵥ θ₁) + α * Real.sqrt (θ₂ ⬝ᵥ θ₂)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = (1 - α) * Real.sqrt (θ₁ ⬝ᵥ θ₁) + α * Real.sqrt (θ₂ ⬝ᵥ θ₂) :=
        Real.sqrt_sq (by positivity)
    _ ≤ (1 - α) * θbar + α * θbar := by nlinarith
    _ = θbar := by ring

private lemma z_dotProduct_eq {d : ℕ} (x : Fin d → ℝ) (p : ℝ) (θ : Fin (d + d) → ℝ) :
    z x p ⬝ᵥ θ = x ⬝ᵥ alphaOf θ + (x ⬝ᵥ betaOf θ) * p := by
  simp only [z, alphaOf, betaOf, dotProduct]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [Fin.append_left]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.append_right]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

private lemma seg_mem_Zset {d : ℕ} {X : Set (Fin d → ℝ)} {θbar plo phi : ℝ}
    {xt : Fin d → ℝ} (hxt : xt ∈ X) {pt : ℝ} (hpt : pt ∈ Set.Icc plo phi)
    {θ₁ θ₂ : Fin (d + d) → ℝ} (h1 : θ₁ ∈ Theta d θbar) (h2 : θ₂ ∈ Theta d θbar)
    {u : ℝ} (hu : u ∈ Set.Icc (min (z xt pt ⬝ᵥ θ₁) (z xt pt ⬝ᵥ θ₂))
      (max (z xt pt ⬝ᵥ θ₁) (z xt pt ⬝ᵥ θ₂))) :
    u ∈ Zset X θbar plo phi := by
  set a := z xt pt ⬝ᵥ θ₁
  set b := z xt pt ⬝ᵥ θ₂
  by_cases hab : a = b
  · have hua : u = a := le_antisymm (by simpa [hab] using hu.2) (by simpa [hab] using hu.1)
    refine ⟨xt, hxt, θ₁, h1, pt, hpt, ?_⟩
    rw [hua, ← z_dotProduct_eq]
  · set α : ℝ := (u - a) / (b - a)
    have hα0 : 0 ≤ α := by
      rcases le_or_gt a b with hle | hgt
      · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hle hab)
        have hu1 : a ≤ u := by simpa [min_eq_left hle] using hu.1
        exact div_nonneg (sub_nonneg.mpr hu1) hpos.le
      · have hneg : b - a < 0 := sub_neg.mpr hgt
        have hu2 : u ≤ a := by simpa [max_eq_left hgt.le] using hu.2
        exact div_nonneg_of_nonpos (sub_nonpos.mpr hu2) hneg.le
    have hα1 : α ≤ 1 := by
      rcases le_or_gt a b with hle | hgt
      · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hle hab)
        have hu2 : u ≤ b := by simpa [max_eq_right hle] using hu.2
        rw [div_le_one hpos]
        linarith
      · have hneg : b - a < 0 := sub_neg.mpr hgt
        have hu1 : b ≤ u := by simpa [min_eq_right hgt.le] using hu.1
        rw [div_le_iff_of_neg hneg]
        linarith
    have hθ : (1 - α) • θ₁ + α • θ₂ ∈ Theta d θbar := mem_Theta_convex h1 h2 hα0 hα1
    refine ⟨xt, hxt, (1 - α) • θ₁ + α • θ₂, hθ, pt, hpt, ?_⟩
    rw [← z_dotProduct_eq]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    change u = (1 - α) * a + α * b
    dsimp only [α]
    field_simp [hba]
    ring

private lemma glo_sq_le_diff_mul {d : ℕ} {X : Set (Fin d → ℝ)} {θbar plo phi glo ghi : ℝ}
    {g : ℝ → ℝ} (h2 : Assumption2 X θbar plo phi glo ghi g)
    {xt : Fin d → ℝ} (hxt : xt ∈ X) {pt : ℝ} (hpt : pt ∈ Set.Icc plo phi)
    {θ₁ θ₂ : Fin (d + d) → ℝ} (h1 : θ₁ ∈ Theta d θbar) (h2θ : θ₂ ∈ Theta d θbar) :
    glo * (z xt pt ⬝ᵥ θ₂ - z xt pt ⬝ᵥ θ₁) ^ 2 ≤
      (g (z xt pt ⬝ᵥ θ₂) - g (z xt pt ⬝ᵥ θ₁)) * (z xt pt ⬝ᵥ θ₂ - z xt pt ⬝ᵥ θ₁) := by
  set a := z xt pt ⬝ᵥ θ₁
  set b := z xt pt ⬝ᵥ θ₂
  let f : ℝ → ℝ := fun s => g s - glo * s
  have hf_diff : Differentiable ℝ f := h2.differentiable.sub (differentiable_id.const_mul glo)
  have hf_mono : MonotoneOn f (Set.Icc (min a b) (max a b)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf_diff.continuous.continuousOn
      hf_diff.differentiableOn
    intro u hu
    have hu' : u ∈ Set.Icc (min a b) (max a b) := interior_subset hu
    have huZ : u ∈ Zset X θbar plo phi := seg_mem_Zset hxt hpt h1 h2θ hu'
    have hderiv : deriv f u = deriv g u - glo := by
      have hd1 : HasDerivAt g (deriv g u) u := (h2.differentiable u).hasDerivAt
      have hd2 : HasDerivAt (fun s => glo * s) glo u := by
        simpa using (hasDerivAt_id u).const_mul glo
      exact (hd1.sub hd2).deriv
    rw [hderiv]
    linarith [(h2.deriv_mem u huZ).1]
  rcases le_or_gt a b with hle | hgt
  · have hfa : f a ≤ f b := hf_mono ⟨min_le_left _ _, le_max_left _ _⟩
      ⟨min_le_right _ _, le_max_right _ _⟩ hle
    have hgap : glo * (b - a) ≤ g b - g a := by dsimp [f] at hfa; linarith
    have hba : 0 ≤ b - a := sub_nonneg.mpr hle
    nlinarith
  · have hfb : f b ≤ f a := hf_mono ⟨min_le_right _ _, le_max_right _ _⟩
      ⟨min_le_left _ _, le_max_left _ _⟩ hgt.le
    have hgap : glo * (a - b) ≤ g a - g b := by dsimp [f] at hfb; linarith
    have hab : 0 ≤ a - b := sub_nonneg.mpr hgt.le
    nlinarith

private lemma posSemidef_sum_vecMulVec {n : ℕ} (v : ℕ → Fin n → ℝ) (t : ℕ) :
    (∑ s ∈ Finset.range t, vecMulVec (v (s + 1)) (v (s + 1))).PosSemidef := by
  induction t with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Matrix.PosSemidef.zero
  | succ k ih =>
    rw [Finset.sum_range_succ]
    refine ih.add ?_
    simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (v (k + 1))

private lemma regularizedDesignMatrix_posDef {Ω : Type*} {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (A : ℕ → Ω → Fin n → ℝ) (t : ℕ) (ω : Ω) :
    (BanditAlgorithm.regularizedDesignMatrix n lam A t ω).PosDef := by
  unfold BanditAlgorithm.regularizedDesignMatrix
  exact (Matrix.PosDef.one.smul hlam).add_posSemidef (posSemidef_sum_vecMulVec (fun s => A s ω) t)

private lemma designM_posDef {Ω : Type} {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x : ℕ → Fin d → ℝ) (p : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    (designM lam x p t ω).PosDef :=
  regularizedDesignMatrix_posDef hlam (zProc x p) t ω

private lemma mNorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    0 ≤ mNorm M v := Real.sqrt_nonneg _

private lemma quad_nonneg_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ M *ᵥ v := by
  simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg v

private lemma sq_mNorm_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (v : Fin n → ℝ) : mNorm M v ^ 2 = v ⬝ᵥ M *ᵥ v :=
  Real.sq_sqrt (quad_nonneg_of_posDef hM v)

private lemma mulVec_symm_dot {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (u v : Fin n → ℝ) : u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u := by
  have hsym : Mᵀ = M := by
    have := hM.eq
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  calc u ⬝ᵥ M *ᵥ v = (u ᵥ* M) ⬝ᵥ v := dotProduct_mulVec u M v
    _ = (Mᵀ *ᵥ u) ⬝ᵥ v := by rw [mulVec_transpose]
    _ = (M *ᵥ u) ⬝ᵥ v := by rw [hsym]
    _ = v ⬝ᵥ M *ᵥ u := dotProduct_comm _ _

private lemma posDef_cauchy_schwarz {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (u v : Fin n → ℝ) :
    |u ⬝ᵥ M *ᵥ v| ≤ mNorm M u * mNorm M v := by
  set a := mNorm M u
  set b := mNorm M v
  have ha : 0 ≤ a := mNorm_nonneg M u
  have hb : 0 ≤ b := mNorm_nonneg M v
  have ha2 : a ^ 2 = u ⬝ᵥ M *ᵥ u := sq_mNorm_of_posDef hM u
  have hb2 : b ^ 2 = v ⬝ᵥ M *ᵥ v := sq_mNorm_of_posDef hM v
  have hsym : v ⬝ᵥ M *ᵥ u = u ⬝ᵥ M *ᵥ v := mulVec_symm_dot hM.isHermitian v u
  have hq : ∀ s : ℝ, 0 ≤ (u + s • v) ⬝ᵥ M *ᵥ (u + s • v) := fun s =>
    quad_nonneg_of_posDef hM (u + s • v)
  have hexp : ∀ s : ℝ, (u + s • v) ⬝ᵥ M *ᵥ (u + s • v) =
      a ^ 2 + 2 * s * (u ⬝ᵥ M *ᵥ v) + s ^ 2 * b ^ 2 := by
    intro s
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hsym, ← ha2, ← hb2]
    ring
  by_cases hb0 : b = 0
  · have hv0 : v = 0 := by
      by_contra hne
      have hpos : 0 < v ⬝ᵥ M *ᵥ v := by simpa [star_trivial] using hM.dotProduct_mulVec_pos hne
      rw [← hb2, hb0] at hpos
      norm_num at hpos
    simp [hv0, b, hb0]
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have h1 := hq (-(u ⬝ᵥ M *ᵥ v) / b ^ 2)
    rw [hexp] at h1
    have hsq : (u ⬝ᵥ M *ᵥ v) ^ 2 ≤ a ^ 2 * b ^ 2 := by
      have hb2pos : 0 < b ^ 2 := sq_pos_of_pos hbpos
      have hmul := mul_nonneg h1 hb2pos.le
      have halg : (a ^ 2 + 2 * (-(u ⬝ᵥ M *ᵥ v) / b ^ 2) * (u ⬝ᵥ M *ᵥ v) +
          (-(u ⬝ᵥ M *ᵥ v) / b ^ 2) ^ 2 * b ^ 2) * b ^ 2 =
          a ^ 2 * b ^ 2 - (u ⬝ᵥ M *ᵥ v) ^ 2 := by
        field_simp [hb2pos.ne']
        ring
      linarith
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg ha hb)]
    exact Real.sqrt_le_sqrt (by nlinarith)

private lemma mNorm_add_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (u v : Fin n → ℝ) :
    mNorm M (u + v) ≤ mNorm M u + mNorm M v := by
  have hsym : v ⬝ᵥ M *ᵥ u = u ⬝ᵥ M *ᵥ v := mulVec_symm_dot hM.isHermitian v u
  have hcs : u ⬝ᵥ M *ᵥ v ≤ mNorm M u * mNorm M v :=
    (le_abs_self _).trans (posDef_cauchy_schwarz hM u v)
  have hsq : (u + v) ⬝ᵥ M *ᵥ (u + v) ≤ (mNorm M u + mNorm M v) ^ 2 := by
    have hu : mNorm M u ^ 2 = u ⬝ᵥ M *ᵥ u := sq_mNorm_of_posDef hM u
    have hv : mNorm M v ^ 2 = v ⬝ᵥ M *ᵥ v := sq_mNorm_of_posDef hM v
    simp only [mulVec_add, add_dotProduct, dotProduct_add, hsym]
    nlinarith
  calc mNorm M (u + v)
      = Real.sqrt ((u + v) ⬝ᵥ M *ᵥ (u + v)) := rfl
    _ ≤ Real.sqrt ((mNorm M u + mNorm M v) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = mNorm M u + mNorm M v := Real.sqrt_sq (add_nonneg (mNorm_nonneg M u) (mNorm_nonneg M v))

private lemma mNorm_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (v : Fin n → ℝ) :
    mNorm M (c • v) = |c| * mNorm M v := by
  unfold mNorm
  have h : (c • v) ⬝ᵥ M *ᵥ (c • v) = c ^ 2 * (v ⬝ᵥ M *ᵥ v) := by
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma dotProduct_le_mNorm_inv_mul_mNorm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (w Δ : Fin n → ℝ) :
    w ⬝ᵥ Δ ≤ mNorm M⁻¹ w * mNorm M Δ := by
  have hdet : IsUnit M.det := hM.det_pos.ne'.isUnit
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have h1 : (M⁻¹ *ᵥ w) ⬝ᵥ M *ᵥ Δ = w ⬝ᵥ Δ := by
    rw [mulVec_symm_dot hM.isHermitian, mulVec_mulVec, hMM, one_mulVec, dotProduct_comm]
  have h2 : mNorm M (M⁻¹ *ᵥ w) = mNorm M⁻¹ w := by
    unfold mNorm
    congr 1
    rw [mulVec_mulVec, hMM, one_mulVec, dotProduct_comm]
  calc w ⬝ᵥ Δ = (M⁻¹ *ᵥ w) ⬝ᵥ M *ᵥ Δ := h1.symm
    _ ≤ |(M⁻¹ *ᵥ w) ⬝ᵥ M *ᵥ Δ| := le_abs_self _
    _ ≤ mNorm M (M⁻¹ *ᵥ w) * mNorm M Δ := posDef_cauchy_schwarz hM (M⁻¹ *ᵥ w) Δ
    _ = mNorm M⁻¹ w * mNorm M Δ := by rw [h2]

private lemma quad_inv_designM_le {Ω : Type} {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x : ℕ → Fin d → ℝ) (p : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) (v : Fin (d + d) → ℝ) :
    v ⬝ᵥ (designM lam x p t ω)⁻¹ *ᵥ v ≤ (v ⬝ᵥ v) / lam := by
  set M := designM lam x p t ω
  have hM : M.PosDef := designM_posDef hlam x p t ω
  set y := M⁻¹ *ᵥ v
  have hMy : M *ᵥ y = v := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv M hM.det_pos.ne'.isUnit, one_mulVec]
  have hS : (∑ s ∈ Finset.range t,
      vecMulVec (zProc x p (s + 1) ω) (zProc x p (s + 1) ω)).PosSemidef :=
    posSemidef_sum_vecMulVec (fun s => zProc x p s ω) t
  have hyMy : lam * (y ⬝ᵥ y) ≤ y ⬝ᵥ M *ᵥ y := by
    have hM_eq : M = lam • (1 : Matrix (Fin (d + d)) (Fin (d + d)) ℝ) +
        ∑ s ∈ Finset.range t, vecMulVec (zProc x p (s + 1) ω) (zProc x p (s + 1) ω) := rfl
    rw [hM_eq, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hSy : 0 ≤ y ⬝ᵥ (∑ s ∈ Finset.range t,
        vecMulVec (zProc x p (s + 1) ω) (zProc x p (s + 1) ω)) *ᵥ y := by
      simpa [star_trivial] using hS.dotProduct_mulVec_nonneg y
    linarith
  have hvy : y ⬝ᵥ M *ᵥ y = v ⬝ᵥ y := by rw [hMy, dotProduct_comm]
  rw [hvy] at hyMy
  have hdiff : 0 ≤ (v - lam • y) ⬝ᵥ (v - lam • y) := dotProduct_self_nonneg _
  have hexp : (v - lam • y) ⬝ᵥ (v - lam • y) =
      v ⬝ᵥ v - 2 * lam * (v ⬝ᵥ y) + lam ^ 2 * (y ⬝ᵥ y) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm y v]
    ring
  rw [hexp] at hdiff
  have hlamvy : lam * (v ⬝ᵥ y) ≤ v ⬝ᵥ v := by nlinarith
  exact (le_div_iff₀ hlam).mpr (by linarith)

/-- First-order optimality bound for QMLE: `‖θ̂_t - θ*‖_{M_t} ≤ √λ θ̄ + (σ̄/g̲) ‖S_t‖_{M_t⁻¹}`. -/
private lemma qmle_mNorm_bound {Ω : Type} {d T : ℕ}
    {X : Set (Fin d → ℝ)} {x : ℕ → Fin d → ℝ} (hx : ∀ s ∈ Finset.Icc 1 T, x s ∈ X)
    {θbar plo phi Dbar glo ghi σbar : ℝ} {g : ℝ → ℝ} {θstar : Fin (d + d) → ℝ}
    (h1 : Assumption1 X θbar plo phi Dbar g θstar) (h2 : Assumption2 X θbar plo phi glo ghi g)
    (hσ : 0 < σbar)
    {ε : ℕ → Ω → ℝ} {p : ℕ → Ω → ℝ}
    (hp : ∀ s ∈ Finset.Icc 1 T, ∀ ω, p s ω ∈ Set.Icc plo phi)
    {lam : ℝ} (hlam : 0 < lam)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) (ω : Ω)
    {θh : Fin (d + d) → ℝ} (hθh : IsQMLE g glo lam θbar θstar x ε p t ω θh) :
    mNorm (designM lam x p t ω) (θh - θstar) ≤
      Real.sqrt lam * θbar +
        σbar / glo * mNorm (designM lam x p t ω)⁻¹
          (BanditAlgorithm.selfNormalizedSum (d + d)
            (fun s ω' => if s ∈ Finset.Icc 1 T then σbar⁻¹ * xi g θstar x ε p θstar s ω' else 0)
            (fun s ω' => if s ∈ Finset.Icc 1 T then zProc x p s ω' else 0) t ω) := by
  set M := designM lam x p t ω
  have hM : M.PosDef := designM_posDef hlam x p t ω
  set v : Fin (d + d) → ℝ := θstar - θh
  set Δ : Fin (d + d) → ℝ := θh - θstar
  let φ : ℝ → ℝ := fun α => qmleObjective g glo lam θstar x ε p t (θh + α • v) ω
  -- Differentiate φ at α = 0
  have hφ_deriv : HasDerivAt φ
      (-(lam * glo * (θh ⬝ᵥ v)) +
        ∑ t' ∈ Finset.Icc 1 t,
          (demand g θstar x ε p t' ω - g (zProc x p t' ω ⬝ᵥ θh)) * (zProc x p t' ω ⬝ᵥ v)) 0 := by
    have hquad : HasDerivAt
        (fun α : ℝ => -(lam * glo * ((θh + α • v) ⬝ᵥ (θh + α • v))) / 2)
        (-(lam * glo * (θh ⬝ᵥ v))) 0 := by
      have heq : (fun α : ℝ => -(lam * glo * ((θh + α • v) ⬝ᵥ (θh + α • v))) / 2) =
          fun α : ℝ => -(lam * glo * (θh ⬝ᵥ θh)) / 2 +
            (-(lam * glo * (θh ⬝ᵥ v))) * α + (-(lam * glo * (v ⬝ᵥ v)) / 2) * α ^ 2 := by
        ext α
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [dotProduct_comm v θh]
        ring
      rw [heq]
      have hd1 := hasDerivAt_const (0 : ℝ) (-(lam * glo * (θh ⬝ᵥ θh)) / 2)
      have hd2 := (hasDerivAt_id (0 : ℝ)).const_mul (-(lam * glo * (θh ⬝ᵥ v)))
      have hd3 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (-(lam * glo * (v ⬝ᵥ v)) / 2)
      have htot := (hd1.fun_add hd2).fun_add hd3
      simpa using htot
    have hsum : HasDerivAt
        (fun α : ℝ => ∑ t' ∈ Finset.Icc 1 t,
          qlik g (demand g θstar x ε p t' ω) (zProc x p t' ω) (θh + α • v))
        (∑ t' ∈ Finset.Icc 1 t,
          (demand g θstar x ε p t' ω - g (zProc x p t' ω ⬝ᵥ θh)) * (zProc x p t' ω ⬝ᵥ v)) 0 := by
      refine HasDerivAt.fun_sum fun t' _ => ?_
      set D := demand g θstar x ε p t' ω
      set zt := zProc x p t' ω
      let u : ℝ → ℝ := fun α => zt ⬝ᵥ θh + α * (zt ⬝ᵥ v)
      have hu_eq : ∀ α : ℝ, zt ⬝ᵥ (θh + α • v) = u α := by
        intro α
        simp only [u, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hqlik_eq : (fun α : ℝ => qlik g D zt (θh + α • v)) =
          fun α : ℝ => D * u α - ∫ s in (0 : ℝ)..(u α), g s := by
        ext α; simp [qlik, hu_eq α]
      rw [hqlik_eq]
      have hdu : HasDerivAt u (zt ⬝ᵥ v) 0 := by
        have h1' := (hasDerivAt_const (0 : ℝ) (zt ⬝ᵥ θh)).fun_add
          ((hasDerivAt_id (0 : ℝ)).mul_const (zt ⬝ᵥ v))
        simpa [u] using h1'
      have hcont : Continuous g := h2.differentiable.continuous
      have hint : HasDerivAt (fun r : ℝ => ∫ s in (0 : ℝ)..r, g s) (g (u 0)) (u 0) :=
        intervalIntegral.integral_hasDerivAt_right
          (hcont.intervalIntegrable 0 (u 0))
          (hcont.stronglyMeasurableAtFilter _ _)
          hcont.continuousAt
      have hcomp : HasDerivAt (fun α : ℝ => ∫ s in (0 : ℝ)..(u α), g s) (g (u 0) * (zt ⬝ᵥ v)) 0 :=
        hint.comp (0 : ℝ) hdu
      have hlin := hdu.const_mul D
      have hsub := hlin.fun_sub hcomp
      have hu0 : u 0 = zt ⬝ᵥ θh := by simp [u]
      rw [hu0] at hsub
      have hcoef : D * (zt ⬝ᵥ v) - g (zt ⬝ᵥ θh) * (zt ⬝ᵥ v) =
          (D - g (zt ⬝ᵥ θh)) * (zt ⬝ᵥ v) := by ring
      rwa [hcoef] at hsub
    exact hquad.fun_add hsum
  -- First-order optimality: φ'(0) ≤ 0
  have hderiv_nonpos : -(lam * glo * (θh ⬝ᵥ v)) +
      ∑ t' ∈ Finset.Icc 1 t,
        (demand g θstar x ε p t' ω - g (zProc x p t' ω ⬝ᵥ θh)) * (zProc x p t' ω ⬝ᵥ v) ≤ 0 := by
    have htend := hφ_deriv.tendsto_slope_zero_right
    have hev : ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0), α⁻¹ • (φ (0 + α) - φ 0) ≤ 0 := by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with α hα
      rw [zero_add]
      have hmem : θh + α • v ∈ Theta d θbar := by
        have heq : θh + α • v = (1 - α) • θh + α • θstar := by
          ext i; simp [v]; ring
        rw [heq]
        exact mem_Theta_convex hθh.1 h1.θstar_mem hα.1.le hα.2
      have hle : φ α ≤ φ 0 := by
        simpa [φ] using hθh.2 (θh + α • v) hmem
      simp only [smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hα.1.le) (sub_nonpos.mpr hle)
    exact le_of_tendsto htend hev
  -- Rewrite in terms of Δ = θh - θstar = -v
  have hvΔ : v = -Δ := by ext i; simp [v, Δ]
  have hfo :
      lam * glo * (Δ ⬝ᵥ Δ) +
        ∑ t' ∈ Finset.Icc 1 t,
          (g (zProc x p t' ω ⬝ᵥ θh) - g (zProc x p t' ω ⬝ᵥ θstar)) * (zProc x p t' ω ⬝ᵥ Δ) ≤
      (-(lam * glo) • θstar +
        ∑ t' ∈ Finset.Icc 1 t, xi g θstar x ε p θstar t' ω • zProc x p t' ω) ⬝ᵥ Δ := by
    have hneg : lam * glo * (θh ⬝ᵥ Δ) -
        ∑ t' ∈ Finset.Icc 1 t,
          (demand g θstar x ε p t' ω - g (zProc x p t' ω ⬝ᵥ θh)) * (zProc x p t' ω ⬝ᵥ Δ) ≤ 0 := by
      have h1' : θh ⬝ᵥ v = -(θh ⬝ᵥ Δ) := by rw [hvΔ, dotProduct_neg]
      have h2' : ∀ t', zProc x p t' ω ⬝ᵥ v = -(zProc x p t' ω ⬝ᵥ Δ) := fun t' => by
        rw [hvΔ, dotProduct_neg]
      simp only [h1', h2', mul_neg, Finset.sum_neg_distrib] at hderiv_nonpos
      linarith
    have hθ_split : θh ⬝ᵥ Δ = θstar ⬝ᵥ Δ + Δ ⬝ᵥ Δ := by
      have : θh = θstar + Δ := by ext i; simp [Δ]
      rw [this, add_dotProduct]
    have hsum_split :
        ∑ t' ∈ Finset.Icc 1 t,
          (demand g θstar x ε p t' ω - g (zProc x p t' ω ⬝ᵥ θh)) * (zProc x p t' ω ⬝ᵥ Δ) =
        (∑ t' ∈ Finset.Icc 1 t, xi g θstar x ε p θstar t' ω • zProc x p t' ω) ⬝ᵥ Δ -
        ∑ t' ∈ Finset.Icc 1 t,
          (g (zProc x p t' ω ⬝ᵥ θh) - g (zProc x p t' ω ⬝ᵥ θstar)) * (zProc x p t' ω ⬝ᵥ Δ) := by
      rw [sum_dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t' _ => ?_
      simp only [xi, smul_dotProduct, smul_eq_mul]
      ring
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [hθ_split, hsum_split] at hneg
    linarith
  -- Lower bound LHS by glo * (Δ ⬝ᵥ M *ᵥ Δ)
  have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
  have hsum_lb : glo * ∑ t' ∈ Finset.Icc 1 t, (zProc x p t' ω ⬝ᵥ Δ) ^ 2 ≤
      ∑ t' ∈ Finset.Icc 1 t,
        (g (zProc x p t' ω ⬝ᵥ θh) - g (zProc x p t' ω ⬝ᵥ θstar)) * (zProc x p t' ω ⬝ᵥ Δ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t' ht' => ?_
    have ht'T : t' ∈ Finset.Icc 1 T :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht').1, (Finset.mem_Icc.mp ht').2.trans htT⟩
    have hsub : zProc x p t' ω ⬝ᵥ Δ = zProc x p t' ω ⬝ᵥ θh - zProc x p t' ω ⬝ᵥ θstar := by
      simp [Δ, dotProduct_sub]
    rw [hsub]
    exact glo_sq_le_diff_mul h2 (hx t' ht'T) (hp t' ht'T ω) h1.θstar_mem hθh.1
  have hrange : Finset.Icc 1 t = (Finset.range t).image (· + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hk1, hkt⟩
      exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨s, hs, rfl⟩
      omega
  have hquad_eq : Δ ⬝ᵥ M *ᵥ Δ = lam * (Δ ⬝ᵥ Δ) +
      ∑ t' ∈ Finset.Icc 1 t, (zProc x p t' ω ⬝ᵥ Δ) ^ 2 := by
    change Δ ⬝ᵥ (lam • (1 : Matrix (Fin (d + d)) (Fin (d + d)) ℝ) +
      ∑ s ∈ Finset.range t, vecMulVec (zProc x p (s + 1) ω) (zProc x p (s + 1) ω)) *ᵥ Δ = _
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 1
    have hsmv : (∑ s ∈ Finset.range t,
        vecMulVec (zProc x p (s + 1) ω) (zProc x p (s + 1) ω)) *ᵥ Δ =
        ∑ s ∈ Finset.range t,
          (vecMulVec (zProc x p (s + 1) ω) (zProc x p (s + 1) ω)) *ᵥ Δ := by
      ext i
      simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hsmv, dotProduct_sum, hrange, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hv : (vecMulVec (zProc x p (s + 1) ω) (zProc x p (s + 1) ω)) *ᵥ Δ =
        (zProc x p (s + 1) ω ⬝ᵥ Δ) • zProc x p (s + 1) ω := by
      ext i
      simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hv, dotProduct_smul, smul_eq_mul, sq, dotProduct_comm Δ (zProc x p (s + 1) ω)]
  -- Identify the score sum with σbar • S_t
  set S := BanditAlgorithm.selfNormalizedSum (d + d)
    (fun s ω' => if s ∈ Finset.Icc 1 T then σbar⁻¹ * xi g θstar x ε p θstar s ω' else 0)
    (fun s ω' => if s ∈ Finset.Icc 1 T then zProc x p s ω' else 0) t ω
  have hscore_eq : ∑ t' ∈ Finset.Icc 1 t, xi g θstar x ε p θstar t' ω • zProc x p t' ω =
      σbar • S := by
    rw [hrange, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    simp only [S, BanditAlgorithm.selfNormalizedSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsT : s + 1 ∈ Finset.Icc 1 T := by
      simp only [Finset.mem_range] at hs
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp only [if_pos hsT, smul_smul]
    rw [mul_inv_cancel_left₀ hσ.ne']
  -- Combine into glo * ‖Δ‖_M^2 ≤ w ⬝ᵥ Δ ≤ ‖w‖_{M⁻¹} * ‖Δ‖_M
  set w : Fin (d + d) → ℝ := -(lam * glo) • θstar + σbar • S
  have hmain : glo * mNorm M Δ ^ 2 ≤ mNorm M⁻¹ w * mNorm M Δ := by
    rw [sq_mNorm_of_posDef hM Δ, hquad_eq]
    have hw_le : w ⬝ᵥ Δ ≤ mNorm M⁻¹ w * mNorm M Δ := dotProduct_le_mNorm_inv_mul_mNorm hM w Δ
    rw [hscore_eq] at hfo
    linarith
  have hdiv : glo * mNorm M Δ ≤ mNorm M⁻¹ w := by
    by_cases h0 : mNorm M Δ = 0
    · rw [h0, mul_zero]; exact mNorm_nonneg M⁻¹ w
    · have hpos : 0 < mNorm M Δ := lt_of_le_of_ne (mNorm_nonneg M Δ) (Ne.symm h0)
      nlinarith
  -- Triangle inequality on mNorm M⁻¹ w
  have hM_inv : M⁻¹.PosDef := hM.inv
  have htri : mNorm M⁻¹ w ≤ lam * glo * mNorm M⁻¹ θstar + σbar * mNorm M⁻¹ S := by
    calc mNorm M⁻¹ w
        ≤ mNorm M⁻¹ (-(lam * glo) • θstar) + mNorm M⁻¹ (σbar • S) := mNorm_add_le hM_inv _ _
      _ = |-(lam * glo)| * mNorm M⁻¹ θstar + |σbar| * mNorm M⁻¹ S := by
          rw [mNorm_smul M⁻¹, mNorm_smul M⁻¹]
      _ = lam * glo * mNorm M⁻¹ θstar + σbar * mNorm M⁻¹ S := by
          rw [abs_neg, abs_of_pos (mul_pos hlam h2.glo_pos), abs_of_pos hσ]
  -- Bound mNorm M⁻¹ θstar ≤ θbar / √lam
  have hθ_inv : mNorm M⁻¹ θstar ≤ θbar / Real.sqrt lam := by
    have hq := quad_inv_designM_le hlam x p t ω θstar
    have h1' : Real.sqrt (θstar ⬝ᵥ θstar) ≤ θbar := h1.θstar_mem
    calc mNorm M⁻¹ θstar
        = Real.sqrt (θstar ⬝ᵥ M⁻¹ *ᵥ θstar) := rfl
      _ ≤ Real.sqrt ((θstar ⬝ᵥ θstar) / lam) := Real.sqrt_le_sqrt hq
      _ = Real.sqrt (θstar ⬝ᵥ θstar) / Real.sqrt lam := Real.sqrt_div (dotProduct_self_nonneg _) _
      _ ≤ θbar / Real.sqrt lam := div_le_div_of_nonneg_right h1' (Real.sqrt_nonneg _)
  have hlam_alg : lam * glo * (θbar / Real.sqrt lam) = glo * (Real.sqrt lam * θbar) := by
    have hpos : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
    field_simp [hpos]
    rw [Real.sq_sqrt hlam.le]
    ring
  have hglo_le : glo * mNorm M Δ ≤ glo * (Real.sqrt lam * θbar) + σbar * mNorm M⁻¹ S := by
    have h1'' : lam * glo * mNorm M⁻¹ θstar ≤ lam * glo * (θbar / Real.sqrt lam) :=
      mul_le_mul_of_nonneg_left hθ_inv (mul_pos hlam h2.glo_pos).le
    linarith
  have hglo_pos : 0 < glo := h2.glo_pos
  have hfinal : mNorm M Δ ≤ Real.sqrt lam * θbar + σbar / glo * mNorm M⁻¹ S := by
    rw [div_mul_eq_mul_div]
    have := (le_div_iff₀ hglo_pos).mpr (by linarith : mNorm M Δ * glo ≤
      (Real.sqrt lam * θbar) * glo + σbar * mNorm M⁻¹ S)
    simpa [add_div, mul_div_cancel_right₀ _ hglo_pos.ne'] using this
  exact hfinal

private lemma log_det_designM_div_nonneg {Ω : Type} {d T : ℕ} (hd : 1 ≤ d)
    {X : Set (Fin d → ℝ)} {x : ℕ → Fin d → ℝ} (hx : ∀ s ∈ Finset.Icc 1 T, x s ∈ X)
    {θbar plo phi Dbar : ℝ} {g : ℝ → ℝ} {θstar : Fin (d + d) → ℝ}
    (h1 : Assumption1 X θbar plo phi Dbar g θstar)
    {p : ℕ → Ω → ℝ} (hp : ∀ s ∈ Finset.Icc 1 T, ∀ ω, p s ω ∈ Set.Icc plo phi)
    {lam : ℝ} (hlam : 0 < lam) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) (ω : Ω) :
    0 ≤ Real.log ((designM lam x p t ω).det / lam ^ (d + d)) := by
  have hd' : 0 < d + d := by omega
  set V₀ : Matrix (Fin (d + d)) (Fin (d + d)) ℝ := lam • 1
  have hV₀ : V₀.PosDef := Matrix.PosDef.one.smul hlam
  have hdetV₀ : V₀.det = lam ^ (d + d) := by
    simp [V₀, Fintype.card_fin]
  have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
  have ha : ∀ s ∈ Finset.range t,
      Real.sqrt (zProc x p (s + 1) ω ⬝ᵥ zProc x p (s + 1) ω) ≤ 1 := by
    intro s hs
    have hsT : s + 1 ∈ Finset.Icc 1 T := by
      simp only [Finset.mem_range] at hs
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact h1.z_norm_le (x (s + 1)) (hx (s + 1) hsT) (p (s + 1) ω) (hp (s + 1) hsT ω)
  have hepl := (BanditAlgorithm.elliptical_potential_lemma hd' hV₀ (fun s => zProc x p s ω) ha).1
  have hsum_nonneg : 0 ≤ ∑ s ∈ Finset.range t,
      min 1 (zProc x p (s + 1) ω ⬝ᵥ
        (V₀ + ∑ r ∈ Finset.range s,
          vecMulVec (zProc x p (r + 1) ω) (zProc x p (r + 1) ω))⁻¹ *ᵥ zProc x p (s + 1) ω) := by
    refine Finset.sum_nonneg fun s _ => le_min zero_le_one ?_
    have hVs : (V₀ + ∑ r ∈ Finset.range s,
        vecMulVec (zProc x p (r + 1) ω) (zProc x p (r + 1) ω)).PosDef :=
      designM_posDef hlam x p s ω
    exact quad_nonneg_of_posDef hVs.inv _
  rw [hdetV₀] at hepl
  have hMeq : V₀ + ∑ s ∈ Finset.range t,
      vecMulVec (zProc x p (s + 1) ω) (zProc x p (s + 1) ω) = designM lam x p t ω := rfl
  rw [hMeq] at hepl
  linarith

private lemma measurable_pi_of_coord {Ω : Type} (m : MeasurableSpace Ω) {n : ℕ}
    {f : Ω → Fin n → ℝ} (hf : ∀ i, Measurable[m] fun ω => f ω i) : Measurable[m] f :=
  @measurable_pi_lambda Ω (Fin n) (fun _ => ℝ) m _ f hf

end Helpers

theorem solution {Ω : Type} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {X : Set (Fin d → ℝ)} {x : ℕ → Fin d → ℝ} (hx : ∀ t ∈ Finset.Icc 1 T, x t ∈ X)
    {θbar plo phi Dbar glo ghi σbar : ℝ} {g : ℝ → ℝ} {θstar : Fin (d + d) → ℝ}
    (h1 : Assumption1 X θbar plo phi Dbar g θstar) (h2 : Assumption2 X θbar plo phi glo ghi g)
    {ℱ : Filtration ℕ mΩ} {ε : ℕ → Ω → ℝ} (h3 : Assumption3 P ℱ σbar ε)
    {p : ℕ → Ω → ℝ}
    (hp : ∀ t ∈ Finset.Icc 1 T, Measurable[ℱ (t - 1)] (p t) ∧ ∀ ω, p t ω ∈ Set.Icc plo phi)
    {lam : ℝ} (hlam : 0 < lam) {θhat : ℕ → Ω → Fin (d + d) → ℝ}
    (hθhat : ∀ t ∈ Finset.Icc 1 T, ∀ ω, IsQMLE g glo lam θbar θstar x ε p t ω (θhat t ω))
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    P.real {ω | ∃ t ∈ Finset.Icc 1 T,
      2 * Real.sqrt lam * θbar + 2 * σbar / glo *
          Real.sqrt (2 * Real.log (1 / δ) + Real.log ((designM lam x p t ω).det / lam ^ (d + d)))
        ≤ mNorm (designM lam x p t ω) (θhat t ω - θstar)} ≤ δ := by
  let A' : ℕ → Ω → Fin (d + d) → ℝ :=
    fun s ω => if s ∈ Finset.Icc 1 T then zProc x p s ω else 0
  let η' : ℕ → Ω → ℝ :=
    fun s ω => σbar⁻¹ * xi g θstar x ε p θstar s ω
  have hA' : ∀ t : ℕ, Measurable[ℱ t] (A' (t + 1)) := by
    intro t
    by_cases ht : t + 1 ∈ Finset.Icc 1 T
    · have heq : A' (t + 1) = fun ω => z (x (t + 1)) (p (t + 1) ω) := by
        ext ω i; simp only [A', zProc, if_pos ht]
      rw [heq]
      have hpt : Measurable[ℱ t] (p (t + 1)) := by
        simpa using (hp (t + 1) ht).1
      refine measurable_pi_of_coord (ℱ t) fun i => ?_
      change Measurable[ℱ t] (fun ω => Fin.append (x (t + 1)) (p (t + 1) ω • x (t + 1)) i)
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]
        exact measurable_const
      · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul]
        exact hpt.mul_const (x (t + 1) j)
    · have heq : A' (t + 1) = fun _ => 0 := by ext ω i; simp only [A', if_neg ht]
      rw [heq]
      exact measurable_const
  have hη' : ∀ t : ℕ, Measurable[ℱ (t + 1)] (η' (t + 1)) := by
    intro t
    have heq : η' (t + 1) = fun ω => σbar⁻¹ * ε (t + 1) ω := by
      ext ω; simp only [η', xi, demand, add_sub_cancel_left]
    rw [heq]
    exact (h3.measurable t).const_mul σbar⁻¹
  have hsg' : ∀ t : ℕ, HasCondSubgaussianMGF (ℱ t) (ℱ.le t) (η' (t + 1)) 1 P := by
    intro t
    have hxi_sg : HasCondSubgaussianMGF (ℱ t) (ℱ.le t)
        (xi g θstar x ε p θstar (t + 1)) (σbar ^ 2).toNNReal P := by
      by_cases ht : t + 1 ∈ Finset.Icc 1 T
      · simpa using (DynPricingCov.lemma_3 (T := T) g θstar x h3 p ht).2
      · have heq : xi g θstar x ε p θstar (t + 1) = ε (t + 1) := by
          ext ω; simp only [xi, demand, add_sub_cancel_left]
        rw [heq]
        exact h3.subgaussian t
    have hmul := hxi_sg.const_mul σbar⁻¹
    change Kernel.HasSubgaussianMGF
      (fun ω => σbar⁻¹ * xi g θstar x ε p θstar (t + 1) ω) 1
      (condExpKernel P (ℱ t)) (P.trim (ℱ.le t))
    convert hmul using 1
    apply NNReal.eq
    simp only [NNReal.coe_one, NNReal.coe_mul, NNReal.coe_mk,
      Real.coe_toNNReal _ (sq_nonneg σbar)]
    have hσ : σbar ≠ 0 := h3.sigma_pos.ne'
    field_simp [hσ]
  have hsn := BanditAlgorithm.self_normalized_martingale_bound (d := d + d) ℱ A' η' hA' hη' hsg'
    hlam hδ
  refine le_trans (measureReal_mono ?_) hsn
  intro ω hω
  rcases hω with ⟨t, ht, hbound⟩
  refine ⟨t, ?_⟩
  have hMt_eq : BanditAlgorithm.regularizedDesignMatrix (d + d) lam A' t ω = designM lam x p t ω := by
    unfold designM BanditAlgorithm.regularizedDesignMatrix
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsT : s + 1 ∈ Finset.Icc 1 T := by
      have htT := (Finset.mem_Icc.mp ht).2
      simp only [Finset.mem_range] at hs
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp only [A', if_pos hsT]
  rw [hMt_eq]
  have hqmle := qmle_mNorm_bound hx h1 h2 h3.sigma_pos (fun s hs ω' => (hp s hs).2 ω') hlam ht ω
    (hθhat t ht ω)
  have hS_eq : BanditAlgorithm.selfNormalizedSum (d + d)
      (fun s ω' => if s ∈ Finset.Icc 1 T then σbar⁻¹ * xi g θstar x ε p θstar s ω' else 0)
      A' t ω = BanditAlgorithm.selfNormalizedSum (d + d) η' A' t ω := by
    unfold BanditAlgorithm.selfNormalizedSum
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsT : s + 1 ∈ Finset.Icc 1 T := by
      have htT := (Finset.mem_Icc.mp ht).2
      simp only [Finset.mem_range] at hs
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp only [η', if_pos hsT]
  rw [hS_eq] at hqmle
  have hcomb :
      2 * Real.sqrt lam * θbar + 2 * σbar / glo *
          Real.sqrt (2 * Real.log (1 / δ) + Real.log ((designM lam x p t ω).det / lam ^ (d + d))) ≤
        Real.sqrt lam * θbar +
          σbar / glo * mNorm (designM lam x p t ω)⁻¹
            (BanditAlgorithm.selfNormalizedSum (d + d) η' A' t ω) :=
    hbound.trans hqmle
  have hθ_nonneg : 0 ≤ Real.sqrt lam * θbar := mul_nonneg (Real.sqrt_nonneg _) h1.θbar_pos.le
  have hcoef : 0 < σbar / glo := div_pos h3.sigma_pos h2.glo_pos
  have hsqrt_le :
      Real.sqrt (2 * Real.log (1 / δ) + Real.log ((designM lam x p t ω).det / lam ^ (d + d))) ≤
        mNorm (designM lam x p t ω)⁻¹ (BanditAlgorithm.selfNormalizedSum (d + d) η' A' t ω) := by
    have h1' : 2 * (σbar / glo) *
        Real.sqrt (2 * Real.log (1 / δ) + Real.log ((designM lam x p t ω).det / lam ^ (d + d))) ≤
        (σbar / glo) * mNorm (designM lam x p t ω)⁻¹
          (BanditAlgorithm.selfNormalizedSum (d + d) η' A' t ω) := by
      have : 2 * σbar / glo = 2 * (σbar / glo) := by ring
      rw [this] at hcomb
      linarith
    have hsqrt_nn : 0 ≤ Real.sqrt (2 * Real.log (1 / δ) +
        Real.log ((designM lam x p t ω).det / lam ^ (d + d))) := Real.sqrt_nonneg _
    nlinarith
  have hlog_nonneg :
      0 ≤ 2 * Real.log (1 / δ) + Real.log ((designM lam x p t ω).det / lam ^ (d + d)) := by
    have h1δ : 1 < 1 / δ := (one_lt_div hδ.1).mpr hδ.2
    have hlog1 : 0 ≤ Real.log (1 / δ) := (Real.log_pos h1δ).le
    have hlog2 := log_det_designM_div_nonneg hd hx h1 (fun s hs ω' => (hp s hs).2 ω') hlam ht ω
    linarith
  have hM_inv : (designM lam x p t ω)⁻¹.PosDef := (designM_posDef hlam x p t ω).inv
  have hquad_nn : 0 ≤ BanditAlgorithm.selfNormalizedSum (d + d) η' A' t ω ⬝ᵥ
      (designM lam x p t ω)⁻¹ *ᵥ BanditAlgorithm.selfNormalizedSum (d + d) η' A' t ω :=
    quad_nonneg_of_posDef hM_inv _
  calc 2 * Real.log (1 / δ) + Real.log ((designM lam x p t ω).det / lam ^ (d + d))
      = Real.sqrt (2 * Real.log (1 / δ) +
          Real.log ((designM lam x p t ω).det / lam ^ (d + d))) ^ 2 :=
        (Real.sq_sqrt hlog_nonneg).symm
    _ ≤ mNorm (designM lam x p t ω)⁻¹
          (BanditAlgorithm.selfNormalizedSum (d + d) η' A' t ω) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    _ = BanditAlgorithm.selfNormalizedSum (d + d) η' A' t ω ⬝ᵥ
          (designM lam x p t ω)⁻¹ *ᵥ BanditAlgorithm.selfNormalizedSum (d + d) η' A' t ω :=
        Real.sq_sqrt hquad_nn
